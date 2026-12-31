// Copyright (c) 2026 Microsoft Corporation
package com.microsoft.z3;

import java.io.IOException;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

public final class LoaderCacheTest {
    private static Path cacheRoot() throws Exception {
        Method method = NativeLibraryLoader.class.getDeclaredMethod("cacheRoot");
        method.setAccessible(true);
        try {
            return (Path) method.invoke(null);
        } catch (InvocationTargetException ex) {
            throw (Exception) ex.getCause();
        }
    }

    private static void rejected() throws Exception {
        try {
            cacheRoot();
            throw new AssertionError("Expected untrusted cache to be rejected");
        } catch (IOException expected) { }
    }

    private static void accepted(Path root) throws Exception {
        if (!cacheRoot().equals(root)) {
            throw new AssertionError("Unexpected cache root");
        }
    }

    public static void main(String[] args) throws Exception {
        Path work = Files.createDirectory(Paths.get(args[0]).toAbsolutePath());
        boolean posix = work.getFileSystem().supportedFileAttributeViews().contains("posix");
        Path home = Files.createDirectory(work.resolve("home"));
        System.setProperty("user.home", home.toString());
        System.clearProperty("z3.nativeCacheDir");
        accepted(home.resolve(".z3/native"));

        Path custom = work.resolve("custom");
        System.setProperty("z3.nativeCacheDir", custom.toString());
        accepted(custom);
        if (!posix) {
            // Elevated Windows processes otherwise create group-owned fixtures.
            java.nio.file.attribute.UserPrincipal owner = custom.getFileSystem()
                .getUserPrincipalLookupService().lookupPrincipalByName(System.getProperty("user.name"));
            if (!Files.getOwner(custom).equals(owner)) {
                Files.setOwner(custom, owner);
            }
            accepted(custom);
        }
        // Windows profile directories can be owned by an administrator group.
        System.setProperty("user.home", work.getRoot().toString());
        if (posix && !Files.getOwner(work.getRoot()).equals(Files.getOwner(custom))) {
            rejected();
        } else {
            accepted(custom);
            accepted(custom);
        }
        System.setProperty("user.home", work.resolve("missing-profile").toString());
        if (posix) {
            rejected();
        } else {
            accepted(custom);
        }
        System.setProperty("user.home", home.toString());
        if (!Files.getOwner(work.getRoot()).equals(Files.getOwner(custom))) {
            System.setProperty("z3.nativeCacheDir", work.getRoot().toString());
            rejected();
            System.setProperty("z3.nativeCacheDir", custom.toString());
        }

        String user = System.getProperty("user.name");
        if (!posix && !Files.getOwner(work.getRoot()).equals(Files.getOwner(custom))) {
            // Exercise the profile-owner fallback without requiring an elevated JVM.
            System.setProperty("user.name", Files.getOwner(work.getRoot()).getName());
            System.setProperty("user.home", custom.toString());
            accepted(custom);
            System.setProperty("user.home", work.getRoot().toString());
            rejected();
            System.setProperty("user.home", home.toString());
            System.setProperty("user.name", user);
        }
        for (String name : new String[] {"z3-nonexistent-user-" + java.util.UUID.randomUUID(), null, ""}) {
            if (name == null) {
                System.clearProperty("user.name");
            } else {
                System.setProperty("user.name", name);
            }
            if (posix) {
                accepted(custom);
            } else {
                rejected();
            }
        }
        System.setProperty("user.name", user);

        System.out.println("PASS cache ownership: " + (posix ? "POSIX profile owner" : "Windows user principal"));
    }
}
