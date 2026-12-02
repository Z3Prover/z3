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

    public static void main(String[] args) throws Exception {
        Path work = Files.createDirectory(Paths.get(args[0]).toAbsolutePath());
        Path home = Files.createDirectory(work.resolve("home"));
        System.setProperty("user.home", home.toString());
        System.clearProperty("z3.nativeCacheDir");
        if (!cacheRoot().equals(home.resolve(".z3/native"))) {
            throw new AssertionError("Default cache path");
        }

        Path custom = work.resolve("custom");
        System.setProperty("z3.nativeCacheDir", custom.toString());
        // A custom cache does not depend on the profile directory or its owner.
        System.setProperty("user.home", work.getRoot().toString());
        if (!cacheRoot().equals(custom) || !cacheRoot().equals(custom)) {
            throw new AssertionError("User-owned cache with an unrelated profile owner");
        }
        System.setProperty("user.home", work.resolve("missing-profile").toString());
        if (!cacheRoot().equals(custom)) {
            throw new AssertionError("User-owned cache with an absent profile");
        }
        if (!Files.getOwner(work.getRoot()).equals(Files.getOwner(custom))) {
            System.setProperty("z3.nativeCacheDir", work.getRoot().toString());
            rejected();
            System.setProperty("z3.nativeCacheDir", custom.toString());
        }

        String user = System.getProperty("user.name");
        System.setProperty("user.name", "z3-nonexistent-user-" + java.util.UUID.randomUUID());
        rejected();
        System.clearProperty("user.name");
        rejected();
        System.setProperty("user.name", "");
        rejected();
        System.setProperty("user.name", user);

        System.out.println("PASS cache ownership independent of profile owner");
    }
}
