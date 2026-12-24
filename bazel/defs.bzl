"""Rules for building Z3 from source."""

load("@bazel_skylib//rules:run_binary.bzl", "run_binary")
load("@rules_cc//cc/common:cc_common.bzl", "cc_common")
load("@rules_cc//cc/common:cc_info.bzl", "CcInfo")
load("@rules_cc//cc/common:cc_shared_library_info.bzl", "CcSharedLibraryInfo")
load("@rules_python//python:py_binary.bzl", "py_binary")

def run_generator(name, main, srcs, outs, args, py_srcs = []):
    """Run a Z3 Python generator with the execution platform's toolchain.

    Args:
        name: Name of the run_binary target.
        main: Python entry point.
        srcs: Input files.
        outs: Generated files.
        args: Arguments to the entry point.
        py_srcs: Python modules imported by the entry point.
    """
    tool = name + "_tool"
    py_binary(
        name = tool,
        srcs = [main] + py_srcs,
        main = main,
        imports = ["scripts"],
    )
    run_binary(name = name, tool = ":" + tool, srcs = srcs, outs = outs, args = args)

def _shared_library_impl(ctx):
    shared = ctx.attr.shared[CcSharedLibraryInfo]
    linker_input = cc_common.create_linker_input(
        owner = ctx.label,
        libraries = depset(shared.linker_input.libraries),
    )
    return [
        ctx.attr.shared[DefaultInfo],
        shared,
        CcInfo(
            compilation_context = ctx.attr.library[CcInfo].compilation_context,
            linking_context = cc_common.create_linking_context(
                linker_inputs = depset([linker_input]),
            ),
        ),
    ]

shared_library = rule(
    implementation = _shared_library_impl,
    doc = "Expose a cc_library's public headers and link its shared library.",
    attrs = {
        "library": attr.label(mandatory = True, providers = [CcInfo]),
        "shared": attr.label(mandatory = True, providers = [CcSharedLibraryInfo]),
    },
    provides = [CcInfo, CcSharedLibraryInfo],
)
