# Certified reducers extracted from F*: plain C with no arena C++, shared by the
# arena and arena2 adapters. The byte-hash gate below covers these files.
z3_add_component(arena_certified
  SOURCES
    generated/Z3_Arena_Bool_Rewriter.c
    generated/Z3_Arena_Bool_Choice.c
    generated/Z3_Arena_Arith_Rewriter.c
    generated/Z3_Arena_Complex_Rewriter.c
    generated/Z3_Arena_Bv_Rewriter.c
    generated/Z3_Arena_Seq_Rewriter.c
    generated/Z3_Arena_FiniteSet_Rewriter.c
    generated/Z3_Arena_Array_Rewriter.c
    generated/Z3_Arena_Datatype_Rewriter.c
    generated/Z3_Arena_FiniteField_Rewriter.c
    generated/Z3_Arena_Pb_Rewriter.c
    generated/Z3_Arena_FloatingPoint_Rewriter.c
    generated/Z3_Arena_FloatingPoint_Arithmetic.c
    generated/Z3_Arena_Protocol.c
  COMPONENT_DEPENDENCIES
    util
)

# The arena1 C++ components (arena, arena_pipeline) are retired (ARENA2_PLAN.md 19.6, N7);
# their sources stay in this directory for reference.

set_target_properties(arena_certified PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON C_EXTENSIONS OFF)

file(READ "${CMAKE_CURRENT_SOURCE_DIR}/generated/Z3_Arena_Protocol.json" pilot_provenance)
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS
             "${CMAKE_CURRENT_SOURCE_DIR}/generated/Z3_Arena_Protocol.json")
string(JSON verified GET "${pilot_provenance}" verified)
if(NOT verified)
  message(FATAL_ERROR "Arena reducers were not verified")
endif()
string(JSON count LENGTH "${pilot_provenance}" files)
math(EXPR last "${count} - 1")
foreach(i RANGE 0 ${last})
  string(JSON path MEMBER "${pilot_provenance}" files ${i})
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${PROJECT_SOURCE_DIR}/${path}")
  file(SHA256 "${PROJECT_SOURCE_DIR}/${path}" actual)
  string(JSON expected GET "${pilot_provenance}" files "${path}")
  if(NOT actual STREQUAL expected)
    message(FATAL_ERROR "Arena certified reducer ${path} differs; regenerate with fstar/tools/build_arena_pilot.py")
  endif()
endforeach()
