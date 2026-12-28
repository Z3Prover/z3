# Certified reducers extracted from F*: plain C with no arena C++, used by the certified
# adapters. The byte-hash gate below covers these files.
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

z3_add_component(arena
  SOURCES
    arena_array_rewriter.cpp
    arena_basic_rewriter.cpp
    arena_builder.cpp
    arena_bv_sharing.cpp
    arena_certified_arith_rewriter.cpp
    arena_certified_array_rewriter.cpp
    arena_certified_basic_rewriter.cpp
    arena_certified_bv_rewriter.cpp
    arena_certified_datatype_rewriter.cpp
    arena_certified_ff_rewriter.cpp
  arena_certified_finite_set_rewriter.cpp
    arena_certified_fpa_rewriter.cpp
    arena_certified_pb_rewriter.cpp
    arena_certified_rewrite_builder.cpp
    arena_certified_seq_rewriter.cpp
    arena_bv_rewriter.cpp
    arena_cross_theory_rewriter.cpp
    arena_der_rewriter.cpp
    arena_factor_rewriter.cpp
    arena_legacy_rewriter.cpp
    arena_lookahead_rewriter.cpp
    arena_proof.cpp
    arena_proof_trace.cpp
    arena_quantifier_rewriter.cpp
    arena_query_lookahead.cpp
    arena_query_view.cpp
    arena_rewriter.cpp
    arena_session.cpp
    rewrite_arena.cpp
  COMPONENT_DEPENDENCIES
    ast
    params
    util
    # ARENA2_PLAN.md 19.5: generated certified kernels (C, hash-gated).
    arena_certified
    # ARENA2_PLAN.md 14: legacy theory rewriters as a selectable rule source.
    rewriter
)

# Equation solving and assertion orchestration need the bit-blaster; arena core must not.
z3_add_component(arena_pipeline
  SOURCES
    arena_assertion_bridge.cpp
    arena_context_solver.cpp
    arena_linear_bv.cpp
    arena_solve_eqs.cpp
    arena_solve_eqs_plugin.cpp
    arena_solve_eqs_theory_plugins.cpp
    arena_value_propagator.cpp
  COMPONENT_DEPENDENCIES
    arena
    bit_blaster
)
