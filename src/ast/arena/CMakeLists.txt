z3_add_component(arena
  SOURCES
    arena_der_rewriter.cpp
    arena_rewriter.cpp
    arith_rewriter.cpp
    factor_rewriter.cpp
    array_rewriter.cpp
    basic_rewriter.cpp
    bv_rewriter.cpp
    char_rewriter.cpp
    certified_basic_rewriter.cpp
    certified_arith_rewriter.cpp
    certified_bv_rewriter.cpp
    certified_seq_rewriter.cpp
    certified_finite_set_rewriter.cpp
    certified_array_rewriter.cpp
    certified_datatype_rewriter.cpp
    certified_ff_rewriter.cpp
    certified_pb_rewriter.cpp
    certified_fpa_rewriter.cpp
    certified_rewrite_builder.cpp
    cross_theory_rewriter.cpp
    datatype_rewriter.cpp
    dl_rewriter.cpp
    ff_rewriter.cpp
    finite_set_rewriter.cpp
    fpa_rewriter.cpp
    lookahead_rewriter.cpp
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
    proof_trace.cpp
    pb_rewriter.cpp
    query_view.cpp
    query_lookahead.cpp
    quantifier_rewriter.cpp
    recfun_rewriter.cpp
    rewrite_builder.cpp
    rewrite_session.cpp
    rewrite_arena.cpp
    rewrite_arena_bridge.cpp
    rewrite_arena_proof.cpp
    seq_rewriter.cpp
  COMPONENT_DEPENDENCIES
    ast
    params
    util
)

z3_add_component(arena_pipeline
  SOURCES
    assertion_bridge.cpp
    context_solver.cpp
    linear_bv.cpp
    value_propagator.cpp
    solve_eqs_arena.cpp
    solve_eqs_plugin.cpp
    solve_eqs_theory_plugins.cpp
  COMPONENT_DEPENDENCIES
    arena
    bit_blaster
)

set_target_properties(arena PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON C_EXTENSIONS OFF)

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
