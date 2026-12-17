"""Extract exact rewrite proofs, replay them in Pulse, and update the matrix.

Run the native phase on the host that built test-z3. The pulse phase runs on
Linux (WSL is supported) with a Cherry-capable F* and GCC 15 or newer.
For optional Carcara/sea-arena-lean replay after extract, see external.py.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from graphlib import TopologicalSorter
import hashlib
import importlib
import importlib.util
from functools import lru_cache
import json
import os
from pathlib import Path
import platform
import re
import shlex
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent
REPORT = ROOT / "ArenaCertified.md"
REPLAYABLE = {"PASS", "MISMATCH", "NO_REWRITE"}
CONTROLS = {2001: ("disconnected_transitivity", 4294967295),
            2002: ("missing_congruence_premise", 4294967295),
            2003: ("wrong_advertised_root", 4294967295),
            2004: ("false_rewrite_leaf", 1),
            2005: ("distinct_bit_addresses", 1),
            2006: ("complemented_zero_fill", 1),
            2007: ("composed_bitwise_slice", 0),
            2008: ("modular_arithmetic_projection", 0),
            2009: ("lost_low_bit_carry", 1),
            2010: ("insufficient_slice_precision", 1),
            2011: ("lost_narrow_word_overflow", 1),
            2012: ("periodic_slice_expansion", 0),
            2013: ("incorrect_repeat_period", 1),
            2014: ("truncated_repeat_high_bit", 1),
            2015: ("constant_rotation_expansion", 0),
            2016: ("incorrect_rotation_direction", 1),
            2017: ("incorrect_rotation_modulus", 1),
            2018: ("wide_rotation_amount", 0),
            2019: ("truncated_rotation_amount", 1),
            2020: ("arithmetic_shift_expansion", 0),
            2021: ("incorrect_shift_sign_fill", 1),
            2022: ("incorrectly_wrapped_shift_count", 1),
            2023: ("wide_arithmetic_shift_saturation", 0),
            2024: ("truncated_shift_count", 1),
            2025: ("conditional_extract_distribution", 0),
            2026: ("mismatched_conditional_guard", 1),
            2027: ("swapped_conditional_branches", 1),
            2028: ("truncated_conditional_branch", 1),
            2029: ("wide_conditional_projection", 0),
            2030: ("one_bit_equality_projection", 0),
            2031: ("truncated_guard_bit_index", 1),
            2032: ("conditional_arithmetic_sign_fill", 0),
            2033: ("inverted_sign_guard", 1),
            2034: ("boolean_bit_predicate_equality", 0),
            2035: ("inverted_bit_predicate_equality", 1),
            2036: ("wide_guard_projection", 0),
            2037: ("malformed_bit_predicate", 1),
            2038: ("opaque_guard_budget_fallback", 0),
            2039: ("packed_word_concatenation", 0),
            2040: ("reversed_packed_bit_order", 1),
            2041: ("packed_word_bit_selection", 0),
            2042: ("wrong_packed_bit_index", 1),
            2043: ("wide_packed_bit_selection", 0),
            2044: ("truncated_packed_high_bit", 1),
            2045: ("boolean_or_bit_projection", 0),
            2046: ("boolean_xor_bit_projection", 0),
            2047: ("nary_boolean_and_bit_projection", 0),
            2048: ("confused_or_and_xor", 1),
            2049: ("confused_and_and_or", 1),
            2050: ("wide_boolean_connector_projection", 0),
            2051: ("malformed_boolean_connector", 1),
            2052: ("nary_boolean_or_bit_projection", 0),
            2053: ("dropped_nary_or_operand", 1),
            2054: ("wide_nary_or_high_bit", 0),
            2055: ("malformed_nary_or_declaration", 1),
            2056: ("empty_boolean_or", 0),
            2057: ("unary_boolean_or", 0),
            2058: ("nary_or_boolean_budget_fallback", 0),
            2059: ("nary_or_packed_budget_fallback", 0),
            2060: ("inverted_nary_or_budget_fallback", 1),
            2061: ("unary_xnor_complement", 0),
            2062: ("unary_xnor_complement_wide", 0),
            2063: ("unary_xnor_complement_256", 0),
            2064: ("unary_xnor_missing_complement", 1),
            2065: ("unary_xnor_wrong_operand", 1),
            2066: ("binary_xnor_wrong_unary_complement", 1),
            2067: ("empty_xnor_not_unary", 1),
            2068: ("unary_xnor_extra_parameter", 1),
            2069: ("unary_xnor_wrong_width", 1),
            2070: ("unary_xnor_wrong_high_bit", 1),
            2071: ("unary_xnor_budget_fallback", 0),
            2072: ("unary_xnor_inverted_budget_fallback", 1),
            2073: ("nested_unary_xnor_complement", 0),
            2074: ("unsigned_ule_reflexivity", 0),
            2075: ("unsigned_ult_reflexivity", 0),
            2076: ("wide_unsigned_uge_reflexivity", 0),
            2077: ("unsigned_strict_normalization", 0),
            2078: ("unsigned_greater_normalization", 0),
            2079: ("unsigned_zero_lower_bound", 0),
            2080: ("reverse_unsigned_normalization", 0),
            2081: ("inverted_unsigned_reflexivity", 1),
            2082: ("unsigned_strict_wrong_direction", 1),
            2083: ("unsigned_extra_width_parameter", 1),
            2084: ("unsigned_wrong_operand_width", 1),
            2085: ("unsigned_wrong_result_sort", 1),
            2086: ("unsigned_empty_arity", 1),
            2087: ("unsigned_unknown_operator", 1),
            2088: ("unsigned_width_over_limit", 1),
            2089: ("mixed_ite_numeral_equality", 0),
            2090: ("mixed_ite_wrong_connective", 1),
            2091: ("unsigned_width_limit_boundary", 0),
            2092: ("unsigned_unscoped_operand", 1),
            2093: ("unsigned_256_bit_reflexivity", 0),
            2094: ("binary_nand_complement", 0),
            2095: ("binary_nand_demorgan", 0),
            2096: ("binary_nor_complement", 0),
            2097: ("binary_xnor_complement", 0),
            2098: ("binary_nor_65_bit", 0),
            2099: ("binary_xnor_256_bit", 0),
            2100: ("binary_nand_one_bit", 0),
            2101: ("binary_nand_missing_complement", 1),
            2102: ("binary_nor_wrong_base", 1),
            2103: ("binary_xnor_wrong_operand", 1),
            2104: ("binary_nand_bad_parameters", 1),
            2105: ("binary_nor_bad_range", 1),
            2106: ("binary_xnor_bad_domain", 1),
            2107: ("ternary_nand_wrong_tail", 1),
            2108: ("ternary_nor_wrong_tail", 1),
            2109: ("ternary_xnor_opaque", 1),
            2110: ("unary_nand_complement", 0),
            2111: ("unary_nor_complement", 0),
            2112: ("empty_nand_opaque", 1),
            2113: ("binary_nand_bad_width", 1),
            2114: ("binary_xnor_wrong_high_bit", 1),
            2115: ("binary_nand_opaque_budget_fallback", 0),
            2116: ("binary_nor_opaque_budget_fallback", 0),
            2117: ("binary_xnor_opaque_budget_fallback", 0),
            2118: ("binary_nand_budget_wrong_complement", 1),
            2119: ("binary_nor_wrong_high_bit", 1),
            2120: ("binary_xnor_bad_parameters", 1),
            2121: ("unary_xnor_over_opaque_nand_budget", 0),
            2122: ("unary_xnor_over_opaque_nor_budget", 0),
            2123: ("unary_xnor_over_opaque_binary_xnor_budget", 0),
            2124: ("unary_xnor_opaque_binary_budget_wrong_complement", 1),
            2125: ("odd_coefficient_equality", 0),
            2126: ("even_coefficient_cancellation_rejected", 1),
            2127: ("odd_coefficient_equality_65_bit", 0),
            2128: ("odd_coefficient_wrong_constant", 1),
            2129: ("product_commutativity_256_bit", 0),
            2130: ("total_unsigned_division_zero_65_bit", 0),
            2131: ("division_zero_wrong_result", 1),
            2132: ("division_nonidentity_divisor", 1),
            2133: ("unsigned_strict_zero_endpoint_65_bit", 0),
            2134: ("unsigned_strict_zero_wrong_truth", 1),
            2135: ("total_unsigned_predecessor_remainder_65_bit", 0),
            2136: ("predecessor_remainder_wrong_offset", 1),
            2137: ("signed_minimum_endpoint_65_bit", 0),
            2138: ("signed_minimum_not_universal_upper_bound", 1),
            2139: ("signed_strict_reversal_256_bit", 0),
            2140: ("signed_strict_wrong_reversal", 1),
            2141: ("signed_division_width_one_minus_one", 0),
            2142: ("signed_modulo_not_remainder", 1),
            2143: ("signed_modulo_positive_divisor", 0),
            2144: ("signed_remainder_not_modulo", 1),
            2145: ("signed_division_minimum_overflow", 0),
            2146: ("signed_negative_division_zero_wrong_result", 1),
            2147: ("signed_negative_division_zero", 0),
            2148: ("signed_positive_division_zero_wrong_result", 1),
            2149: ("signed_positive_division_zero", 0),
            2150: ("signed_comparison_extra_parameter", 1),
            2151: ("signed_concat_common_prefix_65_bit", 0),
            2152: ("signed_concat_suffix_must_be_unsigned", 1),
            2153: ("signed_concat_common_postfix_256_bit", 0),
            2154: ("signed_concat_prefix_must_stay_signed", 1),
            2155: ("signed_concat_one_bit_suffix", 0),
            2156: ("signed_zero_dividend_remainder_65_bit", 0),
            2157: ("signed_unsigned_zero_remainder_join_256_bit", 0),
            2158: ("signed_zero_dividend_quotient_not_constant", 1),
            2159: ("signed_zero_dividend_wrong_remainder", 1),
            2160: ("signed_concat_malformed_segment_widths", 1),
            2161: ("symbolic_ashr_zero_65_bit", 0),
            2162: ("symbolic_ashr_zero_wrong_result", 1),
            2163: ("symbolic_ashr_ones_not_zero", 1),
            2164: ("symbolic_signed_div0_one_bit", 0),
            2165: ("symbolic_signed_div0_256_bit", 0),
            2166: ("symbolic_signed_div0_wrong_sign_bit", 1),
            2167: ("symbolic_signed_div0_reversed_choices", 1),
            2168: ("unequal_concat_prefix_order_65_bit", 0),
            2169: ("unequal_concat_prefix_order_256_bit_false", 0),
            2170: ("equal_concat_prefix_not_decisive", 1),
            2171: ("modular_addition_through_choice_65_bit", 0),
            2172: ("modular_addition_choice_wrong_branch", 1),
            2173: ("symbolic_shift_extra_parameter", 1),
            2174: ("bit0_numeral_alias", 0),
            2175: ("bit1_numeral_alias", 0),
            2176: ("bit1_wrong_numeral", 1),
            2177: ("bvcomp_definition_65_bit", 0),
            2178: ("bvcomp_definition_wrong_branches_256_bit", 1),
            2179: ("bvredor_definition_256_bit", 0),
            2180: ("bvredand_definition_65_bit", 0),
            2181: ("boolean_carry_definition", 0),
            2182: ("boolean_xor3_definition", 0),
            2183: ("boolean_carry_is_not_xor3", 1),
            2184: ("bvcomp_opaque_lookalike", 1),
            2185: ("bvcomp_wrong_result_width", 1),
            2186: ("bvcomp_extra_parameter", 1),
            2187: ("bvcomp_wrong_arity", 1),
            2188: ("boolean_carry_extra_parameter", 1),
            2189: ("boolean_carry_opaque_lookalike", 1),
            2190: ("bit1_wrong_width_metadata", 1),
            2191: ("bvredor_wrong_operand_width", 1),
            2192: ("boolean_carry_wrong_arity", 1),
            2193: ("empty_distinct_true", 0),
            2194: ("singleton_distinct_true", 0),
            2195: ("two_booleans_not_pigeonhole", 1),
            2196: ("three_boolean_distinct_false", 0),
            2197: ("three_one_bit_distinct_false", 0),
            2198: ("two_bit_distinct_exact_capacity", 1),
            2199: ("five_two_bit_distinct_false", 0),
            2200: ("three_bit_distinct_below_capacity", 1),
            2201: ("wide_distinct_capacity_not_truncated", 1),
            2202: ("distinct_opaque_lookalike", 1),
            2203: ("distinct_extra_parameter", 1),
            2204: ("distinct_mixed_operand_sorts", 1),
            2205: ("distinct_pigeonhole_wrong_target", 1),
            2206: ("unknown_sort_has_no_cardinality", 1),
            2207: ("datatype_sort_has_no_inferred_cardinality", 1),
            2208: ("generic_reflexive_equality", 0),
            2209: ("generic_ite_true", 0),
            2210: ("generic_ite_opaque_lookalike", 1),
            2211: ("generic_ite_unjustified_branch", 1),
            2212: ("generic_ite_false", 0),
            2213: ("generic_ite_equal_branches", 0),
            2214: ("word_equality_partition", 0),
            2215: ("word_equality_missing_partition", 1),
            2216: ("interleaved_literal_equality", 0),
            2217: ("interleaved_literal_wrong_target", 1),
            2218: ("word_equality_bitblast", 0),
            2219: ("word_equality_missing_bit", 1),
            2220: ("wide_word_equality_partition", 0),
            2221: ("word_equality_width_bound", 1),
            2222: ("unsigned_zero_prefix_rhs", 0),
            2223: ("unsigned_zero_prefix_lhs", 0),
            2224: ("unsigned_numeral_native_split", 0),
            2225: ("unsigned_split_wrong_connective", 1),
            2226: ("unsigned_split_wrong_guard", 1),
            2227: ("unsigned_split_opaque_implication", 1),
            2228: ("unsigned_split_wide_prefix", 0),
            2229: ("unsigned_split_wide_numeral", 0),
            2230: ("unsigned_split_truncated_numeral", 1),
            2231: ("unsigned_split_nonzero_prefix", 1),
            2232: ("power_two_multiplication", 0),
            2233: ("non_power_two_multiplication", 1),
            2234: ("power_two_division", 0),
            2235: ("power_two_wrong_zero_division", 1),
            2236: ("power_two_wide_multiplication", 0),
            2237: ("power_two_wrong_wide_multiplier", 1),
            2238: ("power_two_wide_division", 0),
            2239: ("power_two_wrong_wide_divisor", 1),
            2240: ("power_two_remainder_mask", 0),
            2241: ("power_two_wrong_remainder_mask", 1),
            2242: ("power_two_wide_remainder_mask", 0),
            2243: ("power_two_truncated_remainder_mask", 1),
            2244: ("carry_free_block_addition_to_or", 0),
            2245: ("carry_free_block_addition_to_concat", 0),
            2246: ("block_addition_overlapping_low_bits", 1),
            2247: ("block_addition_overlapping_high_bits", 1),
            2248: ("carry_free_wide_block_addition", 0),
            2249: ("block_addition_missing_low_word", 1),
            2250: ("logical_self_shift_zero", 0),
            2251: ("logical_self_shift_reverse", 0),
            2252: ("logical_self_shift_width_one", 0),
            2253: ("logical_self_shift_wide_word", 0),
            2254: ("logical_shift_distinct_count", 1),
            2255: ("left_self_shift_not_zero", 1),
            2256: ("arithmetic_self_shift_not_zero", 1),
            2257: ("logical_self_shift_wrong_result", 1),
            2258: ("logical_self_shift_opaque_metadata", 1),
            2259: ("logical_self_shift_over_width_limit", 1),
            2260: ("low_product_mask", 0),
            2261: ("low_product_mask_reverse", 0),
            2262: ("low_product_mask_swapped", 0),
            2263: ("low_product_mask_wide", 0),
            2264: ("low_product_mask_exposes_product_bit", 1),
            2265: ("low_product_mask_wrong_multiplier", 1),
            2266: ("low_product_mask_wide_wrong_mask", 1),
            2267: ("low_product_mask_opaque_metadata", 1),
            2268: ("low_product_mask_wrong_result", 1),
            2269: ("low_product_mask_over_width_limit", 1),
            2270: ("symbolic_shift_product", 0),
            2271: ("symbolic_shift_product_reverse", 0),
            2272: ("symbolic_shift_product_width_one", 0),
            2273: ("symbolic_shift_product_wide", 0),
            2274: ("symbolic_shift_product_wrong_count", 1),
            2275: ("symbolic_shift_product_wrong_shift_kind", 1),
            2276: ("symbolic_shift_product_wrong_product", 1),
            2277: ("symbolic_shift_product_arithmetic_source", 1),
            2278: ("symbolic_shift_product_opaque_metadata", 1),
            2279: ("symbolic_shift_product_over_width_limit", 1),
            2280: ("guarded_nested_shift", 0),
            2281: ("guarded_nested_shift_reverse", 0),
            2282: ("guarded_nested_shift_width_one", 0),
            2283: ("guarded_nested_shift_wide", 0),
            2284: ("guarded_nested_shift_wrong_count_operator", 1),
            2285: ("guarded_nested_shift_reversed_guard", 1),
            2286: ("guarded_nested_shift_wrong_else_value", 1),
            2287: ("guarded_nested_shift_missing_guard", 1),
            2288: ("guarded_nested_shift_opaque_ite", 1),
            2289: ("guarded_nested_shift_over_width_limit", 1),
            2290: ("modular_offset_self_bound", 0),
            2291: ("modular_offset_self_bound_reverse", 0),
            2292: ("modular_offset_difference", 0),
            2293: ("modular_offset_wrap_interval", 0),
            2294: ("modular_offset_self_bound_wide", 0),
            2295: ("modular_offset_interval_width_one", 0),
            2296: ("modular_offset_wrong_self_bound", 1),
            2297: ("modular_offset_wrong_difference", 1),
            2298: ("modular_offset_interval_off_by_one", 1),
            2299: ("modular_offset_changed_tail", 1),
            2300: ("integer_polynomial_distribution", 0),
            2301: ("integer_polynomial_wrong_factor", 1),
            2302: ("real_polynomial_distribution", 0),
            2303: ("real_polynomial_wrong_factor", 1),
            2304: ("integer_polynomial_repeated_factors", 0),
            2305: ("integer_polynomial_wrong_multiplicity", 1),
            2306: ("integer_equality_to_bounds", 0),
            2307: ("integer_equality_wrong_bound_direction", 1),
            2308: ("real_equality_to_bounds", 0),
            2309: ("real_equality_wrong_bound_direction", 1),
            2310: ("integer_division_negative_literal", 0),
            2311: ("integer_division_wrong_negative_quotient", 1),
            2312: ("integer_modulo_negative_literal", 0),
            2313: ("integer_modulo_wrong_negative_remainder", 1),
            2314: ("integer_division_unit", 0),
            2315: ("integer_division_negative_unit", 0),
            2316: ("integer_division_wrong_negative_unit", 1),
            2317: ("integer_modulo_negative_unit", 0),
            2318: ("integer_modulo_idempotent_positive", 0),
            2319: ("integer_modulo_idempotent_negative", 0),
            2320: ("integer_modulo_wrong_nested_divisor", 1),
            2321: ("integer_division_zero_divisor_refusal", 1),
            2322: ("integer_modulo_zero_divisor_refusal", 1),
            2323: ("integer_division_uninterpreted_refusal", 1),
            2324: ("integer_division_parameterized_refusal", 1),
            2325: ("integer_remainder_not_modulo", 1),
            2326: ("to_real_nonlinear_product", 0),
            2327: ("to_real_wrong_product_factor", 1),
            2328: ("to_real_uninterpreted_refusal", 1),
            2329: ("to_real_parameterized_refusal", 1),
            2330: ("int_to_bv_numeral", 0),
            2331: ("unsigned_conversion_roundtrip", 0),
            2332: ("unsigned_conversion_narrowing", 0),
            2333: ("unsigned_conversion_widening", 0),
            2334: ("signed_conversion_narrowing", 0),
            2335: ("signed_conversion_widening", 0),
            2336: ("int_to_bv_addition", 0),
            2337: ("int_to_bv_subtraction", 0),
            2338: ("signed_to_integer_expansion", 0),
            2339: ("unsigned_to_integer_numeral", 0),
            2340: ("signed_to_integer_numeral", 0),
            2341: ("unsigned_to_integer_concat", 0),
            2342: ("unsigned_to_integer_constant_equality", 0),
            2343: ("unsigned_to_integer_width_alignment", 0),
            2344: ("negative_int_to_bit", 0),
            2345: ("wide_integer_conversion", 0),
            2346: ("wide_signed_conversion_narrowing", 0),
            2347: ("sign_bit_conversion_widening", 0),
            2348: ("unsigned_to_integer_upper_bound", 0),
            2349: ("unsigned_to_integer_negative_bound", 0),
            2350: ("int_to_bv_negation", 0),
            2351: ("int_to_bv_scaled_product", 0),
            2352: ("opaque_int_to_bv_refusal", 1),
            2353: ("conversion_extra_parameter_refusal", 1),
            2354: ("conversion_wrong_domain_refusal", 1),
            2355: ("conversion_zero_width_refusal", 1),
            2356: ("conversion_excess_width_refusal", 1),
            2357: ("signed_conversion_zero_fill_refusal", 1),
            2358: ("unsigned_conversion_sign_fill_refusal", 1),
            2359: ("conversion_wrong_slice_refusal", 1),
            2360: ("conversion_lost_narrow_overflow_refusal", 1),
            2361: ("conversion_wrapped_integer_equality_refusal", 1),
            2362: ("signed_unsigned_integer_confusion_refusal", 1),
            2363: ("conversion_wrong_source_width_refusal", 1),
            2364: ("signed_conversion_swapped_branches_refusal", 1),
            2365: ("int_to_bv_nonlinear_product", 0),
            2366: ("int_to_bv_nary_nonlinear_product", 0),
            2367: ("int_to_bv_changed_factor_refusal", 1),
            2368: ("unsigned_integer_equality_native_zero_extension", 0),
            2369: ("unsigned_integer_equality_wrong_sign_extension_refusal", 1),
            2370: ("unsigned_integer_equality_wrong_extension_width_refusal", 1),
            2400: ("floor_negative_rational", 0),
            2401: ("floor_wrong_negative_rounding", 1),
            2402: ("floor_integer_embedding", 0),
            2403: ("floor_wrong_integer_embedding", 1),
            2404: ("floor_integral_product_distribution", 0),
            2405: ("floor_fractional_product_refusal", 1),
            2406: ("floor_integral_sum_distribution", 0),
            2407: ("floor_fractional_sum_refusal", 1),
            2408: ("is_int_nonintegral_rational", 0),
            2409: ("is_int_wrong_rational_truth", 1),
            2410: ("is_int_integral_rational", 0),
            2411: ("is_int_integral_polynomial", 0),
            2412: ("is_int_defining_equality", 0),
            2413: ("is_int_unjustified_truth_refusal", 1),
            2414: ("to_int_uninterpreted_refusal", 1),
            2415: ("to_int_parameterized_refusal", 1),
            2416: ("is_int_uninterpreted_refusal", 1),
            2417: ("is_int_parameterized_refusal", 1),
            2418: ("to_int_wrong_name_refusal", 1),
            2419: ("is_int_named_sort_refusal", 1),
            2420: ("is_int_wrong_name_refusal", 1),
            2421: ("floor_integral_translation", 0),
            2422: ("floor_wrong_translation_offset", 1),
            2423: ("floor_partially_integral_product_refusal", 1)}
def add_controls(controls):
    repeated = CONTROLS.keys() & controls.keys()
    if repeated:
        raise ValueError(f"Duplicate replay control IDs: {sorted(repeated)}")
    CONTROLS.update(controls)


add_controls({
    9000: ("sign_square_nonnegative", 0),
    9001: ("sign_square_wrong_truth", 1),
    9002: ("sign_paired_product", 0),
    9003: ("sign_odd_product_refusal", 1),
    9004: ("sign_sum_negative_bound_false", 0),
    9005: ("sign_sum_wrong_truth", 1),
    9006: ("sign_sum_lower_bound", 0),
    9007: ("sign_real_strict_lower_bound", 0),
    9008: ("sign_real_sum_negative_refusal", 1),
    9009: ("sign_square_strict_refusal", 1),
    9010: ("sign_nonpositive_dual", 0),
    9011: ("sign_nonpositive_wrong_truth", 1),
    9012: ("sign_zero_coefficient", 0),
    9013: ("sign_parameterized_multiply_refusal", 1),
    9014: ("sign_untagged_multiply_refusal", 1),
    9015: ("sign_wrong_name_multiply_refusal", 1),
    9016: ("sign_sum_negative_equality_false", 0),
    9017: ("sign_sum_negative_equality_wrong_truth", 1),
    9020: ("floor_comparison_upper_bound", 0),
    9021: ("floor_comparison_wrong_strictness", 1),
    9022: ("floor_comparison_lower_bound", 0),
    9023: ("floor_comparison_strict_upper_bound", 0),
    9024: ("floor_comparison_strict_lower_bound", 0),
    9025: ("floor_comparison_equality_interval", 0),
    9026: ("floor_comparison_open_lower_refusal", 1),
    9027: ("floor_comparison_negative_bound", 0),
    9028: ("floor_comparison_untagged_refusal", 1),
    9029: ("floor_comparison_parameterized_refusal", 1),
    9030: ("floor_comparison_wrong_name_refusal", 1),
    9031: ("floor_comparison_wrong_offset_refusal", 1),
    9032: ("floor_comparison_closed_upper_refusal", 1),
    9040: ("zero_square_sum_nonpositive", 0),
    9041: ("zero_integer_square_sum", 0),
    9042: ("zero_real_square_sum", 0),
    9043: ("zero_integer_product", 0),
    9044: ("zero_real_product_permutation", 0),
    9045: ("zero_factored_product", 0),
    9046: ("zero_sum_wrong_connector", 1),
    9047: ("zero_product_wrong_connector", 1),
    9048: ("zero_sum_strict_bound_refusal", 1),
    9049: ("zero_sum_wrong_bound", 1),
    9050: ("zero_product_changed_factor", 1),
    9051: ("zero_product_untagged_refusal", 1),
    9052: ("zero_product_parameterized_refusal", 1),
    9060: ("consecutive_integer_successor", 0),
    9061: ("consecutive_successor_permutation", 0),
    9062: ("consecutive_integer_predecessor", 0),
    9063: ("consecutive_predecessor_permutation", 0),
    9064: ("consecutive_wrong_truth", 1),
    9065: ("consecutive_positive_offset_two_refusal", 1),
    9066: ("consecutive_negative_offset_two_refusal", 1),
    9067: ("consecutive_strict_bound_refusal", 1),
    9068: ("consecutive_changed_variable", 1),
    9069: ("consecutive_real_successor_refusal", 1),
    9070: ("consecutive_real_predecessor_refusal", 1),
    9071: ("consecutive_parameterized_offset_refusal", 1),
    9080: ("product_sign_integer", 0),
    9081: ("product_sign_factor_permutation", 0),
    9082: ("product_sign_integer_factoring", 0),
    9083: ("product_sign_real", 0),
    9084: ("product_sign_real_factoring", 0),
    9085: ("product_sign_strict_bound_refusal", 1),
    9086: ("product_sign_nonzero_bound_refusal", 1),
    9087: ("product_sign_equal_signs_refusal", 1),
    9088: ("product_sign_missing_zero_refusal", 1),
    9089: ("product_sign_changed_factor_refusal", 1),
    9090: ("product_sign_parameterized_negation_refusal", 1),
    9091: ("product_sign_parameterized_comparison_refusal", 1),
    9092: ("product_sign_zero_conjunction_refusal", 1),
    9100: ("cast_comparison_nonstrict", 0),
    9101: ("cast_comparison_strict", 0),
    9102: ("cast_comparison_ge", 0),
    9103: ("cast_comparison_gt", 0),
    9104: ("cast_comparison_equality", 0),
    9105: ("cast_comparison_compound_integer", 0),
    9106: ("cast_comparison_changed_relation_refusal", 1),
    9107: ("cast_comparison_nonzero_bound_refusal", 1),
    9108: ("cast_comparison_swapped_operands_refusal", 1),
    9109: ("cast_comparison_untagged_embedding_refusal", 1),
    9110: ("cast_comparison_parameterized_floor_refusal", 1),
    9111: ("cast_comparison_missing_negation_refusal", 1),
    9120: ("guarded_self_division", 0),
    9121: ("guarded_self_modulo", 0),
    9122: ("guarded_symbolic_modulo_idempotence", 0),
    9123: ("guarded_compound_self_division", 0),
    9124: ("guarded_compound_self_modulo", 0),
    9125: ("guarded_compound_modulus_idempotence", 0),
    9126: ("guarded_division_zero_value_refusal", 1),
    9127: ("guarded_modulo_zero_value_refusal", 1),
    9128: ("guarded_modulo_missing_zero_nesting_refusal", 1),
    9129: ("guarded_division_wrong_nonzero_value_refusal", 1),
    9130: ("guarded_division_untagged_operator_refusal", 1),
    9131: ("guarded_modulo_dropped_zero_branch_refusal", 1),
    9140: ("modular_positive_coefficients", 0),
    9141: ("modular_negative_divisor_coefficients", 0),
    9142: ("modular_symbolic_multiple", 0),
    9143: ("modular_negated_divisor", 0),
    9144: ("modular_opaque_integer_atom", 0),
    9145: ("modular_zero_divisor_congruence", 0),
    9146: ("modular_wrong_coefficient_refusal", 1),
    9147: ("modular_wrong_constant_refusal", 1),
    9148: ("modular_changed_divisor_refusal", 1),
    9149: ("modular_symbolic_remainder_offset_refusal", 1),
    9150: ("modular_nonunit_negation_refusal", 1),
    9151: ("modular_invented_zero_divisor_value_refusal", 1),
    9152: ("modular_untagged_operator_refusal", 1),
    9153: ("modular_parameterized_operator_refusal", 1),
    9160: ("modular_nested_sum_positive", 0),
    9161: ("modular_nested_sum_negative_divisor", 0),
    9162: ("modular_nested_product_left", 0),
    9163: ("modular_nested_sum_right", 0),
    9164: ("modular_common_factor_positive", 0),
    9165: ("modular_common_factor_negative_divisor", 0),
    9166: ("modular_conditional_divisor", 0),
    9167: ("modular_conditional_zero_divisor", 0),
    9168: ("modular_nested_changed_divisor_refusal", 1),
    9169: ("modular_nested_zero_divisor_refusal", 1),
    9170: ("modular_common_factor_wrong_divisor_refusal", 1),
    9171: ("modular_common_factor_changed_factor_refusal", 1),
    9172: ("modular_common_zero_factor_refusal", 1),
    9173: ("modular_conditional_swapped_branches_refusal", 1),
    9174: ("modular_conditional_changed_guard_refusal", 1),
    9175: ("modular_nested_parameterized_operator_refusal", 1),
    9176: ("modular_nested_product_right", 0),
    9180: ("quotient_constant_extraction", 0),
    9181: ("quotient_symbolic_extraction", 0),
    9182: ("quotient_negative_divisor_extraction", 0),
    9183: ("quotient_positive_common_factor", 0),
    9184: ("quotient_polynomial_common_factor", 0),
    9185: ("quotient_extraction_right_operand", 0),
    9186: ("quotient_negative_constant_extraction", 0),
    9187: ("quotient_negative_divisor_common_factor", 0),
    9188: ("quotient_zero_divisor_extraction_refusal", 1),
    9189: ("quotient_wrong_extracted_factor_refusal", 1),
    9190: ("quotient_changed_residual_divisor_refusal", 1),
    9191: ("quotient_wrong_reduced_numerator_refusal", 1),
    9192: ("quotient_wrong_reduced_divisor_refusal", 1),
    9193: ("quotient_zero_divisor_scaling_refusal", 1),
    9194: ("quotient_untagged_operator_refusal", 1),
    9195: ("quotient_parameterized_addition_refusal", 1),
    9200: ("quotient_guarded_symbolic_cancellation", 0),
    9201: ("quotient_guarded_distributed_numerator", 0),
    9202: ("quotient_guarded_compound_divisor", 0),
    9203: ("quotient_guarded_right_factor", 0),
    9204: ("quotient_guarded_wrong_factor_refusal", 1),
    9205: ("quotient_guarded_missing_guard_refusal", 1),
    9206: ("quotient_guarded_invented_zero_value_refusal", 1),
    9207: ("quotient_guarded_changed_zero_numerator_refusal", 1),
    9208: ("quotient_guarded_changed_guard_refusal", 1),
    9209: ("quotient_guarded_untagged_operator_refusal", 1),
    9210: ("quotient_guarded_parameterized_conditional_refusal", 1),
    9211: ("quotient_guarded_wrong_guard_constant_refusal", 1),
    9212: ("quotient_negative_scaling_factor_refusal", 1),
    9213: ("quotient_guarded_reversed_equality", 0),
    9214: ("quotient_guarded_reversed_wrong_divisor_refusal", 1),
    9215: ("quotient_expanded_native_zero_and_sign_guards", 0),
    9216: ("quotient_expanded_compound_factor", 0),
    9217: ("quotient_expanded_forward_zero_guard", 0),
    9218: ("quotient_expanded_right_factor", 0),
    9219: ("quotient_expanded_literal_negative_branch", 0),
    9220: ("quotient_expanded_changed_inner_guard_refusal", 1),
    9221: ("quotient_expanded_wrong_positive_divisor_refusal", 1),
    9222: ("quotient_expanded_wrong_negative_divisor_refusal", 1),
    9223: ("quotient_expanded_wrong_negative_numerator_refusal", 1),
    9224: ("quotient_expanded_changed_zero_numerator_refusal", 1),
    9225: ("quotient_expanded_invented_zero_value_refusal", 1),
    9226: ("quotient_expanded_parameterized_inner_choice_refusal", 1),
    9240: ("modulo_range_positive_divisor", 0),
    9241: ("modulo_range_negative_divisor", 0),
    9242: ("modulo_range_wider_bound", 0),
    9243: ("modulo_range_nested_numerator", 0),
    9244: ("modulo_range_zero_divisor_refusal", 1),
    9245: ("modulo_range_too_small_bound_refusal", 1),
    9246: ("modulo_range_negative_bound_refusal", 1),
    9247: ("modulo_range_untagged_operator_refusal", 1),
    9248: ("modulo_range_parameterized_operator_refusal", 1),
    9249: ("modulo_range_remainder_alias_refusal", 1),
    9250: ("modulo_range_false_target_refusal", 1),
    9251: ("modulo_range_untagged_comparison_refusal", 1),
    9260: ("signed_remainder_positive_numerals", 0),
    9261: ("signed_remainder_negative_numerator", 0),
    9262: ("signed_remainder_negative_divisor", 0),
    9263: ("signed_remainder_both_negative", 0),
    9264: ("signed_remainder_unit_divisor", 0),
    9265: ("signed_remainder_negative_unit_divisor", 0),
    9266: ("signed_remainder_positive_lowering", 0),
    9267: ("signed_remainder_negative_lowering", 0),
    9268: ("signed_remainder_compound_numerator", 0),
    9269: ("signed_remainder_untagged_operator_refusal", 1),
    9270: ("signed_remainder_parameterized_operator_refusal", 1),
    9271: ("signed_remainder_modulo_tag_refusal", 1),
    9272: ("signed_remainder_modulo_name_refusal", 1),
    9273: ("signed_remainder_wrong_numeral_sign_refusal", 1),
    9274: ("signed_remainder_missing_negation_refusal", 1),
    9275: ("signed_remainder_extra_negation_refusal", 1),
    9276: ("signed_remainder_zero_value_refusal", 1),
    9277: ("signed_remainder_zero_modulo_alias", 0),
    9278: ("signed_remainder_untagged_modulo_refusal", 1),
    9279: ("signed_remainder_parameterized_modulo_refusal", 1),
    9280: ("signed_remainder_changed_divisor_refusal", 1),
    9281: ("signed_remainder_changed_numerator_refusal", 1),
    9300: ("signed_remainder_native_unary_minus", 0),
    9301: ("signed_remainder_symbolic_unary_lowering", 0),
    9302: ("signed_remainder_symbolic_product_lowering", 0),
    9303: ("signed_remainder_zero_sign_lowering", 0),
    9304: ("signed_remainder_negative_sign_lowering", 0),
    9305: ("signed_remainder_changed_sign_operand_refusal", 1),
    9306: ("signed_remainder_swapped_branches_refusal", 1),
    9307: ("signed_remainder_nonzero_sign_bound_refusal", 1),
    9308: ("signed_remainder_changed_negative_operand_refusal", 1),
    9309: ("signed_remainder_untagged_unary_minus_refusal", 1),
    9310: ("signed_remainder_parameterized_unary_minus_refusal", 1),
    9311: ("signed_remainder_wrong_choice_tag_refusal", 1),
    9312: ("signed_remainder_wrong_comparison_tag_refusal", 1),
    9313: ("signed_remainder_untagged_positive_modulo_refusal", 1),
    9314: ("signed_remainder_invented_zero_value_refusal", 1),
    9315: ("signed_remainder_changed_zero_numerator_refusal", 1),
    9316: ("signed_remainder_unguarded_symbolic_modulo_refusal", 1),
    9317: ("signed_remainder_wrong_negative_coefficient_refusal", 1),
    9320: ("indexed_divisibility_lowering", 0),
    9321: ("indexed_divisibility_unit_index", 0),
    9322: ("indexed_divisibility_unsigned_index", 0),
    9323: ("indexed_divisibility_compound_operand", 0),
    9324: ("indexed_divisibility_negative_operand", 0),
    9325: ("indexed_divisibility_zero_index_refusal", 1),
    9326: ("indexed_divisibility_negative_index_refusal", 1),
    9327: ("indexed_divisibility_missing_index_refusal", 1),
    9328: ("indexed_divisibility_extra_index_refusal", 1),
    9329: ("indexed_divisibility_untagged_refusal", 1),
    9330: ("indexed_divisibility_wrong_tag_refusal", 1),
    9331: ("indexed_divisibility_wrong_name_refusal", 1),
    9332: ("indexed_divisibility_real_operand_refusal", 1),
    9333: ("indexed_divisibility_sort_lookalike_refusal", 1),
    9334: ("indexed_divisibility_changed_divisor_refusal", 1),
    9335: ("indexed_divisibility_changed_operand_refusal", 1),
    9336: ("indexed_divisibility_nonzero_remainder_refusal", 1),
    9337: ("indexed_divisibility_untagged_modulo_refusal", 1),
    9338: ("indexed_divisibility_parameterized_modulo_refusal", 1),
    9339: ("indexed_divisibility_untagged_equality_refusal", 1),
    9340: ("indexed_divisibility_parameterized_equality_refusal", 1),
    9341: ("indexed_divisibility_wrong_modulo_tag_refusal", 1),
    9342: ("indexed_divisibility_negative_divisor_refusal", 1),
    9343: ("indexed_divisibility_out_of_range_index_refusal", 1),
    9360: ("native_unary_integer_division", 0),
    9361: ("native_unary_real_division", 0),
    9362: ("native_same_sort_to_real", 0),
    9363: ("native_same_sort_to_int", 0),
    9364: ("native_unary_integer_division_reverse", 0),
    9365: ("native_unary_real_division_reverse", 0),
    9366: ("native_same_sort_to_real_reverse", 0),
    9367: ("native_same_sort_to_int_reverse", 0),
    9368: ("native_unary_integer_division_context", 0),
    9369: ("native_unary_real_division_context", 0),
    9370: ("native_same_sort_to_real_context", 0),
    9371: ("native_same_sort_to_int_context", 0),
    9372: ("native_unary_integer_division_untagged_refusal", 1),
    9373: ("native_unary_real_division_untagged_refusal", 1),
    9374: ("native_same_sort_to_real_untagged_refusal", 1),
    9375: ("native_same_sort_to_int_untagged_refusal", 1),
    9376: ("native_unary_integer_division_parameter_refusal", 1),
    9377: ("native_unary_real_division_parameter_refusal", 1),
    9378: ("native_same_sort_to_real_parameter_refusal", 1),
    9379: ("native_same_sort_to_int_parameter_refusal", 1),
    9380: ("native_unary_integer_division_wrong_tag_refusal", 1),
    9381: ("native_unary_real_division_wrong_tag_refusal", 1),
    9382: ("native_same_sort_to_real_wrong_tag_refusal", 1),
    9383: ("native_same_sort_to_int_wrong_tag_refusal", 1),
    9384: ("native_unary_integer_division_wrong_name_refusal", 1),
    9385: ("native_unary_real_division_wrong_name_refusal", 1),
    9386: ("native_same_sort_to_real_wrong_name_refusal", 1),
    9387: ("native_same_sort_to_int_wrong_name_refusal", 1),
    9388: ("native_unary_integer_division_changed_operand_refusal", 1),
    9389: ("native_unary_real_division_changed_operand_refusal", 1),
    9390: ("native_same_sort_to_real_changed_operand_refusal", 1),
    9391: ("native_same_sort_to_int_changed_operand_refusal", 1),
    9392: ("native_unary_integer_division_nullary_refusal", 1),
    9393: ("native_unary_real_division_nullary_refusal", 1),
    9394: ("native_same_sort_to_real_nullary_refusal", 1),
    9395: ("native_same_sort_to_int_nullary_refusal", 1),
    9396: ("native_unary_integer_division_binary_refusal", 1),
    9397: ("native_unary_real_division_binary_refusal", 1),
    9398: ("native_same_sort_to_real_binary_refusal", 1),
    9399: ("native_same_sort_to_int_binary_refusal", 1),
    17000: ("length_string_negative_upper_bound", 0),
    17001: ("length_reverse_rewrite", 0),
    17002: ("length_strict_zero_upper_bound", 0),
    17003: ("length_reversed_strict_zero_bound", 0),
    17004: ("length_nonnegative_lower_bound", 0),
    17005: ("length_reversed_nonnegative_bound", 0),
    17006: ("length_strict_negative_lower_bound", 0),
    17007: ("length_reversed_negative_lower_bound", 0),
    17008: ("length_integer_sequence", 0),
    17009: ("length_array_element_sequence", 0),
    17010: ("length_boolean_sequence", 0),
    17011: ("length_large_negative_bound", 0),
    17012: ("length_zero_upper_bound_refusal", 1),
    17013: ("length_positive_lower_bound_refusal", 1),
    17014: ("length_strict_positive_claim_refusal", 1),
    17015: ("length_positive_upper_bound_refusal", 1),
    17016: ("length_wrong_boolean_result_refusal", 1),
    17017: ("length_untagged_refusal", 1),
    17018: ("length_wrong_tag_refusal", 1),
    17019: ("length_wrong_name_refusal", 1),
    17020: ("length_parameter_refusal", 1),
    17021: ("length_integer_operand_refusal", 1),
    17022: ("length_real_result_refusal", 1),
    17023: ("length_opaque_result_sort_refusal", 1),
    17024: ("length_nullary_refusal", 1),
    17025: ("length_string_name_refusal", 1),
    17026: ("length_sequence_name_refusal", 1),
    17027: ("length_comparison_parameter_refusal", 1),
    17028: ("length_untagged_comparison_refusal", 1),
    17029: ("length_fractional_integer_refusal", 1),
    17030: ("length_comparison_tag_refusal", 1),
    17031: ("length_endpoint_budget_refusal", 1),
    9440: ("modular_inverse_positive", 0),
    9441: ("modular_inverse_negative_modulus", 0),
    9442: ("modular_inverse_negative_multivariable", 0),
    9443: ("modular_inverse_reverse", 0),
    9444: ("modular_inverse_polynomial_multiple", 0),
    9445: ("modular_inverse_negative_multiplier", 0),
    9446: ("modular_inverse_other_prime", 0),
    9447: ("modular_inverse_modulus_one", 0),
    9448: ("modular_inverse_composite_unit", 0),
    9449: ("modular_inverse_zero_residue", 0),
    9450: ("modular_inverse_translated_target", 0),
    9451: ("modular_inverse_multivariable_multiple", 0),
    9452: ("modular_inverse_nonunit_refusal", 1),
    9453: ("modular_inverse_wrong_residue_refusal", 1),
    9454: ("modular_inverse_wrong_operand_refusal", 1),
    9455: ("modular_inverse_wrong_coefficient_refusal", 1),
    9456: ("modular_inverse_changed_modulus_refusal", 1),
    9457: ("modular_inverse_zero_modulus_refusal", 1),
    9458: ("modular_inverse_source_range_refusal", 1),
    9459: ("modular_inverse_target_range_refusal", 1),
    9460: ("modular_inverse_negative_source_residue_refusal", 1),
    9461: ("modular_inverse_negative_target_residue_refusal", 1),
    9462: ("modular_inverse_untagged_modulus_refusal", 1),
    9463: ("modular_inverse_parameterized_modulus_refusal", 1),
    9464: ("modular_inverse_modulus_name_refusal", 1),
    9465: ("modular_inverse_untagged_equality_refusal", 1),
    9466: ("modular_inverse_parameterized_equality_refusal", 1),
    9467: ("modular_inverse_equality_name_refusal", 1),
    9468: ("modular_inverse_real_operand_refusal", 1),
    9469: ("modular_inverse_modulus_arity_refusal", 1),
    9470: ("modular_inverse_equality_arity_refusal", 1),
    9471: ("modular_inverse_nonmultiple_refusal", 1),
    9400: ("absolute_symbolic", 0),
    9401: ("absolute_symbolic_reverse", 0),
    9402: ("absolute_product_negation", 0),
    9403: ("absolute_positive_numeral", 0),
    9404: ("absolute_negative_numeral", 0),
    9405: ("absolute_zero_numeral", 0),
    9406: ("absolute_negated_negative_numeral", 0),
    9407: ("absolute_constant_polynomial", 0),
    9408: ("absolute_congruence", 0),
    9409: ("absolute_unary_negative_numeral", 0),
    9410: ("absolute_compound_operand", 0),
    9411: ("absolute_numeral_reverse", 0),
    9412: ("absolute_untagged_refusal", 1),
    9413: ("absolute_parameter_refusal", 1),
    9414: ("absolute_wrong_tag_refusal", 1),
    9415: ("absolute_wrong_name_refusal", 1),
    9416: ("absolute_real_operand_refusal", 1),
    9417: ("absolute_opaque_sort_refusal", 1),
    9418: ("absolute_wrong_range_refusal", 1),
    9419: ("absolute_nullary_refusal", 1),
    9420: ("absolute_binary_refusal", 1),
    9421: ("absolute_changed_positive_branch_refusal", 1),
    9422: ("absolute_changed_negative_branch_refusal", 1),
    9423: ("absolute_changed_guard_operand_refusal", 1),
    9424: ("absolute_noncanonical_guard_bound_refusal", 1),
    9425: ("absolute_wrong_guard_relation_refusal", 1),
    9426: ("absolute_untagged_guard_refusal", 1),
    9427: ("absolute_wrong_ite_tag_refusal", 1),
    9428: ("absolute_untagged_negation_refusal", 1),
    9429: ("absolute_wrong_numeral_refusal", 1),
    9430: ("absolute_negative_result_refusal", 1),
    9431: ("absolute_changed_source_operand_refusal", 1),
    9500: ("field_negation_coefficient", 0),
    9501: ("field_negated_coefficient", 0),
    9502: ("field_double_negation", 0),
    9503: ("field_negated_literal", 0),
    9504: ("field_unchanged_negation_refusal", 1),
    9505: ("field_wrong_coefficient_refusal", 1),
    9506: ("field_wrong_atom_refusal", 1),
    9507: ("field_wrong_modulus_refusal", 1),
    9508: ("field_untagged_negation_refusal", 1),
    9509: ("field_parameterized_negation_refusal", 1),
    9510: ("field_noncanonical_numeral_refusal", 1),
    9511: ("field_open_term_refusal", 1),
})
add_controls({6000 + i: (f"regex_closure_accept_{i}", 0) for i in range(32)})
add_controls({6100 + i: (f"regex_closure_reject_{i}", 1) for i in range(8)})
add_controls({6200 + i: (f"regex_boolean_accept_{i}", 0) for i in range(50)})
add_controls({6300 + i: (f"regex_boolean_reject_{i}", 1) for i in range(8)})
add_controls({9600 + i: (f"sequence_window_accept_{i}", 0) for i in range(32)})
add_controls({9632 + i: (f"sequence_window_reject_{i}", 1) for i in range(24)})
add_controls({9700 + i: (f"sequence_ground_accept_{i}", 0) for i in range(26)})
add_controls({9726 + i: (f"sequence_ground_reject_{i}", 1) for i in range(24)})
add_controls({9800 + i: (f"sequence_search_accept_{i}", 0) for i in range(24)})
add_controls({9824 + i: (f"sequence_search_reject_{i}", 1) for i in range(25)})
add_controls({9900 + i: (f"sequence_ground_predicate_accept_{i}", 0) for i in range(24)})
add_controls({9924 + i: (f"sequence_ground_predicate_reject_{i}", 1) for i in range(24)})
add_controls({10000 + i: (f"sequence_element_accept_{i}", 0) for i in range(26)})
add_controls({10026 + i: (f"sequence_element_reject_{i}", 1) for i in range(34)})
add_controls({10100 + i: (f"sequence_character_accept_{i}", 0) for i in range(30)})
add_controls({10130 + i: (f"sequence_character_reject_{i}", 1) for i in range(35)})
add_controls({10200 + i: (f"sequence_boundary_accept_{i}", 0) for i in range(28)})
add_controls({10228 + i: (f"sequence_boundary_reject_{i}", 1) for i in range(12)})
add_controls({10300 + i: (f"sequence_higher_order_accept_{i}", 0) for i in range(16)})
add_controls({10316 + i: (f"sequence_higher_order_reject_{i}", 1) for i in range(16)})
add_controls({10332 + i: (f"sequence_indexed_extract_accept_{i}", 0) for i in range(2)})
add_controls({10334 + i: (f"sequence_indexed_extract_refuse_{i}", 1) for i in range(3)})
add_controls({10400 + i: (f"regex_reverse_accept_{i}", 0) for i in range(20)})
add_controls({10420 + i: (f"regex_reverse_reject_{i}", 1) for i in range(20)})
add_controls({10500 + i: (f"regex_loop_accept_{i}", 0) for i in range(16)})
add_controls({10516 + i: (f"regex_loop_reject_{i}", 1) for i in range(16)})
add_controls({10600 + i: (f"regex_closure_accept_{i}", 0) for i in range(20)})
add_controls({32000 + i: (f"regex_membership_accept_{i}", 0) for i in range(20)})
add_controls({32020 + i: (f"regex_membership_refuse_{i}", 1) for i in range(20)})
add_controls({34000 + i: (f"regex_structural_membership_accept_{i}", 0) for i in range(20)})
add_controls({34020 + i: (f"regex_structural_membership_refuse_{i}", 1) for i in range(20)})
add_controls({35000 + i: (f"regex_range_emptiness_accept_{i}", 0) for i in range(20)})
add_controls({35020 + i: (f"regex_range_emptiness_refuse_{i}", 1) for i in range(20)})
add_controls({36000 + i: (f"regex_repetition_accept_{i}", 0) for i in range(20)})
add_controls({37000 + i: (f"regex_singleton_class_accept_{i}", 0) for i in range(20)})
add_controls({37020 + i: (f"regex_singleton_class_refuse_{i}", 1) for i in range(20)})
add_controls({38000 + i: (f"sequence_word_accept_{i}", 0) for i in range(20)})
add_controls({38020 + i: (f"sequence_word_refuse_{i}", 1) for i in range(20)})
add_controls({39000 + i: (f"sequence_replacement_accept_{i}", 0) for i in range(20)})
add_controls({39020 + i: (f"sequence_replacement_refuse_{i}", 1) for i in range(20)})
add_controls({46000 + i: (f"sequence_decimal_accept_{i}", 0) for i in range(20)})
add_controls({46020 + i: (f"sequence_decimal_refuse_{i}", 1) for i in range(22)})
add_controls({60000 + i: (f"sequence_decimal_accept_{i}", 0) for i in range(20)})
add_controls({60020 + i: (f"sequence_decimal_refuse_{i}", 1) for i in range(22)})
add_controls({36020 + i: (f"regex_repetition_refuse_{i}", 1) for i in range(20)})
add_controls({10620 + i: (f"regex_closure_reject_{i}", 1) for i in range(20)})
FINITE_SET_CONTROLS = {
    7000: ("finite_set_idempotence", 0),
    7001: ("finite_set_wrong_union", 1),
    7002: ("finite_set_wrong_empty_identity", 1),
    7003: ("finite_set_wrong_singleton_equality", 1),
    7004: ("finite_set_wrong_membership_connector", 1),
    7005: ("finite_set_wrong_advertised_root", 4294967295),
    7006: ("finite_set_disconnected_transitivity", 4294967295),
    7007: ("finite_set_shared_pending_occurrences", 2),
    7008: ("finite_set_range_cardinality", 0),
    7009: ("finite_set_map_singleton", 0),
    7010: ("finite_set_filter_singleton", 0),
    7011: ("finite_set_wrong_cardinality", 1),
    7012: ("finite_set_map_intersection_refusal", 1),
    7013: ("finite_set_filter_without_guard_refusal", 1),
    7014: ("finite_set_opaque_range_refusal", 1),
    7015: ("finite_set_parameterized_range_refusal", 1),
    7016: ("finite_set_wrong_predicate_signature", 1),
    7017: ("finite_set_extended_wrong_root", 4294967295),
    7018: ("finite_set_extended_disconnected_transitivity", 4294967295),
    7019: ("finite_set_extended_shared_pending_occurrences", 2),
    7020: ("finite_set_empty_singleton_inequality", 0),
    7021: ("finite_set_ground_union_equality", 0),
    7022: ("finite_set_ground_intersection_equality", 0),
    7023: ("finite_set_lambda_filter_empty", 0),
    7024: ("finite_set_constant_filter_equality", 0),
    7025: ("finite_set_point_filter_equality", 0),
    7026: ("finite_set_boxed_point_filter_equality", 0),
    7027: ("finite_set_finite_maximum_filter", 0),
    7028: ("finite_set_implication_filter_equality", 0),
    7029: ("finite_set_disjunction_filter_equality", 0),
    7030: ("finite_set_ground_wrong_answer", 1),
    7031: ("finite_set_point_wrong_member", 1),
    7032: ("finite_set_point_different_bounds", 1),
    7033: ("finite_set_parameterized_lambda_filter", 1),
    7034: ("finite_set_opaque_projection", 1),
    7035: ("finite_set_multifield_projection", 1),
    7036: ("finite_set_datatype_tag_collision", 1),
    7037: ("finite_set_maximum_wrong_indices", 1),
    7038: ("finite_set_maximum_different_domain", 1),
    7039: ("finite_set_maximum_wrong_answer", 1),
    7040: ("finite_set_equality_wrong_root", 4294967295),
    7041: ("finite_set_equality_disconnected_transitivity", 4294967295),
    7042: ("finite_set_equality_shared_pending_occurrences", 2),
    7043: ("finite_set_point_open_body", 1),
    7044: ("finite_set_opaque_constructor", 1),
    7045: ("finite_set_multiconstructor_projection", 1),
    7046: ("finite_set_equality_congruence", 0),
    7047: ("finite_set_opaque_ground_empty", 1),
    7048: ("finite_set_legacy_constructor_tag", 1),
    7049: ("finite_set_legacy_accessor_tag", 1),
    7050: ("finite_set_scoped_guard_normalization", 0),
    7051: ("finite_set_scoped_guard_zero_threshold", 1),
    7052: ("finite_set_scoped_guard_two_threshold", 1),
    7053: ("finite_set_scoped_guard_wrong_coefficient", 1),
    7054: ("finite_set_scoped_guard_wrong_operand", 1),
    7055: ("finite_set_scoped_guard_symmetric_normalization", 0),
}
FINITE_FIELD_CONTROLS = {
    7100: ("finite_field_distribution", 0),
    7101: ("finite_field_wrong_distribution", 1),
    7102: ("finite_field_wrong_residue", 1),
    7103: ("finite_field_spoofed_operator", 1),
    7104: ("finite_field_parameterized_operator", 1),
    7105: ("finite_field_mismatched_carrier", 1),
    7106: ("finite_field_composite_modulus", 1),
    7107: ("finite_field_unsupported_prime", 1),
    7108: ("finite_field_fourth_atom", 1),
    7109: ("finite_field_wrong_advertised_root", 4294967295),
    7110: ("finite_field_disconnected_transitivity", 4294967295),
    7111: ("finite_field_shared_pending_occurrences", 2),
    7112: ("finite_field_bitsum_weights", 0),
    7113: ("finite_field_wrong_bitsum_weights", 1),
    7114: ("finite_field_wrong_equality_rhs", 1),
    7115: ("finite_field_noncanonical_literal", 1),
    7116: ("finite_field_prime_two", 0),
    7117: ("finite_field_prime_three", 0),
    7118: ("finite_field_prime_five", 0),
    7119: ("finite_field_canonical_transport", 0),
    7120: ("finite_field_canonical_wrong_modulus", 1),
    7121: ("finite_field_canonical_missing_modulus", 1),
    7122: ("finite_field_canonical_wrong_literal_sort", 1),
    7123: ("finite_field_canonical_noncanonical_literal", 1),
    7124: ("finite_field_canonical_bitsum_weights", 0),
}
ARRAY_CONTROLS = {
    7200: ("array_read_same", 0),
    7201: ("array_wrong_read", 1),
    7202: ("array_unknown_indices_not_distinct", 1),
    7203: ("array_spoofed_read", 1),
    7204: ("array_parameterized_read", 1),
    7205: ("array_unsupported_carrier", 1),
    7206: ("array_wrong_advertised_root", 4294967295),
    7207: ("array_disconnected_transitivity", 4294967295),
    7208: ("array_shared_pending_occurrences", 2),
    7209: ("array_wrong_reordered_values", 1),
    7210: ("array_unknown_reorder_indices", 1),
    7211: ("array_shadowed_store", 0),
    7212: ("array_wrong_shadow_index", 1),
    7213: ("array_wrong_constant_equality", 1),
    7214: ("array_wrong_store_equality", 1),
    7215: ("array_wrong_ite_condition", 1),
}
PSEUDO_BOOLEAN_CONTROLS = {
    7900: ("pb_true_argument", 0),
    7901: ("pb_wrong_literal", 1),
    7902: ("pb_signed_coefficients", 0),
    7903: ("pb_cardinality_direction", 0),
    7904: ("pb_zero_equality", 0),
    7905: ("pb_duplicate_atom", 0),
    7906: ("pb_complementary_literal", 0),
    7907: ("pb_missing_coefficient", 1),
    7908: ("pb_wrong_advertised_root", 4294967295),
    7909: ("pb_disconnected_transitivity", 4294967295),
    7910: ("pb_shared_pending_occurrences", 2),
    7911: ("pb_fourth_atom", 1),
    7912: ("pb_coefficient_bound", 1),
    7913: ("pb_threshold_bound", 1),
    7914: ("pb_negative_coefficient_bound", 1),
    7915: ("pb_excess_coefficient", 1),
    7916: ("pb_missing_parameters", 1),
    7917: ("pb_unknown_tag", 1),
    7918: ("pb_spoofed_operator", 1),
    7919: ("pb_wrong_domain", 1),
    7920: ("pb_wrong_range", 1),
    7921: ("pb_unbound_variable", 1),
    7922: ("pb_term_bound", 1),
    7923: ("pb_expression_budget", 1),
    7924: ("pb_three_atom_equivalence", 0),
    7925: ("pb_three_atom_counterexample", 1),
    7926: ("pb_zero_false_arguments", 0),
    7927: ("pb_coefficient_capping", 0),
    7928: ("pb_wrong_threshold_reduction", 1),
    7929: ("pb_native_weighted_transport", 0),
    7930: ("pb_native_cardinality_unit_coefficients", 0),
    7931: ("pb_native_malformed_cardinality", 1),
    7932: ("pb_native_wrong_literal", 1),
    7933: ("pb_exhaustive_deep_boolean_equivalence", 0),
}
ARRAY_PRIMITIVE_CONTROLS = {
    **{13000 + i: (f"array_primitive_accept_{i}", 0) for i in range(36)},
    **{13100 + i: (f"array_primitive_reject_{i}", 1) for i in range(34)},
    13200: ("array_wrong_advertised_root", 4294967295),
    13201: ("array_disconnected_transitivity", 4294967295),
    13202: ("array_shared_pending_occurrences", 2),
    13300: ("array_integrated_read_same", 0),
    13301: ("array_integrated_wrong_read", 1),
    13302: ("array_integrated_unknown_indices_not_distinct", 1),
    13303: ("array_integrated_spoofed_read", 1),
    13304: ("array_integrated_parameterized_read", 1),
    13305: ("array_integrated_unsupported_carrier", 1),
    13306: ("array_integrated_wrong_advertised_root", 4294967295),
    13307: ("array_integrated_disconnected_transitivity", 4294967295),
    13308: ("array_integrated_shared_pending_occurrences", 2),
    13309: ("array_integrated_wrong_reordered_values", 1),
    13310: ("array_integrated_unknown_reorder_indices", 1),
    13311: ("array_integrated_shadowed_store", 0),
    13312: ("array_integrated_wrong_shadow_index", 1),
    13313: ("array_integrated_wrong_constant_equality", 1),
    13314: ("array_integrated_wrong_store_equality", 1),
    13315: ("array_integrated_wrong_ite_condition", 1),
}
ARRAY_CONTROLS.update(ARRAY_PRIMITIVE_CONTROLS)
add_controls(ARRAY_PRIMITIVE_CONTROLS)
BOOLEAN_ARRAY_CONTROLS = {
    **{16000 + i: (f"boolean_array_accept_{i}", 0) for i in range(18)},
    **{16100 + i: (f"boolean_array_reject_{i}", 1) for i in range(21)},
    16200: ("boolean_array_wrong_advertised_root", 4294967295),
    16201: ("boolean_array_disconnected_transitivity", 4294967295),
    16202: ("boolean_array_shared_pending_occurrences", 2),
}
ARRAY_CONTROLS.update(BOOLEAN_ARRAY_CONTROLS)
add_controls(BOOLEAN_ARRAY_CONTROLS)
PB_CONTROLS = {
    **{14000 + i: (f"pb_integer_accept_{i}", 0) for i in range(44)},
    **{14100 + i: (f"pb_integer_reject_{i}", 1) for i in range(22)},
    14200: ("pb_wrong_advertised_root", 4294967295),
    14201: ("pb_disconnected_transitivity", 4294967295),
    14202: ("pb_shared_pending_occurrences", 2),
}
add_controls(PB_CONTROLS)
DATATYPE_CONTROLS = {
    **{15000 + i: (f"datatype_accept_{i}", 0) for i in range(28)},
    **{15100 + i: (f"datatype_reject_{i}", 1) for i in range(24)},
    15200: ("datatype_wrong_advertised_root", 4294967295),
    15201: ("datatype_disconnected_transitivity", 4294967295),
    15202: ("datatype_shared_pending_occurrences", 2),
}
add_controls(DATATYPE_CONTROLS)
BOUNDED_BINDER_CONTROLS = {
    **{23000 + i: (f"binder_accept_{i}", 0) for i in range(7)},
    **{23007 + i: (f"binder_reject_{i}", 1) for i in range(8)},
    23015: ("binder_wrong_advertised_root", 4294967295),
    23016: ("binder_symmetric_distribution", 0),
    23017: ("binder_wrong_quantifier", 1),
    23018: ("binder_unsupported_lambda", 1),
}
NATIVE_BINDER_CONTROLS = {
    **{25000 + i: (f"native_binder_accept_{i}", 0) for i in range(7)},
    **{25007 + i: (f"native_binder_reject_{i}", 1) for i in range(8)},
    25015: ("native_binder_wrong_advertised_root", 4294967295),
    25016: ("native_binder_symmetric_distribution", 0),
    25017: ("native_binder_wrong_quantifier", 1),
    25018: ("native_binder_unsupported_lambda", 1),
}
ARRAY_FUNCTION_CONTROLS = {
    **{18000 + i: (f"array_function_accept_{i}", 0) for i in range(24)},
    **{18100 + i: (f"array_function_reject_{i}", 1) for i in range(25)},
    18200: ("array_function_wrong_advertised_root", 4294967295),
    18201: ("array_function_disconnected_transitivity", 4294967295),
    18202: ("array_function_shared_pending_occurrences", 2),
    18210: ("array_function_normal_output_within_budget", 0),
    18211: ("array_function_normal_output_over_budget", 1),
}
add_controls(ARRAY_FUNCTION_CONTROLS)
ARRAY_FUNCTION_CONTROLS = {
    **ARRAY_FUNCTION_CONTROLS,
    **{50500 + i: (f"array_carrier_accept_{i}", 0) for i in range(18)},
    **{50520 + i: (f"array_carrier_reject_{i}", 1) for i in range(24)},
    50550: ("array_carrier_wrong_advertised_root", 4294967295),
    50551: ("array_carrier_disconnected_transitivity", 4294967295),
    50552: ("array_carrier_shared_pending_occurrences", 2),
    50553: ("array_carrier_scoped_constant_read", 0),
    50554: ("array_carrier_unbound_constant_read", 1),
    50555: ("array_carrier_wrong_binder_scope", 1),
    50556: ("array_carrier_expression_budget", 1),
    **{50560 + i: (f"array_carrier_function_descriptor_refusal_{i}", 1) for i in range(4)},
}
BINDER_CONTROLS = {
    **BOUNDED_BINDER_CONTROLS,
    **{19000 + i: (f"binder_accept_{i}", 0) for i in range(32)},
    **{19100 + i: (f"binder_reject_{i}", 1) for i in range(21)},
    19200: ("binder_wrong_advertised_root", 4294967295),
    19201: ("binder_disconnected_transitivity", 4294967295),
    19202: ("binder_shared_pending_occurrences", 2),
    19210: ("binder_source_within_budget", 0),
    19211: ("binder_source_over_budget", 1),
}
BINDER_CONTROLS.update(NATIVE_BINDER_CONTROLS)
add_controls(BINDER_CONTROLS)
MODEL_VALUE_CONTROLS = {
    22000: ("model_value_equality", 0),
    22001: ("model_value_reverse_equality", 0),
    22002: ("model_value_distinctness", 0),
    22003: ("model_value_congruence", 0),
    22004: ("model_value_wrong_truth", 1),
    22005: ("model_value_identical_points", 1),
    22006: ("model_value_negative_ordinal", 4294967295),
    22007: ("model_value_uninterpreted_lookalike", 1),
    22008: ("model_value_shared_pending_occurrences", 2),
    22009: ("model_value_wrong_advertised_root", 4294967295),
    22010: ("model_value_missing_congruence", 4294967295),
    22011: ("model_value_nonnullary_application", 4294967295),
    22012: ("model_value_unsigned_ordinal_boundary", 0),
    22013: ("model_value_interpreted_sort", 4294967295),
    22014: ("model_value_context_free_preserved", 1),
    22015: ("model_value_context_over_budget", 4294967295),
    22016: ("model_value_context_within_budget", 0),
}
add_controls(MODEL_VALUE_CONTROLS)
add_controls({
    28000 + i: (f"distinct_rewrite_{i}", 0 if i in {0, 1, 3, 4, 6, 7, 12, 14, 16} else 1)
    for i in range(18)
})
add_controls({
    29000 + i: (f"value_ite_{i}", 0 if i in {0, 1, 2, 4, 5, 6, 7, 12, 14} else 1)
    for i in range(15)
})
add_controls({
    26000 + i: (f"finite_domain_{i}", 0 if i < 8 else 1)
    for i in range(16)
})
add_controls({
    27000 + i: (f"rational_pb_{i}", 0 if i < 6 or i >= 14 else 1)
    for i in range(16)
})
TYPED_VALUE_CONTROLS = {
    index: CONTROLS[index]
    for group in (range(22000, 22017), range(28000, 28018), range(29000, 29015),
                  range(26000, 26016), range(27000, 27016))
    for index in group
}
FLOATING_POINT_CONTROLS = {
    **{24000 + i: (f"floating_point_accept_{i}", 0) for i in range(44)},
    **{24100 + i: (f"floating_point_reject_{i}", 1) for i in range(16)},
    24200: ("floating_point_wrong_advertised_root", 4294967295),
    24201: ("floating_point_disconnected_transitivity", 4294967295),
    24202: ("floating_point_shared_pending_occurrences", 2),
    24210: ("floating_point_endpoint_within_budget", 0),
    24211: ("floating_point_endpoint_over_budget", 1),
    24212: ("floating_point_open_endpoint", 1),
    24203: ("floating_point_arithmetic_endpoint_within_budget", 0),
    24204: ("floating_point_arithmetic_endpoint_over_budget", 1),
    24205: ("floating_point_arithmetic_changed_rounding_mode", 1),
    **{24044 + i: (f"floating_point_arithmetic_accept_{i}", 0) for i in range(36)},
    **{24080 + i: (f"floating_point_arithmetic_reject_{i}", 1) for i in range(16)},
    24096: ("floating_point_arithmetic_wrong_advertised_root", 4294967295),
    24097: ("floating_point_arithmetic_disconnected_transitivity", 4294967295),
    24098: ("floating_point_arithmetic_shared_pending_occurrences", 2),
    **{24300 + i: (f"floating_point_conversion_accept_{i}", 0) for i in range(30)},
    **{24350 + i: (f"floating_point_conversion_reject_{i}", 1) for i in range(16)},
    24380: ("floating_point_conversion_wrong_advertised_root", 4294967295),
    24381: ("floating_point_conversion_disconnected_transitivity", 4294967295),
    24382: ("floating_point_conversion_shared_pending_occurrences", 2),
}
add_controls(FLOATING_POINT_CONTROLS)
CHARACTER_CONTROLS = {
    **{30000 + i: (f"character_accept_{i}", 0) for i in range(28)},
    **{30100 + i: (f"character_reject_{i}", 1) for i in range(18)},
    30200: ("character_wrong_advertised_root", 4294967295),
    30201: ("character_disconnected_transitivity", 4294967295),
    30202: ("character_shared_pending_occurrences", 2),
    30210: ("character_endpoint_within_budget", 0),
    30211: ("character_endpoint_over_budget", 1),
    30212: ("character_open_endpoint", 1),
}
add_controls(CHARACTER_CONTROLS)
REGEX_ALGEBRA_CONTROLS = {
    **{index: control for index, control in CONTROLS.items()
       if 6000 <= index < 6400 or 10400 <= index < 10532 or
          10600 <= index < 10640 or 32000 <= index < 32040},
    **{31000 + i: (f"regex_algebra_accept_{i}", 0) for i in range(20)},
    **{31100 + i: (f"regex_algebra_reject_{i}", 1) for i in range(16)},
    31200: ("regex_algebra_wrong_advertised_root", 4294967295),
    31201: ("regex_algebra_disconnected_transitivity", 4294967295),
    31202: ("regex_algebra_shared_pending_occurrences", 2),
    31210: ("regex_algebra_within_budget", 0),
    31211: ("regex_algebra_over_budget", 1),
    31212: ("regex_algebra_open_term", 1),
    **{31300 + i: (f"regex_normalization_boundary_accept_{i}", 0) for i in range(8)},
    **{31400 + i: (f"regex_normalization_boundary_refuse_{i}", 1) for i in range(12)},
    31500: ("regex_normalization_boundary_wrong_root", 4294967295),
    31501: ("regex_normalization_boundary_disconnected_transitivity", 4294967295),
    31502: ("regex_normalization_boundary_shared_pending_occurrences", 2),
}
add_controls({index: control for index, control in REGEX_ALGEBRA_CONTROLS.items()
              if 31000 <= index < 31300})
REGEX_STRUCTURAL_CONTROLS = {
    **REGEX_ALGEBRA_CONTROLS,
    **{33000 + i: (f"regex_structural_accept_{i}", 0) for i in range(20)},
    **{33020 + i: (f"regex_structural_refuse_{i}", 1) for i in range(20)},
}
add_controls({index: control for index, control in REGEX_STRUCTURAL_CONTROLS.items()
              if 33000 <= index < 33040})
REGEX_GROUND_CONTROLS = {
    **REGEX_STRUCTURAL_CONTROLS,
    **{34000 + i: (f"regex_ground_accept_{i}", 0) for i in range(20)},
    **{34020 + i: (f"regex_ground_refuse_{i}", 1) for i in range(28)},
}
REGEX_LANGUAGE_CONTROLS = {
    **REGEX_GROUND_CONTROLS,
    **{35000 + i: (f"regex_language_accept_{i}", 0) for i in range(20)},
    **{35020 + i: (f"regex_language_refuse_{i}", 1) for i in range(28)},
}
# These IDs overlap other families; execute them through their scoped libraries.
REGEX_INTERVAL_WORD_CONTROLS = {
    **REGEX_LANGUAGE_CONTROLS,
    **{36000 + i: (f"regex_interval_word_accept_{i}", 0) for i in range(20)},
    **{36020 + i: (f"regex_interval_word_refuse_{i}", 1) for i in range(28)},
}
REGEX_LOOP_ALGEBRA_CONTROLS = {
    **REGEX_INTERVAL_WORD_CONTROLS,
    **{40000 + i: (f"regex_loop_algebra_accept_{i}", 0) for i in range(20)},
    **{40020 + i: (f"regex_loop_algebra_refuse_{i}", 1) for i in range(28)},
    40050: ("regex_loop_algebra_wrong_advertised_root", 4294967295),
    40051: ("regex_loop_algebra_disconnected_transitivity", 4294967295),
    40052: ("regex_loop_algebra_shared_pending_occurrences", 2),
}
SEQUENCE_EQUALITY_CONTROLS = {
    **{6600 + i: (f"sequence_algebra_accept_{i}", 0) for i in range(28)},
    **{6700 + i: (f"sequence_algebra_reject_{i}", 1) for i in range(16)},
    **{37000 + i: (f"sequence_equality_accept_{i}", 0) for i in range(20)},
    **{37020 + i: (f"sequence_equality_refuse_{i}", 1) for i in range(28)},
    37048: ("sequence_equality_retained_reflexivity", 0),
    37049: ("sequence_equality_retained_unknown", 1),
    37050: ("sequence_equality_wrong_advertised_root", 4294967295),
    37051: ("sequence_equality_disconnected_transitivity", 4294967295),
    37052: ("sequence_equality_shared_pending_occurrences", 2),
    **{46000 + i: (f"sequence_contains_accept_{i}", 0) for i in range(8)},
    **{46000 + i: (f"sequence_contains_refuse_{i}", 1) for i in range(8, 24)},
    46024: ("sequence_contains_wrong_advertised_root", 4294967295),
    46025: ("sequence_contains_disconnected_transitivity", 4294967295),
    46026: ("sequence_contains_shared_pending_occurrences", 2),
    **{46027 + i: (f"sequence_boundary_contains_accept_{i}", 0) for i in range(8)},
    **{46027 + i: (f"sequence_boundary_contains_refuse_{i}", 1) for i in range(8, 24)},
    46051: ("sequence_boundary_contains_wrong_advertised_root", 4294967295),
    46052: ("sequence_boundary_contains_disconnected_transitivity", 4294967295),
    46053: ("sequence_boundary_contains_shared_pending_occurrences", 2),
}
SEQUENCE_REPLACEMENT_CONTROLS = {
    **SEQUENCE_EQUALITY_CONTROLS,
    **{38000 + i: (f"sequence_replacement_accept_{i}", 0) for i in range(20)},
    **{38020 + i: (f"sequence_replacement_refuse_{i}", 1) for i in range(28)},
    38050: ("sequence_replacement_wrong_advertised_root", 4294967295),
    38051: ("sequence_replacement_disconnected_transitivity", 4294967295),
    38052: ("sequence_replacement_shared_pending_occurrences", 2),
}
SEQUENCE_SEARCH_EXTENDED_CONTROLS = {
    **SEQUENCE_REPLACEMENT_CONTROLS,
    **{index: CONTROLS[index] for index in range(9800, 9849)},
    **{39000 + i: (f"sequence_search_extended_accept_{i}", 0) for i in range(20)},
    **{39020 + i: (f"sequence_search_extended_refuse_{i}", 1) for i in range(28)},
    39050: ("sequence_search_extended_wrong_advertised_root", 4294967295),
    39051: ("sequence_search_extended_disconnected_transitivity", 4294967295),
    39052: ("sequence_search_extended_shared_pending_occurrences", 2),
}
ARITHMETIC_POWER_CONTROLS = {
    **{40000 + i: (f"power_product_accept_{i}", 0) for i in range(12)},
    **{40100 + i: (f"power_product_classifier_reject_{i}", 0) for i in range(14)},
    40200: ("power_product_wrong_advertised_root", 4294967295),
    40201: ("power_product_disconnected_transitivity", 4294967295),
    40202: ("power_product_shared_pending_occurrences", 2),
    **{40300 + i: (f"power_product_zero_accept_{i}", 0) for i in range(8)},
    **{40400 + i: (f"power_product_zero_classifier_reject_{i}", 0) for i in range(8)},
    **{40500 + i: (f"power_odd_sign_accept_{i}", 0) for i in range(6)},
    **{40600 + i: (f"power_odd_sign_classifier_reject_{i}", 0) for i in range(8)},
    **{40700 + i: (f"power_odd_product_sign_accept_{i}", 0) for i in range(10)},
    **{40800 + i: (f"power_odd_product_sign_classifier_reject_{i}", 0) for i in range(12)},
    **{40900 + i: (f"product_nonnegative_accept_{i}", 0) for i in range(4)},
    **{41000 + i: (f"product_nonnegative_classifier_reject_{i}", 0) for i in range(6)},
    **{41100 + i: (f"power_common_exponent_accept_{i}", 0) for i in range(10)},
    **{41200 + i: (f"power_common_exponent_classifier_reject_{i}", 0) for i in range(12)},
    **{41300 + i: (f"power_common_base_accept_{i}", 0) for i in range(12)},
    **{41400 + i: (f"power_common_base_classifier_reject_{i}", 0) for i in range(12)},
}
ARITHMETIC_INDEXED_CONTROLS = {
    **{42000 + i: (f"indexed_integer_unsupported_or_false_{i}", 1) for i in range(14)},
    42014: ("indexed_integer_wrong_advertised_root", 4294967295),
    42015: ("indexed_integer_shared_pending_occurrences", 2),
    **{42100 + i: (f"indexed_integer_accept_{i}", 0) for i in range(30)},
    **{42200 + i: (f"indexed_integer_false_or_out_of_scope_{i}", 1) for i in range(12)},
}
ARITHMETIC_REAL_POWER_CONTROLS = {
    **{43000 + i: (f"real_power_accept_{i}", 0) for i in range(34)},
    **{43100 + i: (f"real_power_false_or_unsupported_{i}", 1) for i in range(29)},
    43200: ("real_power_wrong_advertised_root", 4294967295),
    43201: ("real_power_disconnected_transitivity", 4294967295),
    43202: ("real_power_shared_pending_occurrences", 2),
    **{43300 + i: (f"real_power_composition_accept_{i}", 0) for i in range(18)},
    **{43400 + i: (f"real_power_composition_false_or_unsupported_{i}", 1) for i in range(18)},
    **{43500 + i: (f"real_power_algebraic_accept_{i}", 0) for i in range(4)},
    **{43600 + i: (f"real_power_algebraic_false_or_unsupported_{i}", 1) for i in range(9)},
}
SEQUENCE_NUMERIC_CONTROLS = {
    **SEQUENCE_SEARCH_EXTENDED_CONTROLS,
    **{41000 + i: (f"sequence_numeric_accept_{i}", 0) for i in range(36)},
    **{41036 + i: (f"sequence_numeric_refuse_{i}", 1) for i in range(28)},
    # Keep the family refusal at41058 distinct from whole-checker acceptance41069.
    41064: ("sequence_numeric_long_zero_wrong_result", 1),
    41065: ("sequence_numeric_refuse_22", 1),
    41069: ("sequence_numeric_union_accepts_beyond_family_literal_bound", 0),
    41070: ("sequence_numeric_wrong_advertised_root", 4294967295),
    41071: ("sequence_numeric_disconnected_transitivity", 4294967295),
    41072: ("sequence_numeric_shared_pending_occurrences", 2),
}
INDEXED_LEGACY_CONTROLS = {
    **{40000 + i: (f"indexed_integer_{i}", 0 if i < 9 else 1) for i in range(14)},
    **{40100 + i: (f"legacy_bv_div0_{i}", 0 if i < 7 else 1) for i in range(16)},
    40116: ("legacy_wrong_advertised_root", 4294967295),
    40117: ("legacy_disconnected_transitivity", 4294967295),
    40118: ("legacy_shared_pending_occurrences", 2),
    40119: ("legacy_not_standard_semantics", 1),
    40120: ("legacy_reflexive_root", 0),
}
add_controls(INDEXED_LEGACY_CONTROLS)
BV_SUBTRACTION_CONTROLS = {
    **{40200 + i: (f"bv_subtraction_accept_{i}", 0) for i in range(8)},
    **{40200 + i: (f"bv_subtraction_refuse_{i}", 1) for i in range(8, 18)},
}
add_controls(BV_SUBTRACTION_CONTROLS)
LEGACY_SMOD_CONTROLS = {
    **{40300 + i: (f"legacy_smod_accept_{i}", 0) for i in range(8)},
    **{40300 + i: (f"legacy_smod_refuse_{i}", 1) for i in range(8, 20)},
}
add_controls(LEGACY_SMOD_CONTROLS)
SEQUENCE_REPLACE_ALL_CONTROLS = {
    **SEQUENCE_NUMERIC_CONTROLS,
    **{42000 + i: (f"sequence_replace_all_accept_{i}", 0) for i in range(40)},
    **{42040 + i: (f"sequence_replace_all_refuse_{i}", 1) for i in range(28)},
    42069: ("sequence_replace_all_union_accepts_beyond_family_literal_bound", 0),
    42070: ("sequence_replace_all_wrong_advertised_root", 4294967295),
    42071: ("sequence_replace_all_disconnected_transitivity", 4294967295),
    42072: ("sequence_replace_all_shared_pending_occurrences", 2),
}
SEQUENCE_FOLD_SUMMARY_CONTROLS = {
    **{47000 + i: (f"sequence_typed_fold_summary_accept_{i}", 0) for i in range(8)},
    **{47008 + i: (f"sequence_typed_fold_summary_refuse_{i}", 1) for i in range(12)},
    **{47020 + i: (f"sequence_self_replacement_boundary_accept_{i}", 0) for i in range(4)},
    **{47024 + i: (f"sequence_self_replacement_boundary_refuse_{i}", 1) for i in range(3)},
}
# These IDs overlap common suffix controls; retain fold summaries in their family.
SEQUENCE_HIGHER_ALGEBRA_CONTROLS = {
    **SEQUENCE_REPLACE_ALL_CONTROLS,
    **{43000 + i: (f"sequence_higher_algebra_accept_{i}", 0) for i in range(40)},
    **{43040 + i: (f"sequence_higher_algebra_refuse_{i}", 1) for i in range(32)},
    43080: ("sequence_higher_algebra_wrong_advertised_root", 4294967295),
    43081: ("sequence_higher_algebra_disconnected_transitivity", 4294967295),
    43082: ("sequence_higher_algebra_shared_pending_occurrences", 2),
    **{43100 + i: (f"sequence_mapi_extract_accept_{i}", 0) for i in range(12)},
    **{43100 + i: (f"sequence_mapi_extract_refuse_{i}", 1) for i in range(12, 27)},
    43130: ("sequence_mapi_extract_wrong_advertised_root", 4294967295),
    43131: ("sequence_mapi_extract_disconnected_transitivity", 4294967295),
    43132: ("sequence_mapi_extract_shared_pending_occurrences", 2),
    **{43200 + i: (f"sequence_fold_bridge_accept_{i}", 0) for i in range(32)},
    **{43200 + i: (f"sequence_fold_bridge_refuse_{i}", 1) for i in range(32, 61)},
    43280: ("sequence_fold_bridge_wrong_advertised_root", 4294967295),
    43281: ("sequence_fold_bridge_disconnected_transitivity", 4294967295),
    43282: ("sequence_fold_bridge_shared_pending_occurrences", 2),
    **{48400 + i: (f"sequence_boundary_accept_{i}", 0) for i in range(34)},
    **{48400 + i: (f"sequence_boundary_refuse_{i}", 1) for i in range(34, 89)},
    48490: ("sequence_boundary_wrong_advertised_root", 4294967295),
    48491: ("sequence_boundary_disconnected_transitivity", 4294967295),
    48492: ("sequence_boundary_shared_pending_occurrences", 2),
    **SEQUENCE_FOLD_SUMMARY_CONTROLS,
}
REGEX_REPLACE_PREIMAGE_CONTROLS = {
    **SEQUENCE_HIGHER_ALGEBRA_CONTROLS,
    **{44000 + i: (f"regex_replace_preimage_accept_{i}", 0) for i in range(36)},
    **{44036 + i: (f"regex_replace_preimage_refuse_{i}", 1) for i in range(20)},
    44060: ("regex_replace_preimage_wrong_advertised_root", 4294967295),
    44061: ("regex_replace_preimage_disconnected_transitivity", 4294967295),
    44062: ("regex_replace_preimage_shared_pending_occurrences", 2),
}
ARITHMETIC_COMPLEX_CONTROLS = {
    **{44000 + i: (f"complex_accept_{i}", 0) for i in range(14)},
    **{44100 + i: (f"complex_false_or_unsupported_{i}", 1) for i in range(20)},
    44200: ("complex_wrong_advertised_root", 4294967295),
    44201: ("complex_disconnected_transitivity", 4294967295),
    44202: ("complex_shared_pending_occurrences", 2),
}
ARITHMETIC_NARY_DIVISION_CONTROLS = {
    **{48000 + i: (f"nary_division_accept_{i}", 0) for i in range(10)},
    **{48100 + i: (f"nary_division_refuse_{i}", 1) for i in range(20)},
    48200: ("nary_division_wrong_advertised_root", 4294967295),
    48201: ("nary_division_disconnected_transitivity", 4294967295),
    48202: ("nary_division_shared_pending_occurrences", 2),
}
ARITHMETIC_TRANSCENDENTAL_CONTROLS = {
    **{45000 + i: (f"transcendental_accept_{i}", 0) for i in range(10)},
    **{45100 + i: (f"transcendental_false_or_unsupported_{i}", 1) for i in range(20)},
    45200: ("transcendental_wrong_advertised_root", 4294967295),
    45201: ("transcendental_disconnected_transitivity", 4294967295),
    45202: ("transcendental_shared_pending_occurrences", 2),
    **{45300 + i: (f"transcendental_pi_accept_{i}", 0) for i in range(14)},
    **{45400 + i: (f"transcendental_pi_false_or_unsupported_{i}", 1) for i in range(16)},
    **{45500 + i: (f"transcendental_inverse_accept_{i}", 0) for i in range(26)},
    **{45600 + i: (f"transcendental_inverse_false_or_unsupported_{i}", 1) for i in range(30)},
    45700: ("transcendental_inverse_wrong_advertised_root", 4294967295),
    45701: ("transcendental_inverse_disconnected_transitivity", 4294967295),
    45702: ("transcendental_inverse_shared_pending_occurrences", 2),
    **{45800 + i: (f"transcendental_special_parity_accept_{i}", 0) for i in range(28)},
    **{45900 + i: (f"transcendental_special_parity_refuse_{i}", 1) for i in range(20)},
    45920: ("transcendental_special_parity_wrong_root", 4294967295),
    45921: ("transcendental_special_parity_disconnected_transitivity", 4294967295),
    45922: ("transcendental_special_parity_shared_pending_occurrences", 2),
    **{47100 + i: (f"transcendental_extension_accept_{i}", 0) for i in range(26)},
    **{47200 + i: (f"transcendental_extension_false_or_unsupported_{i}", 1) for i in range(30)},
    47300: ("transcendental_extension_wrong_advertised_root", 4294967295),
    47301: ("transcendental_extension_disconnected_transitivity", 4294967295),
    47302: ("transcendental_extension_shared_pending_occurrences", 2),
    **{50700 + i: (f"tangent_guarded_period_accept_{i}", 0) for i in range(20)},
    **{50720 + i: (f"tangent_guarded_period_refuse_{i}", 1) for i in range(20)},
    50740: ("tangent_guarded_period_wrong_root", 4294967295),
    50741: ("tangent_guarded_period_disconnected_transitivity", 4294967295),
    50742: ("tangent_unguarded_shared_pending_occurrences", 2),
    50743: ("tangent_guarded_period_unbound_scope", 1),
    50744: ("tangent_guarded_period_budget_refusal", 1),
    **{51000 + i: (f"tangent_negative_guarded_accept_{i}", 0) for i in range(20)},
    **{51020 + i: (f"tangent_negative_guarded_refuse_{i}", 1) for i in range(20)},
    51040: ("tangent_negative_guarded_wrong_root", 4294967295),
    51041: ("tangent_negative_guarded_disconnected_transitivity", 4294967295),
    51042: ("tangent_negative_unguarded_shared_pending", 2),
    51043: ("tangent_negative_guarded_unbound_scope", 1),
    51044: ("tangent_negative_guarded_budget_refusal", 1),
    **{51300 + i: (f"tangent_half_guarded_accept_{i}", 0) for i in range(20)},
    **{51320 + i: (f"tangent_half_guarded_refuse_{i}", 1) for i in range(20)},
    51340: ("tangent_half_guarded_wrong_root", 4294967295),
    51341: ("tangent_half_guarded_disconnected_transitivity", 4294967295),
    51342: ("tangent_half_unguarded_shared_pending", 2),
    51343: ("tangent_half_guarded_unbound_scope", 1),
    51344: ("tangent_half_guarded_budget_refusal", 1),
    51345: ("tangent_half_guarded_swapped_add_accept", 0),
    51346: ("tangent_half_guarded_swapped_add_reverse_accept", 0),
    **{51600 + i: (f"tangent_quarter_guarded_accept_{i}", 0) for i in range(20)},
    **{51620 + i: (f"tangent_quarter_guarded_refuse_{i}", 1) for i in range(20)},
    51640: ("tangent_quarter_guarded_wrong_root", 4294967295),
    51641: ("tangent_quarter_guarded_disconnected_transitivity", 4294967295),
    51642: ("tangent_quarter_unguarded_shared_pending", 2),
    51643: ("tangent_quarter_guarded_unbound_scope", 1),
    51644: ("tangent_quarter_guarded_budget_refusal", 1),
    51645: ("tangent_quarter_guarded_swapped_add_accept", 0),
    51646: ("tangent_quarter_guarded_swapped_add_reverse_accept", 0),
    **{51900 + i: (f"tangent_eighth_guarded_accept_{i}", 0) for i in range(20)},
    **{51920 + i: (f"tangent_eighth_guarded_refuse_{i}", 1) for i in range(20)},
    51940: ("tangent_eighth_guarded_wrong_root", 4294967295),
    51941: ("tangent_eighth_guarded_disconnected_transitivity", 4294967295),
    51942: ("tangent_eighth_unguarded_shared_pending", 2),
    51943: ("tangent_eighth_guarded_unbound_scope", 1),
    51944: ("tangent_eighth_guarded_budget_refusal", 1),
    51945: ("tangent_eighth_guarded_swapped_add_accept", 0),
    51946: ("tangent_eighth_guarded_swapped_add_reverse_accept", 0),
    **{52200 + i: (f"tangent_sixteenth_guarded_accept_{i}", 0) for i in range(20)},
    **{52220 + i: (f"tangent_sixteenth_guarded_refuse_{i}", 1) for i in range(20)},
    52240: ("tangent_sixteenth_guarded_wrong_root", 4294967295),
    52241: ("tangent_sixteenth_guarded_disconnected_transitivity", 4294967295),
    52242: ("tangent_sixteenth_unguarded_shared_pending", 2),
    52243: ("tangent_sixteenth_guarded_unbound_scope", 1),
    52244: ("tangent_sixteenth_guarded_budget_refusal", 1),
    52245: ("tangent_sixteenth_guarded_swapped_add_accept", 0),
    52246: ("tangent_sixteenth_guarded_swapped_add_reverse_accept", 0),
    **{52500 + i: (f"tangent_thirtysecond_guarded_accept_{i}", 0) for i in range(20)},
    **{52520 + i: (f"tangent_thirtysecond_guarded_refuse_{i}", 1) for i in range(20)},
    52540: ("tangent_thirtysecond_guarded_wrong_root", 4294967295),
    52541: ("tangent_thirtysecond_guarded_disconnected_transitivity", 4294967295),
    52542: ("tangent_thirtysecond_unguarded_shared_pending", 2),
    52543: ("tangent_thirtysecond_guarded_unbound_scope", 1),
    52544: ("tangent_thirtysecond_guarded_budget_refusal", 1),
    52545: ("tangent_thirtysecond_guarded_swapped_add_accept", 0),
    52546: ("tangent_thirtysecond_guarded_swapped_add_reverse_accept", 0),
    **{52800 + i: (f"tangent_sixtyfourth_guarded_accept_{i}", 0) for i in range(20)},
    **{52820 + i: (f"tangent_sixtyfourth_guarded_refuse_{i}", 1) for i in range(20)},
    52840: ("tangent_sixtyfourth_guarded_wrong_root", 4294967295),
    52841: ("tangent_sixtyfourth_guarded_disconnected_transitivity", 4294967295),
    52842: ("tangent_sixtyfourth_unguarded_shared_pending", 2),
    52843: ("tangent_sixtyfourth_guarded_unbound_scope", 1),
    52844: ("tangent_sixtyfourth_guarded_budget_refusal", 1),
    52845: ("tangent_sixtyfourth_guarded_swapped_add_accept", 0),
    52846: ("tangent_sixtyfourth_guarded_swapped_add_reverse_accept", 0),
    **{53100 + i: (f"tangent_hundredtwentyeighth_guarded_accept_{i}", 0) for i in range(20)},
    **{53120 + i: (f"tangent_hundredtwentyeighth_guarded_refuse_{i}", 1) for i in range(20)},
    53140: ("tangent_hundredtwentyeighth_guarded_wrong_root", 4294967295),
    53141: ("tangent_hundredtwentyeighth_guarded_disconnected_transitivity", 4294967295),
    53142: ("tangent_hundredtwentyeighth_unguarded_shared_pending", 2),
    53143: ("tangent_hundredtwentyeighth_guarded_unbound_scope", 1),
    53144: ("tangent_hundredtwentyeighth_guarded_budget_refusal", 1),
    53145: ("tangent_hundredtwentyeighth_guarded_swapped_add_accept", 0),
    53146: ("tangent_hundredtwentyeighth_guarded_swapped_add_reverse_accept", 0),
    **{53400 + i: (f"tangent_twohundredfiftysixth_guarded_accept_{i}", 0) for i in range(20)},
    **{53420 + i: (f"tangent_twohundredfiftysixth_guarded_refuse_{i}", 1) for i in range(20)},
    53440: ("tangent_twohundredfiftysixth_guarded_wrong_root", 4294967295),
    53441: ("tangent_twohundredfiftysixth_guarded_disconnected_transitivity", 4294967295),
    53442: ("tangent_twohundredfiftysixth_unguarded_shared_pending", 2),
    53443: ("tangent_twohundredfiftysixth_guarded_unbound_scope", 1),
    53444: ("tangent_twohundredfiftysixth_guarded_budget_refusal", 1),
    53445: ("tangent_twohundredfiftysixth_guarded_swapped_add_accept", 0),
    53446: ("tangent_twohundredfiftysixth_guarded_swapped_add_reverse_accept", 0),
    **{53700 + i: (f"tangent_fivehundredtwelfth_guarded_accept_{i}", 0) for i in range(20)},
    **{53720 + i: (f"tangent_fivehundredtwelfth_guarded_refuse_{i}", 1) for i in range(20)},
    53740: ("tangent_fivehundredtwelfth_guarded_wrong_root", 4294967295),
    53741: ("tangent_fivehundredtwelfth_guarded_disconnected_transitivity", 4294967295),
    53742: ("tangent_fivehundredtwelfth_unguarded_shared_pending", 2),
    53743: ("tangent_fivehundredtwelfth_guarded_unbound_scope", 1),
    53744: ("tangent_fivehundredtwelfth_guarded_budget_refusal", 1),
    53745: ("tangent_fivehundredtwelfth_guarded_swapped_add_accept", 0),
    53746: ("tangent_fivehundredtwelfth_guarded_swapped_add_reverse_accept", 0),
    **{54000 + i: (f"tangent_thousandtwentyfourth_guarded_accept_{i}", 0) for i in range(20)},
    **{54020 + i: (f"tangent_thousandtwentyfourth_guarded_refuse_{i}", 1) for i in range(20)},
    54040: ("tangent_thousandtwentyfourth_guarded_wrong_root", 4294967295),
    54041: ("tangent_thousandtwentyfourth_guarded_disconnected_transitivity", 4294967295),
    54042: ("tangent_thousandtwentyfourth_unguarded_shared_pending", 2),
    54043: ("tangent_thousandtwentyfourth_guarded_unbound_scope", 1),
    54044: ("tangent_thousandtwentyfourth_guarded_budget_refusal", 1),
    54045: ("tangent_thousandtwentyfourth_guarded_swapped_add_accept", 0),
    54046: ("tangent_thousandtwentyfourth_guarded_swapped_add_reverse_accept", 0),
    **{54300 + i: (f"tangent_twothousandfortyeighth_guarded_accept_{i}", 0) for i in range(20)},
    **{54320 + i: (f"tangent_twothousandfortyeighth_guarded_refuse_{i}", 1) for i in range(20)},
    54340: ("tangent_twothousandfortyeighth_guarded_wrong_root", 4294967295),
    54341: ("tangent_twothousandfortyeighth_guarded_disconnected_transitivity", 4294967295),
    54342: ("tangent_twothousandfortyeighth_unguarded_shared_pending", 2),
    54343: ("tangent_twothousandfortyeighth_guarded_unbound_scope", 1),
    54344: ("tangent_twothousandfortyeighth_guarded_budget_refusal", 1),
    54345: ("tangent_twothousandfortyeighth_guarded_swapped_add_accept", 0),
    54346: ("tangent_twothousandfortyeighth_guarded_swapped_add_reverse_accept", 0),
    **{54600 + i: (f"tangent_fourthousandninetysixth_guarded_accept_{i}", 0) for i in range(20)},
    **{54620 + i: (f"tangent_fourthousandninetysixth_guarded_refuse_{i}", 1) for i in range(20)},
    54640: ("tangent_fourthousandninetysixth_guarded_wrong_root", 4294967295),
    54641: ("tangent_fourthousandninetysixth_guarded_disconnected_transitivity", 4294967295),
    54642: ("tangent_fourthousandninetysixth_unguarded_shared_pending", 2),
    54643: ("tangent_fourthousandninetysixth_guarded_unbound_scope", 1),
    54644: ("tangent_fourthousandninetysixth_guarded_budget_refusal", 1),
    54645: ("tangent_fourthousandninetysixth_guarded_swapped_add_accept", 0),
    54646: ("tangent_fourthousandninetysixth_guarded_swapped_add_reverse_accept", 0),
    **{54900 + i: (f"tangent_eightthousandonehundredninetysecond_guarded_accept_{i}", 0) for i in range(20)},
    **{54920 + i: (f"tangent_eightthousandonehundredninetysecond_guarded_refuse_{i}", 1) for i in range(20)},
    54940: ("tangent_eightthousandonehundredninetysecond_guarded_wrong_root", 4294967295),
    54941: ("tangent_eightthousandonehundredninetysecond_guarded_disconnected_transitivity", 4294967295),
    54942: ("tangent_eightthousandonehundredninetysecond_unguarded_shared_pending", 2),
    54943: ("tangent_eightthousandonehundredninetysecond_guarded_unbound_scope", 1),
    54944: ("tangent_eightthousandonehundredninetysecond_guarded_budget_refusal", 1),
    54945: ("tangent_eightthousandonehundredninetysecond_guarded_swapped_add_accept", 0),
    54946: ("tangent_eightthousandonehundredninetysecond_guarded_swapped_add_reverse_accept", 0),
    **{55200 + i: (f"tangent_sixteenthousandthreehundredeightyfourth_guarded_accept_{i}", 0) for i in range(20)},
    **{55220 + i: (f"tangent_sixteenthousandthreehundredeightyfourth_guarded_refuse_{i}", 1) for i in range(20)},
    55240: ("tangent_sixteenthousandthreehundredeightyfourth_guarded_wrong_root", 4294967295),
    55241: ("tangent_sixteenthousandthreehundredeightyfourth_guarded_disconnected_transitivity", 4294967295),
    55242: ("tangent_sixteenthousandthreehundredeightyfourth_unguarded_shared_pending", 2),
    55243: ("tangent_sixteenthousandthreehundredeightyfourth_guarded_unbound_scope", 1),
    55244: ("tangent_sixteenthousandthreehundredeightyfourth_guarded_budget_refusal", 1),
    55245: ("tangent_sixteenthousandthreehundredeightyfourth_guarded_swapped_add_accept", 0),
    55246: ("tangent_sixteenthousandthreehundredeightyfourth_guarded_swapped_add_reverse_accept", 0),
    **{55500 + i: (f"tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_accept_{i}", 0) for i in range(20)},
    **{55520 + i: (f"tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_refuse_{i}", 1) for i in range(20)},
    55540: ("tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_wrong_root", 4294967295),
    55541: ("tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_disconnected_transitivity", 4294967295),
    55542: ("tangent_thirtytwothousandsevenhundredsixtyeighth_unguarded_shared_pending", 2),
    55543: ("tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_unbound_scope", 1),
    55544: ("tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_budget_refusal", 1),
    55545: ("tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_swapped_add_accept", 0),
    55546: ("tangent_thirtytwothousandsevenhundredsixtyeighth_guarded_swapped_add_reverse_accept", 0),
    **{55800 + i: (f"tangent_sixtyfivethousandfivehundredthirtysixth_guarded_accept_{i}", 0) for i in range(20)},
    **{55820 + i: (f"tangent_sixtyfivethousandfivehundredthirtysixth_guarded_refuse_{i}", 1) for i in range(20)},
    55840: ("tangent_sixtyfivethousandfivehundredthirtysixth_guarded_wrong_root", 4294967295),
    55841: ("tangent_sixtyfivethousandfivehundredthirtysixth_guarded_disconnected_transitivity", 4294967295),
    55842: ("tangent_sixtyfivethousandfivehundredthirtysixth_unguarded_shared_pending", 2),
    55843: ("tangent_sixtyfivethousandfivehundredthirtysixth_guarded_unbound_scope", 1),
    55844: ("tangent_sixtyfivethousandfivehundredthirtysixth_guarded_budget_refusal", 1),
    55845: ("tangent_sixtyfivethousandfivehundredthirtysixth_guarded_swapped_add_accept", 0),
    55846: ("tangent_sixtyfivethousandfivehundredthirtysixth_guarded_swapped_add_reverse_accept", 0),
    **{56100 + i: (f"tangent_onehundredthirtyonethousandseventysecond_guarded_accept_{i}", 0) for i in range(20)},
    **{56120 + i: (f"tangent_onehundredthirtyonethousandseventysecond_guarded_refuse_{i}", 1) for i in range(20)},
    56140: ("tangent_onehundredthirtyonethousandseventysecond_guarded_wrong_root", 4294967295),
    56141: ("tangent_onehundredthirtyonethousandseventysecond_guarded_disconnected_transitivity", 4294967295),
    56142: ("tangent_onehundredthirtyonethousandseventysecond_unguarded_shared_pending", 2),
    56143: ("tangent_onehundredthirtyonethousandseventysecond_guarded_unbound_scope", 1),
    56144: ("tangent_onehundredthirtyonethousandseventysecond_guarded_budget_refusal", 1),
    56145: ("tangent_onehundredthirtyonethousandseventysecond_guarded_swapped_add_accept", 0),
    56146: ("tangent_onehundredthirtyonethousandseventysecond_guarded_swapped_add_reverse_accept", 0),
    **{56400 + i: (f"tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_accept_{i}", 0) for i in range(20)},
    **{56420 + i: (f"tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_refuse_{i}", 1) for i in range(20)},
    56440: ("tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_wrong_root", 4294967295),
    56441: ("tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_disconnected_transitivity", 4294967295),
    56442: ("tangent_twohundredsixtytwothousandonehundredfortyfourth_unguarded_shared_pending", 2),
    56443: ("tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_unbound_scope", 1),
    56444: ("tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_budget_refusal", 1),
    56445: ("tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_swapped_add_accept", 0),
    56446: ("tangent_twohundredsixtytwothousandonehundredfortyfourth_guarded_swapped_add_reverse_accept", 0),
    **{56700 + i: (f"tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_accept_{i}", 0) for i in range(20)},
    **{56720 + i: (f"tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_refuse_{i}", 1) for i in range(20)},
    56740: ("tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_wrong_root", 4294967295),
    56741: ("tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_disconnected_transitivity", 4294967295),
    56742: ("tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_unguarded_shared_pending", 2),
    56743: ("tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_unbound_scope", 1),
    56744: ("tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_budget_refusal", 1),
    56745: ("tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_swapped_add_accept", 0),
    56746: ("tangent_fivehundredtwentyfourthousandtwohundredeightyeighth_guarded_swapped_add_reverse_accept", 0),
    **{57000 + i: (f"tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_accept_{i}", 0) for i in range(20)},
    **{57020 + i: (f"tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_refuse_{i}", 1) for i in range(20)},
    57040: ("tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_wrong_root", 4294967295),
    57041: ("tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_disconnected_transitivity", 4294967295),
    57042: ("tangent_onemillionfortyeightthousandfivehundredseventysixth_unguarded_shared_pending", 2),
    57043: ("tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_unbound_scope", 1),
    57044: ("tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_budget_refusal", 1),
    57045: ("tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_swapped_add_accept", 0),
    57046: ("tangent_onemillionfortyeightthousandfivehundredseventysixth_guarded_swapped_add_reverse_accept", 0),
    **{57300 + i: (f"tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_accept_{i}", 0) for i in range(20)},
    **{57320 + i: (f"tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_refuse_{i}", 1) for i in range(20)},
    57340: ("tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_wrong_root", 4294967295),
    57341: ("tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_disconnected_transitivity", 4294967295),
    57342: ("tangent_twomillionninetyseventhousandonehundredfiftysecond_unguarded_shared_pending", 2),
    57343: ("tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_unbound_scope", 1),
    57344: ("tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_budget_refusal", 1),
    57345: ("tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_swapped_add_accept", 0),
    57346: ("tangent_twomillionninetyseventhousandonehundredfiftysecond_guarded_swapped_add_reverse_accept", 0),
    **{57600 + i: (f"tangent_fifth_guarded_accept_{i}", 0) for i in range(20)},
    **{57620 + i: (f"tangent_fifth_guarded_refuse_{i}", 1) for i in range(20)},
    57640: ("tangent_fifth_guarded_wrong_root", 4294967295),
    57641: ("tangent_fifth_guarded_disconnected_transitivity", 4294967295),
    57642: ("tangent_fifth_unguarded_shared_pending", 2),
    57643: ("tangent_fifth_guarded_unbound_scope", 1),
    57644: ("tangent_fifth_guarded_budget_refusal", 1),
    57645: ("tangent_fifth_guarded_swapped_add_accept", 0),
    57646: ("tangent_fifth_guarded_swapped_add_reverse_accept", 0),
    **{57900 + i: (f"tangent_twothirds_guarded_accept_{i}", 0) for i in range(20)},
    **{57920 + i: (f"tangent_twothirds_guarded_refuse_{i}", 1) for i in range(20)},
    57940: ("tangent_twothirds_guarded_wrong_root", 4294967295),
    57941: ("tangent_twothirds_guarded_disconnected_transitivity", 4294967295),
    57942: ("tangent_twothirds_unguarded_shared_pending", 2),
    57943: ("tangent_twothirds_guarded_unbound_scope", 1),
    57944: ("tangent_twothirds_guarded_budget_refusal", 1),
    57945: ("tangent_twothirds_guarded_swapped_add_accept", 0),
    57946: ("tangent_twothirds_guarded_swapped_add_reverse_accept", 0),
    **{58200 + i: (f"tangent_threequarters_guarded_accept_{i}", 0) for i in range(20)},
    **{58220 + i: (f"tangent_threequarters_guarded_refuse_{i}", 1) for i in range(20)},
    58240: ("tangent_threequarters_guarded_wrong_root", 4294967295),
    58241: ("tangent_threequarters_guarded_disconnected_transitivity", 4294967295),
    58242: ("tangent_threequarters_unguarded_shared_pending", 2),
    58243: ("tangent_threequarters_guarded_unbound_scope", 1),
    58244: ("tangent_threequarters_guarded_budget_refusal", 1),
    58245: ("tangent_threequarters_guarded_swapped_add_accept", 0),
    58246: ("tangent_threequarters_guarded_swapped_add_reverse_accept", 0),
    **{58500 + i: (f"tangent_fourfifths_guarded_accept_{i}", 0) for i in range(20)},
    **{58520 + i: (f"tangent_fourfifths_guarded_refuse_{i}", 1) for i in range(20)},
    58540: ("tangent_fourfifths_guarded_wrong_root", 4294967295),
    58541: ("tangent_fourfifths_guarded_disconnected_transitivity", 4294967295),
    58542: ("tangent_fourfifths_unguarded_shared_pending", 2),
    58543: ("tangent_fourfifths_guarded_unbound_scope", 1),
    58544: ("tangent_fourfifths_guarded_budget_refusal", 1),
    58545: ("tangent_fourfifths_guarded_swapped_add_accept", 0),
    58546: ("tangent_fourfifths_guarded_swapped_add_reverse_accept", 0),
    **{58800 + i: (f"tangent_fivesixths_guarded_accept_{i}", 0) for i in range(20)},
    **{58820 + i: (f"tangent_fivesixths_guarded_refuse_{i}", 1) for i in range(20)},
    58840: ("tangent_fivesixths_guarded_wrong_root", 4294967295),
    58841: ("tangent_fivesixths_guarded_disconnected_transitivity", 4294967295),
    58842: ("tangent_fivesixths_unguarded_shared_pending", 2),
    58843: ("tangent_fivesixths_guarded_unbound_scope", 1),
    58844: ("tangent_fivesixths_guarded_budget_refusal", 1),
    58845: ("tangent_fivesixths_guarded_swapped_add_accept", 0),
    58846: ("tangent_fivesixths_guarded_swapped_add_reverse_accept", 0),
    **{59100 + i: (f"tangent_sixsevenths_guarded_accept_{i}", 0) for i in range(20)},
    **{59120 + i: (f"tangent_sixsevenths_guarded_refuse_{i}", 1) for i in range(20)},
    59140: ("tangent_sixsevenths_guarded_wrong_root", 4294967295),
    59141: ("tangent_sixsevenths_guarded_disconnected_transitivity", 4294967295),
    59142: ("tangent_sixsevenths_unguarded_shared_pending", 2),
    59143: ("tangent_sixsevenths_guarded_unbound_scope", 1),
    59144: ("tangent_sixsevenths_guarded_budget_refusal", 1),
    59145: ("tangent_sixsevenths_guarded_swapped_add_accept", 0),
    59146: ("tangent_sixsevenths_guarded_swapped_add_reverse_accept", 0),
    **{59400 + i: (f"tangent_seveneighths_guarded_accept_{i}", 0) for i in range(20)},
    **{59420 + i: (f"tangent_seveneighths_guarded_refuse_{i}", 1) for i in range(20)},
    59440: ("tangent_seveneighths_guarded_wrong_root", 4294967295),
    59441: ("tangent_seveneighths_guarded_disconnected_transitivity", 4294967295),
    59442: ("tangent_seveneighths_unguarded_shared_pending", 2),
    59443: ("tangent_seveneighths_guarded_unbound_scope", 1),
    59444: ("tangent_seveneighths_guarded_budget_refusal", 1),
    59445: ("tangent_seveneighths_guarded_swapped_add_accept", 0),
    59446: ("tangent_seveneighths_guarded_swapped_add_reverse_accept", 0),
    **{59700 + i: (f"tangent_eightninths_guarded_accept_{i}", 0) for i in range(20)},
    **{59720 + i: (f"tangent_eightninths_guarded_refuse_{i}", 1) for i in range(20)},
    59740: ("tangent_eightninths_guarded_wrong_root", 4294967295),
    59741: ("tangent_eightninths_guarded_disconnected_transitivity", 4294967295),
    59742: ("tangent_eightninths_unguarded_shared_pending", 2),
    59743: ("tangent_eightninths_guarded_unbound_scope", 1),
    59744: ("tangent_eightninths_guarded_budget_refusal", 1),
    59745: ("tangent_eightninths_guarded_swapped_add_accept", 0),
    59746: ("tangent_eightninths_guarded_swapped_add_reverse_accept", 0),
    **{60100 + i: (f"tangent_ninetenths_guarded_accept_{i}", 0) for i in range(20)},
    **{60120 + i: (f"tangent_ninetenths_guarded_refuse_{i}", 1) for i in range(20)},
    60140: ("tangent_ninetenths_guarded_wrong_root", 4294967295),
    60141: ("tangent_ninetenths_guarded_disconnected_transitivity", 4294967295),
    60142: ("tangent_ninetenths_unguarded_shared_pending", 2),
    60143: ("tangent_ninetenths_guarded_unbound_scope", 1),
    60144: ("tangent_ninetenths_guarded_budget_refusal", 1),
    60145: ("tangent_ninetenths_guarded_swapped_add_accept", 0),
    60146: ("tangent_ninetenths_guarded_swapped_add_reverse_accept", 0),
    **{60400 + i: (f"tangent_tenelevenths_guarded_accept_{i}", 0) for i in range(20)},
    **{60420 + i: (f"tangent_tenelevenths_guarded_refuse_{i}", 1) for i in range(20)},
    60440: ("tangent_tenelevenths_guarded_wrong_root", 4294967295),
    60441: ("tangent_tenelevenths_guarded_disconnected_transitivity", 4294967295),
    60442: ("tangent_tenelevenths_unguarded_shared_pending", 2),
    60443: ("tangent_tenelevenths_guarded_unbound_scope", 1),
    60444: ("tangent_tenelevenths_guarded_budget_refusal", 1),
    60445: ("tangent_tenelevenths_guarded_swapped_add_accept", 0),
    60446: ("tangent_tenelevenths_guarded_swapped_add_reverse_accept", 0),
    **{60700 + i: (f"tangent_eleventwelfths_guarded_accept_{i}", 0) for i in range(20)},
    **{60720 + i: (f"tangent_eleventwelfths_guarded_refuse_{i}", 1) for i in range(20)},
    60740: ("tangent_eleventwelfths_guarded_wrong_root", 4294967295),
    60741: ("tangent_eleventwelfths_guarded_disconnected_transitivity", 4294967295),
    60742: ("tangent_eleventwelfths_unguarded_shared_pending", 2),
    60743: ("tangent_eleventwelfths_guarded_unbound_scope", 1),
    60744: ("tangent_eleventwelfths_guarded_budget_refusal", 1),
    60745: ("tangent_eleventwelfths_guarded_swapped_add_accept", 0),
    60746: ("tangent_eleventwelfths_guarded_swapped_add_reverse_accept", 0),
    **{61000 + i: (f"tangent_twelvethirteenths_guarded_accept_{i}", 0) for i in range(20)},
    **{61020 + i: (f"tangent_twelvethirteenths_guarded_refuse_{i}", 1) for i in range(20)},
    61040: ("tangent_twelvethirteenths_guarded_wrong_root", 4294967295),
    61041: ("tangent_twelvethirteenths_guarded_disconnected_transitivity", 4294967295),
    61042: ("tangent_twelvethirteenths_unguarded_shared_pending", 2),
    61043: ("tangent_twelvethirteenths_guarded_unbound_scope", 1),
    61044: ("tangent_twelvethirteenths_guarded_budget_refusal", 1),
    61045: ("tangent_twelvethirteenths_guarded_swapped_add_accept", 0),
    61046: ("tangent_twelvethirteenths_guarded_swapped_add_reverse_accept", 0),
    **{61300 + i: (f"tangent_thirteenfourteenths_guarded_accept_{i}", 0) for i in range(20)},
    **{61320 + i: (f"tangent_thirteenfourteenths_guarded_refuse_{i}", 1) for i in range(20)},
    61340: ("tangent_thirteenfourteenths_guarded_wrong_root", 4294967295),
    61341: ("tangent_thirteenfourteenths_guarded_disconnected_transitivity", 4294967295),
    61342: ("tangent_thirteenfourteenths_unguarded_shared_pending", 2),
    61343: ("tangent_thirteenfourteenths_guarded_unbound_scope", 1),
    61344: ("tangent_thirteenfourteenths_guarded_budget_refusal", 1),
    61345: ("tangent_thirteenfourteenths_guarded_swapped_add_accept", 0),
    61346: ("tangent_thirteenfourteenths_guarded_swapped_add_reverse_accept", 0),
    **{61600 + i: (f"tangent_fourteenfifteenths_guarded_accept_{i}", 0) for i in range(20)},
    **{61620 + i: (f"tangent_fourteenfifteenths_guarded_refuse_{i}", 1) for i in range(20)},
    61640: ("tangent_fourteenfifteenths_guarded_wrong_root", 4294967295),
    61641: ("tangent_fourteenfifteenths_guarded_disconnected_transitivity", 4294967295),
    61642: ("tangent_fourteenfifteenths_unguarded_shared_pending", 2),
    61643: ("tangent_fourteenfifteenths_guarded_unbound_scope", 1),
    61644: ("tangent_fourteenfifteenths_guarded_budget_refusal", 1),
    61645: ("tangent_fourteenfifteenths_guarded_swapped_add_accept", 0),
    61646: ("tangent_fourteenfifteenths_guarded_swapped_add_reverse_accept", 0),
}
BV_NAND_NOR_CONTROLS = {
    **{40400 + i: (f"bv_nand_nor_accept_{i}", 0) for i in range(8)},
    **{40400 + i: (f"bv_nand_nor_refuse_{i}", 1) for i in range(8, 20)},
    40420: ("retained_ternary_nand_idempotence", 0),
    40421: ("retained_ternary_nor_idempotence", 0),
}
add_controls(BV_NAND_NOR_CONTROLS)
SEQUENCE_REPLACEMENT_LENGTH_CONTROLS = {
    **{45000 + i: (f"sequence_replacement_length_accept_{i}", 0) for i in range(8)},
    **{45000 + i: (f"sequence_replacement_length_refuse_{i}", 1) for i in range(8, 24)},
    45024: ("sequence_replacement_length_wrong_advertised_root", 4294967295),
    45025: ("sequence_replacement_length_disconnected_transitivity", 4294967295),
    45026: ("sequence_replacement_length_shared_pending_occurrences", 2),
}
add_controls(SEQUENCE_REPLACEMENT_LENGTH_CONTROLS)
SEQUENCE_EXPANSION_CONTROLS = {
    **SEQUENCE_EQUALITY_CONTROLS,
    **{46100 + i: (f"sequence_expansion_accept_{i}", 0) for i in range(6)},
    **{46100 + i: (f"sequence_expansion_refuse_{i}", 1) for i in range(6, 14)},
    46120: ("sequence_expansion_wrong_root", 4294967295),
    46121: ("sequence_expansion_disconnected_transitivity", 4294967295),
    46122: ("sequence_expansion_shared_pending_occurrences", 2),
}
SEQUENCE_BOUNDARY_REPLACEMENT_CONTROLS = {
    **SEQUENCE_REPLACEMENT_CONTROLS,
    **{46200 + i: (f"replacement_boundary_accept_{i}", 0) for i in range(8)},
    **{46200 + i: (f"replacement_boundary_refuse_{i}", 1) for i in range(8, 20)},
    46220: ("replacement_boundary_wrong_root", 4294967295),
    46221: ("replacement_boundary_disconnected_transitivity", 4294967295),
    46222: ("replacement_boundary_shared_pending_occurrences", 2),
}
REGEX_BOUNDARY_CONTROLS = {
    **REGEX_LOOP_ALGEBRA_CONTROLS,
    **{46300 + i: (f"regex_boundary_accept_{i}", 0) for i in range(6)},
    **{46300 + i: (f"regex_boundary_refuse_{i}", 1) for i in range(6, 14)},
    46320: ("regex_boundary_wrong_root", 4294967295),
    46321: ("regex_boundary_disconnected_transitivity", 4294967295),
    46322: ("regex_boundary_shared_pending_occurrences", 2),
}
CHARACTER_BOUNDARY_CONTROLS = {
    **CHARACTER_CONTROLS,
    **{30300 + i: (f"character_boundary_accept_{i}", 0) for i in range(6)},
    **{30300 + i: (f"character_boundary_refuse_{i}", 1) for i in range(6, 14)},
}
SEQUENCE_SUFFIX_ACCESS_CONTROLS = {
    **{10000 + i: (f"sequence_element_accept_{i}", 0) for i in range(26)},
    **{10026 + i: (f"sequence_element_reject_{i}", 1) for i in range(34)},
    **{47000 + i: (f"sequence_suffix_access_accept_{i}", 0) for i in range(12)},
    **{47012 + i: (f"sequence_suffix_access_refuse_{i}", 1) for i in range(12)},
    47024: ("sequence_suffix_access_wrong_advertised_root", 4294967295),
    47025: ("sequence_suffix_access_disconnected_transitivity", 4294967295),
    47026: ("sequence_suffix_access_shared_pending_occurrences", 2),
}
ALGEBRAIC_FP_PRIMITIVE_CONTROLS = {
    **FLOATING_POINT_CONTROLS,
    **{48000 + i: (f"algebraic_fp_primitive_accept_{i}", 0) for i in range(36)},
    **{48040 + i: (f"algebraic_fp_primitive_refuse_{i}", 1) for i in range(20)},
    48060: ("algebraic_fp_primitive_wrong_root", 4294967295),
    48061: ("algebraic_fp_primitive_disconnected_transitivity", 4294967295),
    48062: ("algebraic_fp_primitive_shared_pending_occurrences", 2),
    48063: ("algebraic_fp_primitive_unbound_scope", 1),
    48064: ("algebraic_fp_primitive_budget_refusal", 1),
    48065: ("algebraic_fp_primitive_zero_with_nan_name_refusal", 1),
    48066: ("algebraic_fp_primitive_finite_with_zero_name_refusal", 1),
    48067: ("algebraic_fp_primitive_zero_with_finite_name_refusal", 1),
}
add_controls({index: item for index, item in ALGEBRAIC_FP_PRIMITIVE_CONTROLS.items()
              if index not in FLOATING_POINT_CONTROLS})
FP_ZERO_FMA_CONTROLS = {
    **ALGEBRAIC_FP_PRIMITIVE_CONTROLS,
    **{50200 + i: (f"fp_zero_fma_accept_{i}", 0) for i in range(20)},
    **{50220 + i: (f"fp_zero_fma_refuse_{i}", 1) for i in range(20)},
    50240: ("fp_zero_fma_wrong_root", 4294967295),
    50241: ("fp_zero_fma_disconnected_transitivity", 4294967295),
    50242: ("fp_zero_fma_shared_pending_occurrences", 2),
    50243: ("fp_zero_fma_unbound_scope", 1),
    50244: ("fp_zero_fma_budget_refusal", 1),
    50245: ("fp_zero_fma_symbolic_rounding", 0),
    **{50300 + i: (f"fp_exact_one_fma_accept_{i}", 0) for i in range(20)},
    **{50320 + i: (f"fp_exact_one_fma_refuse_{i}", 1) for i in range(20)},
    50340: ("fp_exact_one_fma_wrong_root", 4294967295),
    50341: ("fp_exact_one_fma_disconnected_transitivity", 4294967295),
    50342: ("fp_exact_one_fma_shared_pending_occurrences", 2),
    50343: ("fp_exact_one_fma_unbound_scope", 1),
    50344: ("fp_exact_one_fma_budget_refusal", 1),
    50345: ("fp_exact_one_fma_original_free_rounding_refusal", 1),
}
FP_INTEGER_CONTROLS = {**ALGEBRAIC_FP_PRIMITIVE_CONTROLS}
FP_INTEGER_CONTROLS.update({
    **{49040 + i: (f"fp_integer_predicate_accept_{i}", 0) for i in range(20)},
    **{49060 + i: (f"fp_integer_predicate_refuse_{i}", 1) for i in range(16)},
    **{49080 + i: (f"fp_integer_ieee_boundary_bits_{i}", 0) for i in range(35)},
    **{49120 + i: (f"fp_integer_exact_small_integer_{i}", 0) for i in range(31)},
    49160: ("fp_integer_wrong_root", 4294967295),
    49161: ("fp_integer_disconnected_transitivity", 4294967295),
    49162: ("fp_integer_shared_pending_occurrences", 2),
    49163: ("fp_integer_unbound_scope_refusal", 1),
    49164: ("fp_integer_budget_refusal", 1),
})
ACCEPTANCE_ROWS = {"finite-set": range(1044, 1078), "finite-field": range(1078, 1092),
                   "floating-point-integer": {1029, 1030},
                   "algebraic-fp-primitives": {119, 162, 197, 198, 199, 239, 1018, 1023, 1024, 1025, 1026, 1028},
                   "sequence-suffix-access": {652, 655, 656},
                   "arithmetic-transcendental": range(240, 271),
                   "arithmetic-nary-division": {196},
                   "arithmetic-complex": range(280, 286),
                   "sequence-replacement-length": {593},
                   "arithmetic-real-power": {112, 113, 135, *range(225, 238)},
                   "arithmetic-indexed": range(271, 280),
                   "bv-nand-nor": {340},
                   "legacy-smod": {527},
                   "bv-subtraction": {288, 296},
                   "indexed-legacy": {271, 272, 274, 276, 277, 279, 517, 520, 524, 526},
                   "arithmetic-power": {*range(112, 116), *range(146, 149), *range(216, 240)},
                   "bit-vector": range(287, 549), "array": range(549, 582),
                   "pseudo-boolean": range(1092, 1113), "pseudo-Boolean": range(1092, 1113),
                   "datatype": range(1113, 1124),
                   "binder": {1133, 1134, *range(1137, 1146)},
                   "floating-point": range(1000, 1044),
                   "character": range(986, 1000),
                   "regex-algebra": {832, 834, 835, 838, 839, 840, 841, 849, 857, 888, 900, 915},
                   "regex-structural": {829, 833, 848, 850, 865, 866, 867, 872, 873, 878},
                   "regex-ground": {917, 918, 939, 940, 941, 954, 955, 956, 958, 959},
                   "regex-language": {931, 932, 933, 976, 977, 978, 980, 982, 983, 984},
                   "regex-interval-word": {830, 859, 862, 863, 876, 935, 943, 946, 947, 948},
                   "regex-loop-algebra": {836, 837, 842, 843, 844, 845, 846, 847, 860, 861, 892, 975},
                   "sequence-equality": {670, 672, 673, 679, 681, 682, 688, 690, 692, *range(810, 816), 821, 822, 823},
                   "sequence-replacement": {676, 677, 678, 697, 698, 724, 729, 731, 732, 733, 734, 735, 736},
                   "sequence-search-extended": {707, 708, 710, 712, 713, 715, 716, 717, 722, 723},
                   "sequence-numeric": {780, 781, 783, 785, 786, 787, 789, 805, 816, 817},
                   "sequence-replace-all": {*range(737, 745), 950, 952},
                   "sequence-higher-algebra": {605, 680, 687, 699, 746, 750, 751, 754, 755, 756,
                                              757, 760, 761, 762, 763, 764, 765, 767, 768, 966, 985,
                                              700, 766, 782, 799, 819, 820, 824, 942, 949, 987},
                   "regex-replace-preimage": {809, 953, 967, 968, 969, 970, 971, 972, 973, 974},
                   "array-function": {555, 556, 563, 564, 565, 578, 579, 580, 581, 1135, 1136},
                   "typed-value": {54, 58, 59, 62, 63, 64, 1101, 1124, 1125, 1126}}
add_controls({6400 + i: (f"sequence_boundary_accept_{i}", 0) for i in range(50)})
add_controls({6500 + i: (f"sequence_boundary_reject_{i}", 1) for i in range(12)})
add_controls({6520 + i: (f"sequence_equality_context_accept_{i}", 0) for i in range(2)})
add_controls({6600 + i: (f"sequence_algebra_accept_{i}", 0) for i in range(28)})
add_controls({6700 + i: (f"sequence_algebra_reject_{i}", 1) for i in range(16)})
add_controls({6800 + i: (f"sequence_scalar_accept_{i}", 0) for i in range(34)})
add_controls({6900 + i: (f"sequence_scalar_reject_{i}", 1) for i in range(20)})
add_controls({7000 + i: (f"sequence_predicate_accept_{i}", 0) for i in range(32)})
add_controls({7100 + i: (f"sequence_predicate_reject_{i}", 1) for i in range(20)})
add_controls({7200 + i: (f"sequence_traversal_accept_{i}", 0) for i in range(28)})
add_controls({7300 + i: (f"sequence_traversal_reject_{i}", 1) for i in range(20)})
add_controls({2500 + i: (f"bv_overflow_accept_{i}", 0) for i in range(68)})
add_controls({2600 + i: (f"bv_division_distribution_accept_{i}", 0) for i in range(90)})
add_controls({2700 + i: (f"bv_division_distribution_reject_{i}", 1) for i in range(24)})
add_controls({20000 + i: (f"bv_standard_gap_accept_{i}", 0) for i in range(40)})
add_controls({20100 + i: (f"bv_standard_gap_reject_{i}", 1) for i in range(24)})
add_controls({20200 + i: (f"bv_scoped_concat_{i}", 0 if i < 4 else 1) for i in range(9)})
BITVECTOR_CONTROLS = {
    index: control for index, control in CONTROLS.items()
    if 2600 <= index < 2690 or 2700 <= index < 2724
    or 20000 <= index < 20040 or 20100 <= index < 20124 or 20200 <= index < 20209
}
BITVECTOR_CONTROLS.update({
    7800: ("bv_wrong_advertised_root", 4294967295),
    7801: ("bv_disconnected_transitivity", 4294967295),
    7802: ("bv_shared_pending_occurrences", 2),
    7803: ("bv_reflexive_root", 0),
})
add_controls({2570 + i: (f"bv_overflow_reject_{i}", 1) for i in range(24)})


add_controls({
    10800: ("power_choice_negative_odd", 0),
    10801: ("power_choice_negative_even", 0),
    10802: ("power_choice_negative_reverse", 0),
    10803: ("power_choice_zero_base", 0),
    10804: ("power_choice_zero_reverse", 0),
    10805: ("power_choice_minus_one_base", 0),
    10806: ("power_choice_minus_one_reverse", 0),
    10807: ("power_choice_arbitrary_base", 0),
    10808: ("power_choice_compound_exponent", 0),
    10809: ("power_choice_unit_base", 0),
    10810: ("power_choice_negative_zero_base", 0),
    10811: ("power_choice_negative_parity", 0),
    10812: ("power_choice_wrong_odd_parity_refusal", 1),
    10813: ("power_choice_wrong_even_parity_refusal", 1),
    10814: ("power_choice_wrong_unit_value_refusal", 1),
    10815: ("power_choice_wrong_fallback_refusal", 1),
    10816: ("power_choice_wrong_base_refusal", 1),
    10817: ("power_choice_wrong_second_guard_refusal", 1),
    10818: ("power_choice_positive_exponent_refusal", 1),
    10819: ("power_choice_symbolic_negative_refusal", 1),
    10820: ("power_choice_real_power_refusal", 1),
    10821: ("power_choice_uninterpreted_power_refusal", 1),
    10822: ("power_choice_power_name_refusal", 1),
    10823: ("power_choice_power_parameter_refusal", 1),
    10824: ("power_choice_power_tag_refusal", 1),
    10825: ("power_choice_power_arity_refusal", 1),
    10826: ("power_choice_fake_int_refusal", 1),
    10827: ("power_choice_ite_name_refusal", 1),
    10828: ("power_choice_ite_tag_refusal", 1),
    10829: ("power_choice_equality_tag_refusal", 1),
    10830: ("power_choice_modulus_refusal", 1),
    10831: ("power_choice_quotient_refusal", 1),
    10832: ("power_choice_uninterpreted_modulo_refusal", 1),
    10833: ("power_choice_wrong_parity_operand_refusal", 1),
    10834: ("power_choice_parity_value_refusal", 1),
    10835: ("power_choice_zero_guard_refusal", 1),
    10836: ("power_choice_zero_values_refusal", 1),
    10837: ("power_choice_budget_refusal", 1),
    10838: ("power_choice_modulo_parameter_refusal", 1),
    10839: ("power_choice_zero_operand_refusal", 1),
    10700: ("power_one_base", 0),
    10701: ("power_zero_exponent_reverse", 0),
    10702: ("power_one_exponent", 0),
    10703: ("power_numeral", 0),
    10704: ("power_numeral_degree_boundary", 0),
    10705: ("power_negative_truncation", 0),
    10706: ("power_negative_odd_unit", 0),
    10707: ("power_zero_zero", 0),
    10708: ("power_negative_even_unit", 0),
    10709: ("power_zero_negative", 0),
    10710: ("power_wrong_numeral", 1),
    10711: ("power_wrong_identity_target", 1),
    10712: ("power_symbolic_negative_not_zero", 1),
    10713: ("power_real_not_integer", 1),
    10714: ("power_uninterpreted_refusal", 1),
    10715: ("power_wrong_name", 1),
    10716: ("power_wrong_parameter", 1),
    10717: ("power_wrong_tag", 1),
    10718: ("power_wrong_arity", 1),
    10719: ("power_numeral_degree_refusal", 1),
    10720: ("power_endpoint_budget_refusal", 1),
    10721: ("power_named_sort_refusal", 1),
})


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def source_hashes():
    paths = sorted(p for p in HERE.iterdir() if p.suffix in (".py", ".cpp", ".h", ".fst"))
    return {p.relative_to(ROOT).as_posix(): sha256(p) for p in paths}


def validate_sources(data):
    if data.get("sources_sha256") != source_hashes():
        raise ValueError("Test sources changed; rerun extract and pulse before using these results")
    for name, digest in data.get("dependencies_sha256", {}).items():
        if sha256(ROOT / name) != digest:
            raise ValueError(f"Checker source changed: {name}; rerun pulse")


def validate_artifact(output, item, suffix):
    path = output / "native" / (item["id"] + suffix)
    if sha256(path) != item["artifacts_sha256"][suffix]:
        raise ValueError(f"Changed proof artifact: {path}")
    return path


def matrix_rows(text):
    rows = []
    section = ""
    lines = text.splitlines()
    start, end = "<!-- arena-rule-matrix:start -->", "<!-- arena-rule-matrix:end -->"
    marked = start in lines or end in lines
    if marked and (lines.count(start) != 1 or lines.count(end) != 1 or lines.index(start) >= lines.index(end)):
        raise ValueError("Invalid rule matrix boundaries")
    active = not marked
    for line_number, line in enumerate(lines):
        if marked:
            if line == start:
                active = True
                continue
            if line == end:
                break
            if not active:
                continue
        elif line.startswith("## Integration") or line == "<!-- arena-unit-tests:start -->":
            break
        if line.startswith("### "):
            section = line[4:]
        if line.startswith("| ") and ("\u2713" in line or "\u2014" in line):
            fields = line.strip().strip("|").split("|")
            # Measured columns, when present, are not part of the rule identity.
            if len(fields) not in (5, 6, 10, 12):
                raise ValueError(f"Unexpected matrix shape at line {line_number + 1}")
            rows.append(dict(row=len(rows) + 1, line=line_number, section=section,
                             rule=fields[0].strip(), legacy=fields[1].strip(),
                             arena=fields[2].strip(), certified=fields[3].strip(),
                             unit_test=fields[4].strip()))
    return rows


def replace_report_block(text, name, block):
    start, end = f"<!-- {name}:start -->", f"<!-- {name}:end -->"
    if start in text:
        first = text.index(start)
        last = text.index(end, first) + len(end)
    else:
        boundary = "<!-- arena-rule-matrix:start -->"
        first = text.index(boundary if boundary in text else "## Integration")
        last = first
    return text[:first] + block.rstrip() + "\n\n" + text[last:].lstrip("\n")


def refresh_dashboard():
    command([sys.executable, ROOT / "scripts" / "arena_progress.py", "--report", REPORT])


@lru_cache(maxsize=1)
def load_fixtures():
    import fixtures
    for name in ("cases_bv", "cases_seq", "cases_theories"):
        if importlib.util.find_spec(name) is not None:
            importlib.import_module(name).register()
    return fixtures.CASES, fixtures.UNSUPPORTED


def fp_integer_variants(cases):
    variants = []
    for mode, upper, lower in (("RNA", True, True), ("RTP", True, False),
                               ("RTN", False, True), ("RTZ", False, False)):
        overflow = ("(or (>= x 16) (<= x (- 16)))" if upper and lower else
                    "(>= x 16)" if upper else "(<= x (- 16))" if lower else "false")
        for row, predicate in ((1029, "fp.isInfinite"), (1030, "fp.isNormal")):
            normal = (f"(and (not (= x 0)) (not {overflow}))" if upper or lower else
                      "(not (= x 0))")
            variants.append(dict(cases[row], id=f"r{row:04}_{mode.lower()}",
                row=row, replay_index=49000 + len(variants), rounding_mode=mode,
                source=f"({predicate} ((_ to_fp 3 4) {mode} (to_real x)))",
                expected=overflow if row == 1029 else normal))
    return variants


def fp_zero_fma_variants(cases, row=1025):
    if row not in (1024, 1025):
        raise ValueError("Zero-FMA variants require row 1024 or 1025")
    variants = []
    for mode in ("RNE", "RNA", "RTP", "RTN", "RTZ"):
        for negative in (False, True):
            if mode == "RNE" and not negative:
                continue
            zero, opposite = ("-zero", "+zero") if negative else ("+zero", "-zero")
            choice = f"(ite (fp.isNegative fx) (_ {opposite} 3 4) (_ {zero} 3 4))"
            addend = "(fp #b0 #b011 #b000)" if row == 1024 else "fy"
            target = addend if row == 1024 else f"(fp.add {mode} {choice} fy)"
            variants.append(dict(cases[row],
                id=f"r{row}_{'nzero' if negative else 'pzero'}_{mode.lower()}",
                row=row, replay_index=50000 + 100 * (1025 - row) + len(variants), rounding_mode=mode,
                zero_sign=negative, source=f"(fp.fma {mode} (_ {zero} 3 4) fx {addend})",
                expected=f"(ite (not (or (fp.isNaN fx) (fp.isInfinite fx))) "
                         f"{target} (_ NaN 3 4))"))
    return variants


def array_constant_variants(cases):
    variants = []
    for position in range(3):
        for value in ("0", "1", "(carrier_value x)"):
            operands = ["x", "y", "z"]
            operands[position] = value
            x, y, z = operands
            variants.append(dict(cases[580], id=f"r0580_value_{position}_{len(variants)}",
                row=580, replay_index=50400 + len(variants), value_position=position, engine="legacy",
                options=cases[580]["options"] + " fixture_exact:true",
                prelude=cases[580]["prelude"] + " (declare-fun carrier_value (Int) Int)",
                source=f"(= (store ((as const (Array U Int)) {x}) ui {y}) "
                       f"((as const (Array U Int)) {z}))",
                expected=f"(forall ((i U)) (! (= (ite (= i ui) {y} {x}) {z}) :skolemid generated))"))
    return variants


def tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_atan_{index}", row=253,
             replay_index=50600 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (atan r) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="r")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def negative_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_negative_atan_{index}", row=253,
             replay_index=50900 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (- (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (- (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def half_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_half_atan_{index}", row=253,
             replay_index=51200 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 2.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 2.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def quarter_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_quarter_atan_{index}", row=253,
             replay_index=51500 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 4.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 4.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def eighth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_eighth_atan_{index}", row=253,
             replay_index=51800 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 8.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 8.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def sixteenth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_sixteenth_atan_{index}", row=253,
             replay_index=52100 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 16.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 16.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def thirtysecond_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_thirtysecond_atan_{index}", row=253,
             replay_index=52400 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 32.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 32.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def sixtyfourth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_sixtyfourth_atan_{index}", row=253,
             replay_index=52700 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 64.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 64.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def hundredtwentyeighth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_hundredtwentyeighth_atan_{index}", row=253,
             replay_index=53000 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 128.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 128.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def twohundredfiftysixth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_twohundredfiftysixth_atan_{index}", row=253,
             replay_index=53300 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 256.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 256.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def fivehundredtwelfth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_fivehundredtwelfth_atan_{index}", row=253,
             replay_index=53600 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 512.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 512.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def thousandtwentyfourth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_thousandtwentyfourth_atan_{index}", row=253,
             replay_index=53900 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 1024.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 1024.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def twothousandfortyeighth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_twothousandfortyeighth_atan_{index}", row=253,
             replay_index=54200 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 2048.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 2048.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def fourthousandninetysixth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_fourthousandninetysixth_atan_{index}", row=253,
             replay_index=54500 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 4096.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 4096.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def eightthousandonehundredninetysecond_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_eightthousandonehundredninetysecond_atan_{index}", row=253,
             replay_index=54800 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 8192.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 8192.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def sixteenthousandthreehundredeightyfourth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_sixteenthousandthreehundredeightyfourth_atan_{index}", row=253,
             replay_index=55100 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 16384.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 16384.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def thirtytwothousandsevenhundredsixtyeighth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_thirtytwothousandsevenhundredsixtyeighth_atan_{index}", row=253,
             replay_index=55400 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 32768.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 32768.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def sixtyfivethousandfivehundredthirtysixth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_sixtyfivethousandfivehundredthirtysixth_atan_{index}", row=253,
             replay_index=55700 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 65536.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 65536.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def onehundredthirtyonethousandseventysecond_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_onehundredthirtyonethousandseventysecond_atan_{index}", row=253,
             replay_index=56000 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 131072.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 131072.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def twohundredsixtytwothousandonehundredfortyfourth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_twohundredsixtytwothousandonehundredfortyfourth_atan_{index}", row=253,
             replay_index=56300 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 262144.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 262144.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def fivehundredtwentyfourthousandtwohundredeightyeighth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_fivehundredtwentyfourthousandtwohundredeightyeighth_atan_{index}", row=253,
             replay_index=56600 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 524288.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 524288.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def onemillionfortyeightthousandfivehundredseventysixth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_onemillionfortyeightthousandfivehundredseventysixth_atan_{index}", row=253,
             replay_index=56900 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 1048576.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 1048576.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def twomillionninetyseventhousandonehundredfiftysecond_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_twomillionninetyseventhousandonehundredfiftysecond_atan_{index}", row=253,
             replay_index=57200 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 2097152.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 2097152.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def fifth_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_fifth_atan_{index}", row=253,
             replay_index=57500 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 1.0 5.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 1.0 5.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def twothirds_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_twothirds_atan_{index}", row=253,
             replay_index=57800 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 2.0 3.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 2.0 3.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def threequarters_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_threequarters_atan_{index}", row=253,
             replay_index=58100 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 3.0 4.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 3.0 4.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def fourfifths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_fourfifths_atan_{index}", row=253,
             replay_index=58400 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 4.0 5.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 4.0 5.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def fivesixths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_fivesixths_atan_{index}", row=253,
             replay_index=58700 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 5.0 6.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 5.0 6.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def sixsevenths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_sixsevenths_atan_{index}", row=253,
             replay_index=59000 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 6.0 7.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 6.0 7.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def seveneighths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_seveneighths_atan_{index}", row=253,
             replay_index=59300 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 7.0 8.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 7.0 8.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def eightninths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_eightninths_atan_{index}", row=253,
             replay_index=59600 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 8.0 9.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 8.0 9.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def ninetenths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_ninetenths_atan_{index}", row=253,
             replay_index=59900 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 9.0 10.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 9.0 10.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def tenelevenths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_tenelevenths_atan_{index}", row=253,
             replay_index=60200 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 10.0 11.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 10.0 11.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def eleventwelfths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_eleventwelfths_atan_{index}", row=253,
             replay_index=60500 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 11.0 12.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 11.0 12.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def twelvethirteenths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_twelvethirteenths_atan_{index}", row=253,
             replay_index=60800 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 12.0 13.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 12.0 13.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def thirteenfourteenths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_thirteenfourteenths_atan_{index}", row=253,
             replay_index=61100 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 13.0 14.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 13.0 14.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def fourteenfifteenths_tangent_guarded_variants(cases):
    return [
        dict(cases[253], id=f"r0253_fourteenfifteenths_atan_{index}", row=253,
             replay_index=61400 + index, pi_offset=offset, engine="legacy",
             source=f"(tan (+ (* (/ 14.0 15.0) (atan r)) (* "
                    f"{f'(- {-offset}.0)' if offset < 0 else f'{offset}.0'} pi)))",
             expected="(tan (* (/ 14.0 15.0) (atan r)))")
        for index, offset in enumerate((-9, -7, -5, -3, -1, 1, 3, 5, 7, 9))
    ]


def extract(args):
    cases, unsupported = load_fixtures()
    rows = matrix_rows(REPORT.read_text(encoding="utf-8"))
    selected = [r for r in rows if not args.rows or r["row"] in args.rows]
    missing = {r["row"] for r in selected} - cases.keys() - unsupported.keys()
    if missing:
        raise ValueError("Unclassified rule rows: " + ", ".join(map(str, sorted(missing))))
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    native = output / "native"
    native.mkdir(exist_ok=True)
    for stale in ("extracted.json", "results.json", "replay.so"):
        (output / stale).unlink(missing_ok=True)
    manifest = []
    lines = []
    for row in selected:
        number = row["row"]
        item = dict(row, id=f"r{number:04}")
        if number in unsupported:
            item.update(status="UNSUPPORTED", reason=unsupported[number])
        else:
            fixture = cases[number]
            item.update(fixture)
            engine = fixture["engine"] or ("arena" if row["arena"] == "\u2713" else "legacy")
            item["engine"] = engine
            if engine == "arena-construction":
                item["native_ast_status"] = "NO_REWRITE"
            item["proof_origin"] = ("raw n-ary arena constructor witness; native AST proof is only a lowering cross-check"
                                    if engine == "arena-construction" else
                                    "helper/local rewrite leaf wrapper" if
                                    engine in ("native-helper", "legacy-local", "legacy-arith-local")
                                    else "certified producer" if engine == "certified"
                                    else "rewriter proof")
            options = fixture["options"]
            if fixture["exact"]:
                options += " fixture_exact:true"
            fields = (item["id"], engine, options, " ".join(fixture["prelude"].split()),
                      fixture["source"], fixture["expected"])
            if any("\t" in value or "\n" in value for value in fields):
                raise ValueError(f"Multiline/tabbed fixture {item['id']}")
            lines.append("\t".join(fields))
            for suffix in (".proof", ".proof.json", ".fst.inc", ".source.smt2", ".actual.smt2", ".expected.smt2"):
                (native / (item["id"] + suffix)).unlink(missing_ok=True)
        manifest.append(item)
    variants = []
    if getattr(args, "acceptance_family", None) == "floating-point-integer":
        if {item["row"] for item in manifest} != {1029, 1030}:
            raise ValueError("Integer FP mode variants require both selected matrix rows")
        variants = fp_integer_variants(cases)
    elif getattr(args, "acceptance_family", None) == "algebraic-fp-primitives":
        variants = [variant for row in sorted({item["row"] for item in manifest} & {1024, 1025})
                    for variant in fp_zero_fma_variants(cases, row)]
    elif getattr(args, "acceptance_family", None) == "array-function" and any(
        item["row"] == 580 for item in manifest
    ):
        variants = array_constant_variants(cases)
    elif getattr(args, "acceptance_family", None) == "arithmetic-transcendental" and any(
        item["row"] == 253 for item in manifest
    ):
        variants = (tangent_guarded_variants(cases) + negative_tangent_guarded_variants(cases) +
                    half_tangent_guarded_variants(cases) + quarter_tangent_guarded_variants(cases) +
                    eighth_tangent_guarded_variants(cases) + sixteenth_tangent_guarded_variants(cases) +
                    thirtysecond_tangent_guarded_variants(cases) +
                    sixtyfourth_tangent_guarded_variants(cases) +
                    hundredtwentyeighth_tangent_guarded_variants(cases) +
                    twohundredfiftysixth_tangent_guarded_variants(cases) +
                    fivehundredtwelfth_tangent_guarded_variants(cases) +
                    thousandtwentyfourth_tangent_guarded_variants(cases) +
                    twothousandfortyeighth_tangent_guarded_variants(cases) +
                    fourthousandninetysixth_tangent_guarded_variants(cases) +
                    eightthousandonehundredninetysecond_tangent_guarded_variants(cases) +
                    sixteenthousandthreehundredeightyfourth_tangent_guarded_variants(cases) +
                    thirtytwothousandsevenhundredsixtyeighth_tangent_guarded_variants(cases) +
                    sixtyfivethousandfivehundredthirtysixth_tangent_guarded_variants(cases) +
                    onehundredthirtyonethousandseventysecond_tangent_guarded_variants(cases) +
                    twohundredsixtytwothousandonehundredfortyfourth_tangent_guarded_variants(cases) +
                    fivehundredtwentyfourthousandtwohundredeightyeighth_tangent_guarded_variants(cases) +
                    onemillionfortyeightthousandfivehundredseventysixth_tangent_guarded_variants(cases) +
                    twomillionninetyseventhousandonehundredfiftysecond_tangent_guarded_variants(cases) +
                    fifth_tangent_guarded_variants(cases) +
                    twothirds_tangent_guarded_variants(cases) +
                    threequarters_tangent_guarded_variants(cases) +
                    fourfifths_tangent_guarded_variants(cases) +
                    fivesixths_tangent_guarded_variants(cases) +
                    sixsevenths_tangent_guarded_variants(cases) +
                    seveneighths_tangent_guarded_variants(cases) +
                    eightninths_tangent_guarded_variants(cases) +
                    ninetenths_tangent_guarded_variants(cases) +
                    tenelevenths_tangent_guarded_variants(cases) +
                    eleventwelfths_tangent_guarded_variants(cases) +
                    twelvethirteenths_tangent_guarded_variants(cases) +
                    thirteenfourteenths_tangent_guarded_variants(cases) +
                    fourteenfifteenths_tangent_guarded_variants(cases))
    if variants:
        for item in variants:
            item.update(engine=item.get("engine") or "arena", proof_origin="rewriter proof")
            fields = (item["id"], item["engine"], item["options"],
                      " ".join(item["prelude"].split()), item["source"], item["expected"])
            lines.append("\t".join(fields))
            for suffix in (".proof", ".proof.json", ".fst.inc", ".source.smt2", ".actual.smt2", ".expected.smt2"):
                (native / (item["id"] + suffix)).unlink(missing_ok=True)
    case_file = output / "cases.tsv"
    case_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    binary = args.test_z3.resolve()
    command = [str(binary), "/seq", "arena_unit_tests", str(case_file), str(native)]
    result = subprocess.run(command, cwd=ROOT, text=True, encoding="utf-8", errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "native.log").write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"Native harness failed ({result.returncode}); see {output / 'native.log'}")
    measured = {}
    for line in (native / "native.tsv").read_text(encoding="utf-8").splitlines():
        identifier, status, detail, milliseconds = line.split("\t")
        measured[identifier] = dict(status=status, native_ms=float(milliseconds), detail=detail)
    if set(measured) != {item["id"] for item in [*manifest, *variants] if "engine" in item}:
        raise ValueError("Native runner did not return exactly the requested fixtures")
    for item in [*manifest, *variants]:
        if item["id"] in measured:
            item.update(measured[item["id"]])
            proof = native / (item["id"] + ".proof")
            if proof.is_file():
                item["proof_sha256"] = sha256(proof)
                item["proof_bytes"] = proof.stat().st_size
            if item["status"] in REPLAYABLE:
                item["artifacts_sha256"] = {
                    suffix: sha256(native / (item["id"] + suffix))
                    for suffix in (".proof", ".fst.inc", ".source.smt2", ".actual.smt2", ".expected.smt2")}
                item["native_pending"] = int(item["detail"])
                graph = native / (item["id"] + ".proof.json")
                if graph.is_file():
                    item["artifacts_sha256"][".proof.json"] = sha256(graph)
    metadata = dict(timestamp=datetime.now(timezone.utc).isoformat(),
                    revision=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
                    test_z3=binary.relative_to(ROOT).as_posix() if binary.is_relative_to(ROOT) else str(binary),
                    test_z3_sha256=sha256(binary), sources_sha256=source_hashes(), cases=manifest)
    if variants:
        metadata["native_variants"] = variants
    (output / "extracted.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(dict(Counter(item["status"] for item in manifest)), flush=True)
    for item in manifest:
        if item["status"] not in ("PASS", "UNSUPPORTED"):
            print(item["id"], item["status"], item["detail"], flush=True)
    for item in manifest:
        expected = item.get("expected_status", "PASS")
        if item["status"] not in (expected, "UNSUPPORTED"):
            raise RuntimeError(f"Unexpected native outcome for {item['id']}: {item['status']}")
        if "expected_error" in item and item["expected_error"] not in item["detail"]:
            raise RuntimeError(f"Changed native failure for {item['id']}")
        if "expected_actual" in item:
            actual = (native / (item["id"] + ".actual.smt2")).read_text(encoding="utf-8").strip()
            if actual != item["expected_actual"]:
                raise RuntimeError(f"Changed native discrepancy for {item['id']}: {actual}")


def command(args, *, cwd=None, log=None):
    started_at = datetime.now(timezone.utc).isoformat()
    start = time.perf_counter()
    result = subprocess.run([str(x) for x in args], cwd=cwd, text=True, encoding="utf-8",
                            errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    seconds = time.perf_counter() - start
    if log:
        log = Path(log)
        log.write_text(result.stdout, encoding="utf-8")
        log.with_name(log.name + ".timing.json").write_text(json.dumps({
            "program": Path(str(args[0])).name, "started_at": started_at,
            "seconds": seconds, "returncode": result.returncode,
        }, indent=2) + "\n", encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"Command failed ({result.returncode}): {' '.join(map(str, args))}\n{result.stdout[-6000:]}")
    return result.stdout


def mirror_verification_sources(source, directory, hashes):
    source, directory = Path(source).resolve(), Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    for path in directory.rglob("*"):
        if path.is_file() and path.suffix in (".fst", ".fsti") and path.relative_to(directory).as_posix() not in hashes:
            path.unlink()
    for name, expected in hashes.items():
        original, mirrored = source / name, directory / name
        if not original.resolve().is_relative_to(source) or not mirrored.resolve().is_relative_to(directory):
            raise ValueError(f"Verification source escapes its directory: {name}")
        data = original.read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"Verification source changed while staging: {name}")
        if not mirrored.is_file() or sha256(mirrored) != expected:
            mirrored.parent.mkdir(parents=True, exist_ok=True)
            mirrored.write_bytes(data)
        if sha256(mirrored) != expected:
            raise ValueError(f"Verification mirror changed: {name}")


def stage_checker_sources(source, directory):
    import checker_scope
    hashes = {
        path.relative_to(source).as_posix(): sha256(path)
        for parent in checker_scope.source_directories(source)
        for path in parent.iterdir()
        if path.is_file() and path.suffix in (".fst", ".fsti")
    }
    mirror_verification_sources(source, directory, hashes)


def prepare(args):
    if sys.platform != "linux":
        raise RuntimeError("Run F*/Pulse verification in Linux/WSL")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(ROOT / "fstar" / "tools"))
    import checker_scope
    verification_directory = cache / "arena-production-sources"
    stage_checker_sources(ROOT / "fstar", verification_directory)
    sources = sorted(checker_scope.verification_closure(
        checker_scope.dependency_command(str(args.fstar), [
            "glue/proof/Z3.Proof.Checker.fst", "glue/checker/Z3.Checker.InMemory.fst",
            "glue/proof/Z3.Proof.BinderGuard.fst",
            "theories/complex/Z3.Complex.RewriteDispatch.fst",
            "theories/arith/Z3.Arith.Transcendental.RewriteDispatch.fst",
            "theories/arith/Z3.Arith.Transcendental.InverseDispatch.fst",
            "theories/arith/real/Z3.Arith.Real.AlgebraicDispatch.fst",
            "theories/arith/Z3.Arith.NaryDivisionDispatch.fst",
            "theories/quantifier/Z3.Quantifier.BoundedDispatch.fst",
            "theories/fp/Z3.FloatingPoint.RewriteDispatch.fst",
            "theories/fp/Z3.FloatingPoint.ArithmeticDispatch.fst",
            "theories/fp/Z3.FloatingPoint.ConversionDispatch.fst",
            "theories/fp/Z3.FloatingPoint.PrimitiveDispatch.fst",
            "theories/fp/Z3.FloatingPoint.IntegerDispatch.fst",
            "theories/seq/Z3.Char.NativeDispatch.fst",
            "theories/seq/Z3.Char.IntervalDispatch.fst",
            "theories/regex/Z3.Regex.AlgebraDispatch.fst",
            "theories/quantifier/Z3.Quantifier.NativeRewriteDispatch.fst",
            "theories/finite_set/Z3.FiniteSet.RewriteDispatch.fst",
            "theories/finite_set/Z3.FiniteSet.ExtendedDispatch.fst",
            "theories/finite_set/Z3.FiniteSet.EqualityDispatch.fst",
            "theories/finite_field/Z3.FiniteField.RewriteDispatch.fst",
            "theories/finite_field/Z3.FiniteField.Soundness.fst",
            "theories/array/Z3.Array.RewriteDispatch.fst",
            "theories/pb/Z3.PseudoBoolean.BoundedDispatch.fst",
            "theories/pb/Z3.PseudoBoolean.ExhaustiveDispatch.fst",
            "theories/array/Z3.Array.PrimitiveDispatch.fst",
            "theories/array/Z3.Array.BooleanDispatch.fst",
            "theories/array/Z3.Array.FunctionDispatch.fst",
            "theories/array/Z3.Array.CarrierDispatch.fst",
            "semantics/Z3.Semantics.FiniteContextTests.fst",
            "glue/proof/Z3.Proof.DistinctRewriteTests.fst",
            "glue/proof/Z3.Proof.ValueIteTests.fst",
            "glue/proof/Z3.Proof.FiniteDomainRewriteTests.fst",
            "theories/pb/Z3.PseudoBoolean.RationalTests.fst",
            "theories/quantifier/Z3.Quantifier.RewriteDispatch.fst",
            "theories/arith/integer/Z3.Arith.Integer.ScopedComparison.fst",
            "theories/arith/integer/Z3.Arith.Integer.IndexedBitwiseTests.fst",
            "theories/bv/Z3.Bv.LegacyDiv0Tests.fst",
            "theories/pb/Z3.PseudoBoolean.RewriteDispatch.fst",
            "theories/datatype/Z3.Datatype.RewriteDispatch.fst",
            "theories/bv/Z3.Bv.ScopedConcat.fst",
            "theories/seq/Z3.Seq.TraversalDispatch.fst",
            "theories/seq/Z3.Seq.WindowDispatch.fst",
            "theories/seq/Z3.Seq.GroundDispatch.fst",
            "theories/seq/Z3.Seq.SearchDispatch.fst",
            "theories/seq/Z3.Seq.GroundPredicateDispatch.fst",
            "theories/seq/Z3.Seq.ConditionalDispatch.fst",
            "theories/seq/Z3.Seq.ElementDispatch.fst",
            "theories/seq/Z3.Seq.CharacterDispatch.fst",
            "theories/seq/Z3.Seq.BoundaryDispatch.fst",
            "theories/seq/Z3.Seq.HigherOrderDispatch.fst",
            "theories/seq/Z3.Seq.HigherOrderAlgebra.fst",
            "theories/seq/Z3.Seq.FoldDispatch.fst",
            "theories/seq/Z3.Seq.FoldSummaryDispatch.fst",
            "theories/seq/Z3.Seq.EqualityDispatch.fst",
            "theories/seq/Z3.Seq.ReplacementDispatch.fst",
            "theories/seq/Z3.Seq.SearchExtendedDispatch.fst",
            "theories/seq/Z3.Seq.NumericDispatch.fst",
            "theories/seq/Z3.Seq.ReplaceAllDispatch.fst",
            "theories/regex/Z3.Regex.ReverseDispatch.fst",
            "theories/regex/Z3.Regex.LoopDispatch.fst",
            "theories/regex/Z3.Regex.ClosureDispatch.fst",
            "theories/regex/Z3.Regex.MembershipDispatch.fst",
            "theories/regex/Z3.Regex.StructuralDispatch.fst",
            "theories/regex/Z3.Regex.GroundDispatch.fst",
            "theories/regex/Z3.Regex.ReplacePreimageDispatch.fst",
            "theories/regex/Z3.Regex.LanguageDispatch.fst",
            "theories/regex/Z3.Regex.SequenceDispatch.fst",
            "theories/regex/Z3.Regex.IntervalWordDispatch.fst",
            "theories/regex/Z3.Regex.LoopAlgebraDispatch.fst",
            "theories/regex/Z3.Regex.MembershipStructureDispatch.fst",
            "theories/regex/Z3.Regex.RangeEmptinessDispatch.fst",
            "theories/regex/Z3.Regex.RepetitionDispatch.fst",
            "theories/regex/Z3.Regex.SingletonDispatch.fst",
            "theories/regex/Z3.Regex.CharacterClassDispatch.fst",
            "theories/seq/Z3.Seq.WordDispatch.fst",
            "theories/seq/Z3.Seq.NativeReplacementDispatch.fst",
            "theories/seq/Z3.Seq.DecimalDispatch.fst"], verification_directory), verification_directory))
    hashes = {(ROOT / "fstar" / name).relative_to(ROOT).as_posix(): sha256(ROOT / "fstar" / name)
              for name in sources}
    version = command([args.smt, "--version"]).strip()
    match = re.search(r"Z3 version (\d+\.\d+\.\d+)", version)
    if not match:
        raise RuntimeError("Cannot determine checkout SMT version")
    identity = dict(sources=hashes, fstar=command([args.fstar, "--version"]).strip(),
                    verification_directory=str(verification_directory),
                    smt_sha256=sha256(args.smt), z3rlimit_factor=16)
    stamp = cache / "arena-dependencies.json"
    previous = json.loads(stamp.read_text()) if stamp.is_file() else {}
    checked = {name: sha256(cache / (Path(name).name + ".checked")) for name in sources
               if (cache / (Path(name).name + ".checked")).is_file()}
    previous_identity = dict(previous.get("identity") or {})
    previous_directory = previous_identity.pop("verification_directory", None)
    current_identity = {key: value for key, value in identity.items()
                        if key != "verification_directory"}
    if previous_identity != current_identity or previous.get("checked") != checked or len(checked) != len(sources):
        print(f"Verifying {len(sources)} checker dependencies", flush=True)
        start = time.perf_counter()
        wrapper = cache / "arena-verify-fstar"
        wrapper.write_text("#!/bin/sh\nexec " + shlex.join([str(args.fstar), "--z3rlimit_factor", "16"]) + ' "$@"\n')
        wrapper.chmod(0o700)
        command([sys.executable, ROOT / "fstar" / "tools" / "verify_checker.py",
                 "--fstar", wrapper, "--cache-dir", cache, "--smt", args.smt,
                 "--z3version", match.group(1), "--jobs", args.jobs,
                 "--directory", verification_directory, *sources],
                log=output / "dependency-verification.log")
        if any(sha256(ROOT / "fstar" / name) != hashes["fstar/" + name] for name in sources):
            raise ValueError("Production proof sources changed during verification; no stamp written")
        previous = dict(identity=identity, seconds=time.perf_counter() - start,
                        checked={name: sha256(cache / (Path(name).name + ".checked")) for name in sources})
        stamp.write_text(json.dumps(previous, indent=2) + "\n")
    elif previous_directory != str(verification_directory):
        previous = dict(previous, identity=identity,
                        retained_verification_directory=previous_directory)
        stamp.write_text(json.dumps(previous, indent=2) + "\n")
    return dict(dependencies_sha256=hashes, fstar=identity["fstar"], smt=version,
                z3rlimit_factor=16, dependency_verification_seconds=previous["seconds"]), match.group(1)


def load_replay(output, data):
    import ctypes
    path = output / "replay.so"
    if sha256(path) != data["replay_sha256"]:
        raise ValueError("Replay library changed; rerun pulse")
    replay = ctypes.CDLL(str(path))
    initialize = replay.custard_init_globals
    initialize.argtypes = []
    initialize.restype = None
    initialize()
    run = replay.ArenaCases_run
    run.argtypes = [ctypes.c_uint32]
    run.restype = ctypes.c_uint32
    return run


def verify_fixtures(common, checks, output, jobs):
    checks = {source.name: (source, log, options) for source, log, options in checks}
    scan = [common[0]]
    for index, option in enumerate(common):
        if option == "--include":
            scan.extend(common[index:index + 2])
    dependencies = command([*scan, "--dep", "full", *(item[0] for item in checks.values())],
                           log=output / "fixture-dependencies.log")

    def name(token):
        return Path(token.strip().replace("\\ ", " ").replace("\\", "/")).name.removesuffix(".checked")

    graph = {}
    fixture_sources = {path.name for path in HERE.glob("*.fst")}
    unselected = set()
    for line in dependencies.replace("\\\n", " ").splitlines():
        target, separator, edges = line.partition(".checked:")
        if separator and name(target) in checks:
            parents = {name(token) for token in re.findall(r"(?:\\.|[^\s])+", edges)
                       if token.endswith(".checked")}
            unselected.update((parents & fixture_sources) - checks.keys())
            graph[name(target)] = parents & checks.keys()
    if checks.keys() != graph.keys():
        raise RuntimeError("Missing fixture dependency rules: " + ", ".join(sorted(checks.keys() - graph.keys())))
    if unselected:
        raise RuntimeError("Unselected fixture dependencies: " + ", ".join(sorted(unselected)))
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    print(f"Verifying {len(checks)} fixture modules with up to {jobs} workers", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        running = {}
        while sorter.is_active():
            for source in sorter.get_ready():
                path, log, options = checks[source]
                running[workers.submit(command, [*common, *options, path], log=output / log)] = source
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                future.result()
                sorter.done(running.pop(future))


def pulse(args):
    if sys.platform != "linux":
        raise RuntimeError("Run the pulse phase in Linux/WSL with the native phase's --output directory")
    output = args.output.resolve()
    data = json.loads((output / "extracted.json").read_text(encoding="utf-8"))
    validate_sources(data)
    family = getattr(args, "acceptance_family", None)
    scoped = family is not None
    replay_cases = [*data["cases"], *data.get("native_variants", [])]
    if data.get("native_variants") and family not in {
        "floating-point-integer", "algebraic-fp-primitives", "array-function",
        "arithmetic-transcendental"
    }:
        raise ValueError("Native variants require their explicit acceptance family")
    indices = [item.get("replay_index", item["row"]) for item in replay_cases]
    if len(set(indices)) != len(indices) or any(
        item["replay_index"] in CONTROLS for item in data.get("native_variants", [])
    ):
        raise ValueError("Native replay indices must be unique and separate from controls")
    if scoped and any(item["row"] not in ACCEPTANCE_ROWS[family] for item in replay_cases):
        raise ValueError(f"{family} scoped replay contains a different theory")
    (output / "results.json").unlink(missing_ok=True)
    provenance, z3version = prepare(args)
    import checker_scope
    successful = [item for item in replay_cases if item["status"] in REPLAYABLE]
    generated = output / "generated"
    generated.mkdir(exist_ok=True)
    source = generated / "ArenaCases.fst"
    text = ["module ArenaCases", "#lang-pulse", "open Pulse.Lib.Pervasives",
            "open Z3.Ast.Syntax", "open Z3.Proof.Semantics", "module I = FStar.UInt32"]
    def fixture_source(item):
        for suffix in item["artifacts_sha256"]:
            validate_artifact(output, item, suffix)
        return validate_artifact(output, item, ".fst.inc").read_text(encoding="utf-8")

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        text.extend(workers.map(fixture_source, successful))
    controls_module = {"finite-set": "ArenaFiniteSetTests",
                       "floating-point-integer": "ArenaFloatingIntegerTests",
                       "algebraic-fp-primitives": "ArenaPrimitiveTests",
                       "arithmetic-nary-division": "ArenaNaryDivisionTests",
                       "arithmetic-transcendental": "ArenaTranscendentalTests",
                       "arithmetic-complex": "ArenaComplexTests",
                       "arithmetic-real-power": "ArenaRealPowerTests",
                       "arithmetic-indexed": "ArenaIndexedIntegerTests",
                       "arithmetic-power": "ArenaIntegerPowerProductTests",
                       "finite-field": "ArenaFiniteFieldTests",
                       "pseudo-boolean": "ArenaPbTests",
                       "datatype": "ArenaDatatypeTests",
                       "bit-vector": "ArenaBvAcceptanceTests",
                       "array": "ArenaArrayTests",
                       "array-function": "ArenaArrayFunctionTests",
                       "typed-value": "ArenaValueTests",
                       "indexed-legacy": "ArenaIndexedLegacyTests",
                       "legacy-smod": "ArenaIndexedLegacyTests",
                       "bv-subtraction": "ArenaBvLinearTests",
                       "bv-nand-nor": "ArenaControls",
                       "binder": "ArenaBinderTests",
                       "floating-point": "ArenaFloatingPointTests",
                       "character": "ArenaCharacterTests",
                       "regex-algebra": "ArenaRegexAlgebraTests",
                       "regex-structural": "ArenaRegexStructuralTests",
                       "regex-ground": "ArenaRegexGroundTests",
                       "regex-language": "ArenaRegexLanguageTests",
                       "regex-interval-word": "ArenaRegexIntervalWordTests",
                       "regex-loop-algebra": "ArenaRegexLoopAlgebraTests",
                       "sequence-equality": "ArenaSequenceEqualityTests",
                       "sequence-replacement": "ArenaSequenceReplacementTests",
                       "sequence-replacement-length": "ArenaControls",
                       "sequence-suffix-access": "ArenaControls",
                       "sequence-search-extended": "ArenaSequenceSearchExtendedTests",
                       "sequence-numeric": "ArenaSequenceNumericTests",
                       "sequence-replace-all": "ArenaSequenceReplaceAllTests",
                       "sequence-higher-algebra": "ArenaSequenceHigherAlgebraTests",
                       "regex-replace-preimage": "ArenaRegexReplacePreimageTests",
                       "pseudo-Boolean": "ArenaPseudoBooleanTests"}.get(family, "ArenaControls")
    header = ["  requires emp", "  returns result:I.t", "  ensures emp", "{"]
    ordered = sorted(successful, key=lambda item: item.get("replay_index", item["row"]))
    groups = [ordered[start:start + 64] for start in range(0, len(ordered), 64)]
    for number, group in enumerate(groups):
        text += [f"fn run_group_{number} (index:I.t)", *header, "  match I.v index {"]
        for item in group:
            contextual = "fixture_model_values:true" in item.get("options", "").split()
            entry = "ArenaContextReplay.check" if contextual else "ArenaReplay.check"
            legacy = "hi_div0:false" in item.get("options", "").split()
            if legacy:
                if contextual:
                    raise ValueError("Legacy BV and finite-model semantic profiles cannot be combined")
                entry = "ArenaLegacyBvReplay.check"
                item["semantic_context"] = {
                    "kind": "native-bv-legacy-div0-eight-bit",
                    "width": 8,
                    "zero_functions": "arbitrary-value-indexed",
                    "contract": "Z3.Bv.LegacyDiv0.model",
                }
            if contextual:
                item["semantic_context"] = {
                    "kind": "checked-finite-native-model-values",
                    "max_points": 16,
                    "contract": "Z3.Semantics.FiniteContext.admissible",
                }
            text += [f"    {item.get('replay_index', item['row'])} -> {{", f"      let p, a, b = fixture_{item['id']} ();",
                     f"      {entry} p a b", "    }"]
        text += [f"    _ -> {{ {controls_module}.run index }}", "  }", "}"]
    text += ["fn run (index:I.t)", *header]
    for number, group in enumerate(groups):
        text += [f"  {'if' if number == 0 else '} else if'} (I.v index <= {group[-1].get('replay_index', group[-1]['row'])}) {{",
                 f"    run_group_{number} index"]
    text += ([f"  }} else {{ {controls_module}.run index }}"] if groups
             else [f"  {controls_module}.run index"])
    text += ["}"]
    source.write_text("\n".join(text) + "\n", encoding="utf-8")
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    common = [args.fstar, "--message_format", "human", "--warn_error", "@1..999",
              "--z3rlimit_factor", "16",
              "--cache_checked_modules", "--cache_dir", cache, "--include", cache,
              *checker_scope.include_arguments(cache / "arena-production-sources"),
              "--include", HERE, "--include", generated,
              "--smt", args.smt, "--z3version", z3version]
    start = time.perf_counter()
    checks = [
        (HERE / "ArenaReplay.fst", "pulse-verification.log", []),
        (HERE / "ArenaContextReplay.fst", "context-replay-verification.log", []),
        (HERE / "ArenaLegacyBvReplay.fst", "legacy-bv-replay-verification.log", []),
        (HERE / "ArenaIndexedLegacyTests.fst", "indexed-legacy-verification.log", []),
        (HERE / "ArenaModelValueTests.fst", "model-value-verification.log", []),
        (HERE / "ArenaValueTests.fst", "typed-value-verification.log", []),
        (HERE / "ArenaArrayPrimitiveTests.fst", "array-primitive-verification.log", []),
        (HERE / "ArenaArrayBooleanTests.fst", "array-boolean-verification.log", []),
        (HERE / "ArenaArrayFunctionTests.fst", "array-function-verification.log", []),
        (HERE / "ArenaBoundedBinderTests.fst", "bounded-binder-verification.log", []),
        (HERE / "ArenaFloatingPointTests.fst", "floating-point-verification.log", []),
        (HERE / "ArenaPrimitiveTests.fst", "algebraic-fp-primitives-verification.log", []),
        (HERE / "ArenaFloatingIntegerTests.fst", "floating-point-integer-verification.log", []),
        (HERE / "ArenaCharacterTests.fst", "character-verification.log", []),
        (HERE / "ArenaBinderTests.fst", "binder-verification.log", []),
        (HERE / "ArenaArrayTests.fst", "array-verification.log", []),
        (HERE / "ArenaPbTests.fst", "pb-verification.log", []),
        (HERE / "ArenaPseudoBooleanTests.fst", "pb-exhaustive-verification.log", []),
        (HERE / "ArenaDatatypeTests.fst", "datatype-verification.log", []),
        (HERE / "ArenaBasicTests.fst", "basic-verification.log", []),
        (HERE / "ArenaSeqTests.fst", "seq-verification.log", []),
        (HERE / "ArenaSequenceTests.fst", "sequence-verification.log", []),
        (HERE / "ArenaSequenceAlgebraTests.fst", "sequence-algebra-verification.log", []),
        (HERE / "ArenaSequenceScalarTests.fst", "sequence-scalar-verification.log", []),
        (HERE / "ArenaSequencePredicateTests.fst", "sequence-predicate-verification.log", []),
        (HERE / "ArenaSequenceTraversalTests.fst", "sequence-traversal-verification.log", []),
        (HERE / "ArenaSequenceWindowTests.fst", "sequence-window-verification.log", []),
        (HERE / "ArenaSequenceGroundTests.fst", "sequence-ground-verification.log", []),
        (HERE / "ArenaSequenceSearchTests.fst", "sequence-search-verification.log", []),
        (HERE / "ArenaSequenceGroundPredicateTests.fst", "sequence-ground-predicate-verification.log", []),
        (HERE / "ArenaSequenceElementTests.fst", "sequence-element-verification.log", []),
        (HERE / "ArenaSequenceCharacterTests.fst", "sequence-character-verification.log", []),
        (HERE / "ArenaSequenceBoundaryTests.fst", "sequence-boundary-verification.log", []),
        (HERE / "ArenaSequenceHigherOrderTests.fst", "sequence-higher-order-verification.log", []),
        (HERE / "ArenaRegexReverseTests.fst", "regex-reverse-verification.log", []),
        (HERE / "ArenaRegexLoopTests.fst", "regex-loop-verification.log", []),
        (HERE / "ArenaRegexClosureTests.fst", "regex-closure-verification.log", []),
        (HERE / "ArenaRegexAlgebraTests.fst", "regex-algebra-verification.log", []),
        (HERE / "ArenaRegexStructuralTests.fst", "regex-structural-verification.log", []),
        (HERE / "ArenaRegexGroundTests.fst", "regex-ground-verification.log", []),
        (HERE / "ArenaRegexLanguageTests.fst", "regex-language-verification.log", []),
        (HERE / "ArenaRegexIntervalWordTests.fst", "regex-interval-word-verification.log", []),
        (HERE / "ArenaRegexLoopAlgebraTests.fst", "regex-loop-algebra-verification.log", []),
        (HERE / "ArenaSequenceEqualityTests.fst", "sequence-equality-verification.log", []),
        (HERE / "ArenaSequenceReplacementTests.fst", "sequence-replacement-verification.log", []),
        (HERE / "ArenaSequenceSearchExtendedTests.fst", "sequence-search-extended-verification.log", []),
        (HERE / "ArenaSequenceNumericTests.fst", "sequence-numeric-verification.log", []),
        (HERE / "ArenaSequenceReplaceAllTests.fst", "sequence-replace-all-verification.log", []),
        (HERE / "ArenaSequenceHigherAlgebraTests.fst", "sequence-higher-algebra-verification.log", []),
        (HERE / "ArenaRegexMembershipTests.fst", "regex-membership-verification.log", []),
        (HERE / "ArenaRegexMembershipStructureTests.fst", "regex-membership-structure-verification.log", []),
        (HERE / "ArenaRegexRangeEmptinessTests.fst", "regex-range-emptiness-verification.log", []),
        (HERE / "ArenaRegexRepetitionTests.fst", "regex-repetition-verification.log", []),
        (HERE / "ArenaRegexSingletonClassTests.fst", "regex-singleton-class-verification.log", []),
        (HERE / "ArenaSeqWordTests.fst", "sequence-word-verification.log", []),
        (HERE / "ArenaSeqReplacementTests.fst", "sequence-replacement-verification.log", []),
        (HERE / "ArenaSeqDecimalTests.fst", "sequence-decimal-verification.log", []),
        (HERE / "ArenaFiniteFieldTermTests.fst", "finite-field-term-verification.log", []),
        (ROOT / "fstar" / "theories" / "arith" / "integer" /
         "Z3.Arith.Integer.RewriteDivisionTests.fst", "division-verification.log", []),
        (ROOT / "fstar" / "theories" / "arith" / "integer" /
         "Z3.Arith.Integer.RewriteModularTests.fst", "modular-verification.log", []),
        (ROOT / "fstar" / "theories" / "arith" / "integer" /
         "Z3.Arith.Integer.RewriteQuotientTests.fst", "quotient-math-verification.log", []),
        (HERE / "ArenaArithTests.fst", "arith-verification.log", ["--use_nbe", "true"]),
        (HERE / "ArenaQuotientTests.fst", "quotient-verification.log", ["--use_nbe", "true"]),
        (HERE / "ArenaBvEqualityTests.fst", "bv-equality-verification.log", []),
        (HERE / "ArenaBvUnsignedSplitTests.fst", "bv-unsigned-split-verification.log", []),
        (HERE / "ArenaBvPowerOfTwoTests.fst", "bv-power-verification.log", []),
        (HERE / "ArenaBvBlockArithmeticTests.fst", "bv-block-verification.log", []),
        (HERE / "ArenaBvSelfShiftTests.fst", "bv-self-shift-verification.log", []),
        (HERE / "ArenaBvPowerContextTests.fst", "bv-power-context-verification.log", []),
        (HERE / "ArenaBvShiftProductTests.fst", "bv-shift-product-verification.log", []),
        (HERE / "ArenaBvShiftComposeTests.fst", "bv-shift-compose-verification.log", []),
        (HERE / "ArenaBvOffsetOrderTests.fst", "bv-offset-order-verification.log", []),
        (HERE / "ArenaBvConversionTests.fst", "bv-conversion-verification.log", []),
        (HERE / "ArenaBvOverflowTests.fst", "bv-overflow-verification.log", []),
        (HERE / "ArenaBvDivisionTests.fst", "bv-division-distribution-verification.log", []),
        (HERE / "ArenaBvGapTests.fst", "bv-standard-gaps-verification.log", []),
        (HERE / "ArenaBvAcceptanceTests.fst", "bv-acceptance-verification.log", []),
        (HERE / "ArenaBvBuilders.fst", "bv-builders-verification.log", []),
        (HERE / "ArenaBvLinearTests.fst", "bv-linear-verification.log", ["--use_nbe", "true"]),
        (HERE / "ArenaBvBitwiseTests.fst", "bv-bitwise-verification.log", ["--use_nbe", "true"]),
        (HERE / "ArenaBvSliceTests.fst", "bv-slice-verification.log", ["--use_nbe", "true"]),
        (HERE / "ArenaControls.fst", "control-verification.log", []),
        (source, "fixture-verification.log", []),
    ]
    if scoped and controls_module != "ArenaControls":
        checks = [
            (HERE / "ArenaReplay.fst", "pulse-verification.log", []),
            (HERE / "ArenaContextReplay.fst", "context-replay-verification.log", []),
            (HERE / (controls_module + ".fst"), family + "-verification.log", []),
            (source, "fixture-verification.log", []),
        ]
        if family == "typed-value":
            checks.insert(2, (HERE / "ArenaModelValueTests.fst", "model-value-verification.log", []))
        if family in {"algebraic-fp-primitives", "floating-point-integer"}:
            checks.insert(2, (HERE / "ArenaFloatingPointTests.fst", "floating-point-verification.log", []))
        if family == "floating-point-integer":
            checks.insert(3, (HERE / "ArenaPrimitiveTests.fst", "algebraic-fp-primitives-verification.log", []))
        if family == "array":
            checks.insert(1, (HERE / "ArenaArrayPrimitiveTests.fst",
                              "array-primitive-verification.log", []))
            checks.insert(2, (HERE / "ArenaArrayBooleanTests.fst",
                              "array-boolean-verification.log", []))
        if family == "bv-subtraction":
            checks.insert(1, (HERE / "ArenaBvBuilders.fst", "bv-builders-verification.log", []))
            checks = [(path, log, ["--use_nbe", "true"] if path.name == "ArenaBvLinearTests.fst" else options)
                      for path, log, options in checks]
        if family == "pseudo-Boolean":
            checks.insert(1, (HERE / "ArenaPbTests.fst", "pb-verification.log", []))
        if family == "binder":
            checks.insert(1, (HERE / "ArenaBoundedBinderTests.fst",
                              "bounded-binder-verification.log", []))
        if family == "bit-vector":
            checks[1:1] = [
                (HERE / "ArenaBvConversionTests.fst", "bv-conversion-verification.log", []),
                (HERE / "ArenaBvDivisionTests.fst", "bv-division-distribution-verification.log", []),
                (HERE / "ArenaBvGapTests.fst", "bv-standard-gaps-verification.log", []),
            ]
        if family in {"sequence-equality", "sequence-replacement", "sequence-search-extended", "sequence-numeric",
                      "sequence-replace-all", "sequence-higher-algebra", "regex-replace-preimage"}:
            checks.insert(1, (HERE / "ArenaSequenceAlgebraTests.fst",
                              "sequence-algebra-verification.log", []))
        if family in {"sequence-replacement", "sequence-search-extended", "sequence-numeric", "sequence-replace-all", "sequence-higher-algebra", "regex-replace-preimage"}:
            checks.insert(2, (HERE / "ArenaSequenceEqualityTests.fst",
                              "sequence-equality-verification.log", []))
        if family in {"sequence-search-extended", "sequence-numeric", "sequence-replace-all", "sequence-higher-algebra", "regex-replace-preimage"}:
            checks.insert(3, (HERE / "ArenaSequenceReplacementTests.fst",
                              "sequence-replacement-verification.log", []))
            checks.insert(4, (HERE / "ArenaSequenceSearchTests.fst",
                              "sequence-search-verification.log", []))
        if family in {"sequence-numeric", "sequence-replace-all", "sequence-higher-algebra", "regex-replace-preimage"}:
            checks.insert(5, (HERE / "ArenaSequenceSearchExtendedTests.fst",
                              "sequence-search-extended-verification.log", []))
        if family in {"sequence-replace-all", "sequence-higher-algebra", "regex-replace-preimage"}:
            checks.insert(6, (HERE / "ArenaSequenceNumericTests.fst",
                              "sequence-numeric-verification.log", []))
        if family in {"sequence-higher-algebra", "regex-replace-preimage"}:
            checks.insert(7, (HERE / "ArenaSequenceReplaceAllTests.fst",
                              "sequence-replace-all-verification.log", []))
        if family == "regex-replace-preimage":
            checks.insert(8, (HERE / "ArenaSequenceHigherAlgebraTests.fst",
                              "sequence-higher-algebra-verification.log", []))
        if family in {"regex-algebra", "regex-structural", "regex-ground", "regex-language",
                      "regex-interval-word", "regex-loop-algebra"}:
            checks[1:1] = [
                (HERE / "ArenaSeqTests.fst", "regex-base-verification.log", []),
                (HERE / "ArenaRegexReverseTests.fst", "regex-reverse-verification.log", []),
                (HERE / "ArenaRegexLoopTests.fst", "regex-loop-verification.log", []),
                (HERE / "ArenaRegexClosureTests.fst", "regex-closure-verification.log", []),
                (HERE / "ArenaRegexMembershipTests.fst", "regex-membership-verification.log", []),
            ]
            if family in {"regex-structural", "regex-ground", "regex-language", "regex-interval-word",
                          "regex-loop-algebra"}:
                checks.insert(1, (HERE / "ArenaRegexAlgebraTests.fst",
                                  "regex-algebra-verification.log", []))
            if family in {"regex-ground", "regex-language", "regex-interval-word", "regex-loop-algebra"}:
                checks.insert(1, (HERE / "ArenaRegexStructuralTests.fst",
                                  "regex-structural-verification.log", []))
            if family in {"regex-language", "regex-interval-word", "regex-loop-algebra"}:
                checks.insert(1, (HERE / "ArenaRegexGroundTests.fst",
                                  "regex-ground-verification.log", []))
            if family in {"regex-interval-word", "regex-loop-algebra"}:
                checks.insert(1, (HERE / "ArenaRegexLanguageTests.fst",
                                  "regex-language-verification.log", []))
            if family == "regex-loop-algebra":
                checks.insert(1, (HERE / "ArenaRegexIntervalWordTests.fst",
                                  "regex-interval-word-verification.log", []))
    if scoped and any("hi_div0:false" in item.get("options", "").split() for item in successful):
        checks.insert(1, (HERE / "ArenaLegacyBvReplay.fst", "legacy-bv-replay-verification.log", []))
    verify_fixtures(common, checks, output, args.jobs)
    verification_seconds = time.perf_counter() - start
    command(common + ["--codegen", "Cherry", "--custard_entry", "ArenaCases.run",
                      "--odir", generated, "-o", generated / "ArenaCases.c", source],
            log=output / "extraction.log")
    library = Path(command([args.fstar, "--locate_lib"]).strip()) / "ulib/c"
    compiler_flags = ["-std=c11", f"-O{getattr(args, 'c_opt', 1)}", "-foptimize-sibling-calls",
                      "-fPIC", "-shared", "-DCHERRY_DEBUG"]
    command([args.cc, *compiler_flags,
             "-I", library, "-I", generated, generated / "ArenaCases.c", library / "cherry.c",
             "-lm", "-o", output / "replay.so"], log=output / "compile.log")
    data.update(replay_sha256=sha256(output / "replay.so"))
    run = load_replay(output, data)
    controls = []
    controls_for_family = {"finite-set": FINITE_SET_CONTROLS,
                           "floating-point-integer": FP_INTEGER_CONTROLS,
                           "algebraic-fp-primitives": FP_ZERO_FMA_CONTROLS,
                           "arithmetic-nary-division": ARITHMETIC_NARY_DIVISION_CONTROLS,
                           "arithmetic-transcendental": ARITHMETIC_TRANSCENDENTAL_CONTROLS,
                           "arithmetic-complex": ARITHMETIC_COMPLEX_CONTROLS,
                           "arithmetic-real-power": ARITHMETIC_REAL_POWER_CONTROLS,
                           "arithmetic-indexed": ARITHMETIC_INDEXED_CONTROLS,
                           "arithmetic-power": ARITHMETIC_POWER_CONTROLS,
                           "finite-field": FINITE_FIELD_CONTROLS,
                           "pseudo-boolean": PB_CONTROLS,
                           "datatype": DATATYPE_CONTROLS,
                           "binder": BINDER_CONTROLS,
                           "floating-point": FLOATING_POINT_CONTROLS,
                           "character": CHARACTER_BOUNDARY_CONTROLS,
                           "regex-algebra": REGEX_ALGEBRA_CONTROLS,
                           "regex-structural": REGEX_STRUCTURAL_CONTROLS,
                           "regex-ground": REGEX_GROUND_CONTROLS,
                           "regex-language": REGEX_LANGUAGE_CONTROLS,
                           "regex-interval-word": REGEX_INTERVAL_WORD_CONTROLS,
                           "regex-loop-algebra": REGEX_BOUNDARY_CONTROLS,
                           "sequence-numeric": SEQUENCE_NUMERIC_CONTROLS,
                           "sequence-replace-all": SEQUENCE_REPLACE_ALL_CONTROLS,
                           "sequence-higher-algebra": SEQUENCE_HIGHER_ALGEBRA_CONTROLS,
                           "regex-replace-preimage": REGEX_REPLACE_PREIMAGE_CONTROLS,
                           "sequence-equality": SEQUENCE_EXPANSION_CONTROLS,
                           "sequence-replacement": SEQUENCE_BOUNDARY_REPLACEMENT_CONTROLS,
                           "sequence-replacement-length": SEQUENCE_REPLACEMENT_LENGTH_CONTROLS,
                           "sequence-suffix-access": SEQUENCE_SUFFIX_ACCESS_CONTROLS,
                           "sequence-search-extended": SEQUENCE_SEARCH_EXTENDED_CONTROLS,
                           "bit-vector": BITVECTOR_CONTROLS,
                           "array": ARRAY_CONTROLS,
                           "array-function": ARRAY_FUNCTION_CONTROLS,
                           "typed-value": TYPED_VALUE_CONTROLS,
                           "indexed-legacy": INDEXED_LEGACY_CONTROLS,
                           "legacy-smod": LEGACY_SMOD_CONTROLS,
                           "bv-subtraction": BV_SUBTRACTION_CONTROLS,
                           "bv-nand-nor": BV_NAND_NOR_CONTROLS,
                           "pseudo-Boolean": {**PSEUDO_BOOLEAN_CONTROLS, **PB_CONTROLS}}.get(family, CONTROLS)
    for index, (name, expected) in controls_for_family.items():
        result = run(index)
        controls.append(dict(index=index, name=name, result=result))
        if result != expected:
            raise RuntimeError(f"Replay control {name}: expected {expected}, got {result}")
    for item in successful:
        replay_index = item.get("replay_index", item["row"])
        pending = run(replay_index)
        samples = []
        for _ in range(args.repeat):
            start = time.perf_counter_ns()
            repeated = run(replay_index)
            samples.append((time.perf_counter_ns() - start) / 1e6)
            if repeated != pending:
                raise RuntimeError(f"Nondeterministic checker outcome for {item['id']}")
        item["pulse_ms"] = statistics.median(samples)
        item["pending"] = pending if pending < 4294967294 else None
        item["pulse"] = "ACCEPT" if pending == 0 else "PARTIAL" if pending < 4294967294 else "REJECT"
    data.update(provenance,
                compiler=command([args.cc, "--version"]).splitlines()[0],
                compiler_flags=compiler_flags,
                verification_seconds=verification_seconds, replay_sha256=sha256(output / "replay.so"),
                platform=platform.platform(), repeat=args.repeat, controls=controls,
                pulse_timestamp=datetime.now(timezone.utc).isoformat(),
                replay_source_sha256=sha256(source),
                timing="median of warmed calls; includes fixture construction, Pulse traversal, semantic leaf checks and ctypes overhead")
    if scoped:
        data["replay_scope"] = family
    validate_sources(data)
    (output / "results.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(dict(Counter(item.get("pulse", item["status"]) for item in data["cases"])))
    if any(item.get("pulse") == "REJECT" for item in successful):
        raise RuntimeError("Pulse rejected an extracted proof; see results.json")


def update_scoped(args):
    minimum_gains = getattr(args, "minimum_gains", 1)
    if minimum_gains < 1:
        raise ValueError("The minimum acceptance gain must be positive")
    data = json.loads((args.output / "results.json").read_text(encoding="utf-8"))
    validate_sources(data)
    if not args.round or not args.rows or data.get("replay_scope") != args.acceptance_family:
        raise ValueError("Scoped update requires a new round, explicit rows and matching acceptance family")
    if sha256(args.output / "replay.so") != data["replay_sha256"]:
        raise ValueError("Replay library changed; rerun pulse")
    selected = {item["row"]: item for item in data["cases"]}
    if set(selected) != args.rows:
        raise ValueError("Scoped replay must contain exactly the selected rows")
    if any(number not in ACCEPTANCE_ROWS[args.acceptance_family] for number in selected):
        raise ValueError("Scoped replay contains rows outside acceptance family")
    for item in selected.values():
        required = {".proof", ".fst.inc", ".source.smt2", ".actual.smt2", ".expected.smt2"}
        if not required <= item.get("artifacts_sha256", {}).keys():
            raise ValueError("Scoped replay lacks its native proof artifacts")
        for suffix in item["artifacts_sha256"]:
            validate_artifact(args.output, item, suffix)
    variants = data.get("native_variants", [])
    expected = (fp_integer_variants(load_fixtures()[0]) if args.acceptance_family == "floating-point-integer"
                else [variant for row in sorted(set(selected) & {1024, 1025})
                      for variant in fp_zero_fma_variants(load_fixtures()[0], row)]
                if args.acceptance_family == "algebraic-fp-primitives" and {1024, 1025} & selected.keys()
                else array_constant_variants(load_fixtures()[0])
                if args.acceptance_family == "array-function" and 580 in selected
                else tangent_guarded_variants(load_fixtures()[0]) +
                     negative_tangent_guarded_variants(load_fixtures()[0]) +
                     half_tangent_guarded_variants(load_fixtures()[0]) +
                     quarter_tangent_guarded_variants(load_fixtures()[0]) +
                     eighth_tangent_guarded_variants(load_fixtures()[0]) +
                     sixteenth_tangent_guarded_variants(load_fixtures()[0]) +
                     thirtysecond_tangent_guarded_variants(load_fixtures()[0]) +
                     sixtyfourth_tangent_guarded_variants(load_fixtures()[0]) +
                     hundredtwentyeighth_tangent_guarded_variants(load_fixtures()[0]) +
                     twohundredfiftysixth_tangent_guarded_variants(load_fixtures()[0]) +
                     fivehundredtwelfth_tangent_guarded_variants(load_fixtures()[0]) +
                     thousandtwentyfourth_tangent_guarded_variants(load_fixtures()[0]) +
                     twothousandfortyeighth_tangent_guarded_variants(load_fixtures()[0]) +
                     fourthousandninetysixth_tangent_guarded_variants(load_fixtures()[0]) +
                     eightthousandonehundredninetysecond_tangent_guarded_variants(load_fixtures()[0]) +
                     sixteenthousandthreehundredeightyfourth_tangent_guarded_variants(load_fixtures()[0]) +
                     thirtytwothousandsevenhundredsixtyeighth_tangent_guarded_variants(load_fixtures()[0]) +
                     sixtyfivethousandfivehundredthirtysixth_tangent_guarded_variants(load_fixtures()[0]) +
                     onehundredthirtyonethousandseventysecond_tangent_guarded_variants(load_fixtures()[0]) +
                     twohundredsixtytwothousandonehundredfortyfourth_tangent_guarded_variants(load_fixtures()[0]) +
                     fivehundredtwentyfourthousandtwohundredeightyeighth_tangent_guarded_variants(load_fixtures()[0]) +
                     onemillionfortyeightthousandfivehundredseventysixth_tangent_guarded_variants(load_fixtures()[0]) +
                     twomillionninetyseventhousandonehundredfiftysecond_tangent_guarded_variants(load_fixtures()[0]) +
                     fifth_tangent_guarded_variants(load_fixtures()[0]) +
                     twothirds_tangent_guarded_variants(load_fixtures()[0]) +
                     threequarters_tangent_guarded_variants(load_fixtures()[0]) +
                     fourfifths_tangent_guarded_variants(load_fixtures()[0]) +
                     fivesixths_tangent_guarded_variants(load_fixtures()[0]) +
                     sixsevenths_tangent_guarded_variants(load_fixtures()[0]) +
                     seveneighths_tangent_guarded_variants(load_fixtures()[0]) +
                     eightninths_tangent_guarded_variants(load_fixtures()[0]) +
                     ninetenths_tangent_guarded_variants(load_fixtures()[0]) +
                     tenelevenths_tangent_guarded_variants(load_fixtures()[0]) +
                     eleventwelfths_tangent_guarded_variants(load_fixtures()[0]) +
                     twelvethirteenths_tangent_guarded_variants(load_fixtures()[0]) +
                     thirteenfourteenths_tangent_guarded_variants(load_fixtures()[0]) +
                     fourteenfifteenths_tangent_guarded_variants(load_fixtures()[0])
                if args.acceptance_family == "arithmetic-transcendental" and 253 in selected else None)
    if variants or expected is not None:
        if expected is None:
            raise ValueError("Native variants require their explicit acceptance family")
        keys = ("id", "row", "replay_index", "source", "expected", "prelude")
        keys += (("value_position", "engine", "options", "exact")
                 if args.acceptance_family == "array-function"
                 else ("pi_offset", "engine", "options", "exact")
                 if args.acceptance_family == "arithmetic-transcendental" else ("rounding_mode",))
        if args.acceptance_family == "algebraic-fp-primitives":
            keys += ("zero_sign",)
        if len(variants) != len(expected) or any(
            any(item.get(k) != original[k] for k in keys) or
            item.get("status") != "PASS" or item.get("pulse") != "ACCEPT" or item.get("pending") != 0
            for item, original in zip(variants, expected)
        ):
            raise ValueError(f"All {len(expected)} distinct native mode variants must ACCEPT with zero pending")
        for item in variants:
            if not {".proof", ".fst.inc", ".source.smt2", ".actual.smt2", ".expected.smt2"} <= item.get("artifacts_sha256", {}).keys():
                raise ValueError("Native mode variant lacks its proof artifacts")
            for suffix in item["artifacts_sha256"]:
                validate_artifact(args.output, item, suffix)
    text = REPORT.read_text(encoding="utf-8")
    rows = matrix_rows(text)
    baseline = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
    retained = {item["row"]: item for item in baseline["cases"]}
    if set(retained) != {row["row"] for row in rows}:
        raise ValueError("Scoped update requires a complete retained snapshot")
    if any(row["rule"] != retained[row["row"]]["rule"] for row in rows):
        raise ValueError("Retained rule identities changed")
    if len(selected) < minimum_gains or any(
        item["rule"] != retained[number]["rule"] or
        retained[number].get("pulse", retained[number]["status"]) not in ("PARTIAL", "UNSUPPORTED") or
        item["status"] != "PASS" or item.get("pulse") != "ACCEPT" or item.get("pending") != 0
        for number, item in selected.items()
    ):
        raise ValueError(f"An acceptance milestone requires at least {minimum_gains} "
                         "genuine PARTIAL-to-ACCEPT or UNSUPPORTED-to-ACCEPT row conversions")
    omitted = {"prelude", "source", "expected", "options", "exact", "line",
               "legacy", "arena", "certified", "unit_test"}
    receipt = dict(data, cases=[{k: v for k, v in item.items() if k not in omitted}
                               for item in data["cases"]])
    mixed = dict(baseline, snapshot_kind="mixed-replay",
                 cases=[dict(item) for item in baseline["cases"]])
    mixed["scoped_replays"] = [*baseline.get("scoped_replays", []), dict(
        round=args.round, replay=receipt, minimum_gains=minimum_gains,
        retained_results_sha256=sha256(HERE / "results.json"),
        previous_cases=[retained[number] for number in sorted(selected)])]
    for item in mixed["cases"]:
        if item["row"] in selected:
            item.pop("reason", None)
            item.update({k: v for k, v in selected[item["row"]].items() if k not in omitted})
            item.update(pulse_timestamp=data["pulse_timestamp"], replay_scope=data["replay_scope"])
    history = certification_history(mixed, args.round, args.round_note, producer_rows=rows)
    history["rounds"][-1].update(
        timestamp=data["pulse_timestamp"], revision=data["revision"],
        replay_timestamp=baseline["pulse_timestamp"], replay_scope=data["replay_scope"],
        scoped_replay_rows=sorted(selected),
        minimum_gains=minimum_gains,
        scope_provenance_sha256=hashlib.sha256(json.dumps(receipt, sort_keys=True).encode()).hexdigest())
    lines = text.splitlines()
    for row in rows:
        if row["row"] in selected:
            fields = lines[row["line"]].split("|")
            fields[5] = " \u2713 "
            fields[6] = f" ACCEPT 0; {selected[row['row']]['pulse_ms']:.3f} "
            lines[row["line"]] = "|".join(fields)
    text = "\n".join(lines) + "\n"
    notes = ["<!-- arena-scoped-acceptance:start -->", "### Scoped proof-acceptance milestones", ""]
    for entry in mixed["scoped_replays"]:
        replay = entry["replay"]
        notes += [f"**`{entry['round']}`**: {len(replay['cases'])} native proof checks changed "
                  f"to ACCEPT 0 ({replay['replay_scope']}); replayed "
                  f"{replay['pulse_timestamp']}. All structural/root checks and semantic leaves "
                  "passed. Other rows and the dated full-campaign summary remain historical.", ""]
    notes += ["Finite-set replay carries structural element-sort identities and plugin-derived "
              "operator tags. Its semantic theorem assumes primitive element equality (including "
              "reflection of extensional equality for set-valued elements), extensional "
              "membership, Boolean connectors and subset meanings, not rewrite-law axioms. "
              "The native AST/proof transport and extraction/compiler remain trust boundaries. "
              "Changed inputs, roots, connectors, declaration tags, parameters and carrier sorts "
              "must not earn acceptance; shared pending leaves are counted by occurrence.", ""]
    notes += ["Extended finite-set replay supports Int ranges, size, unary Int-to-Int maps, "
              "Int-to-Bool filters and singleton equality, with 128 nodes per endpoint. "
              "Native range/size/map/filter tags come from checked finite-set declarations, "
              "not names. Its theorem interprets primitive integer arithmetic, array "
              "application, image/filter membership and finite-set cardinality. A fresh-insertion "
              "interval proof plus extensional membership establishes size; the range-length "
              "formula is not assumed. Images of intersection/difference, unsupported carriers "
              "and malformed functions remain pending.", ""]
    if any(entry["replay"]["replay_scope"] == "finite-field" for entry in mixed["scoped_replays"]):
        notes += ["Finite-field replay preserves structural prime moduli and plugin-derived "
                  "arithmetic/literal tags. The proved checker enumerates every valuation over "
                  "primes 2/3/5/7 for at most three independent opaque field atoms and 128 "
                  "expression nodes per endpoint; an independent coverage check rejects missing "
                  "atoms. Its theorem uses concrete modular add/multiply/negation, weighted "
                  "bitsum and field equality, not rewrite-law assumptions or fresh solver calls. "
                  "Larger signatures remain pending.", ""]
    if any(entry["replay"]["replay_scope"] == "bit-vector" for entry in mixed["scoped_replays"]):
        notes += ["Bit-vector scoped replay verifies the selected native DAGs with the same "
                  "structural/root checks as full replay and documented primitive BV model assumptions. "
                  "Bound-variable concat splits additionally use the current binder environment. "
                  "It includes the applicable BV positive and negative controls, "
                  "wrapping conversions, non-power-of-two rotation composition, incorrect binder scopes, "
                  "malformed advertised roots, disconnected transitivity and repeated pending "
                  "leaf occurrences. Other theories retain their dated measurements.", ""]
    if any(entry["replay"]["replay_scope"] == "array" for entry in mixed["scoped_replays"]):
        notes += ["The retained Int-array replay engines cover one Int index and Int elements, with exact "
                  "select/store/constant/equality/ITE declaration signatures and canonical "
                  "integer-literal distinctness. Its theorem interprets only primitive "
                  "functional reads, updates, constants, equality, ITE and integer values; "
                  "store commutation and shadow elimination are derived from proved array "
                  "laws. The checker has a combined 512-node budget and a 64-store shadow-search bound. Opaque "
                  "map/as-array operators, other carriers, malformed declarations and "
                  "unsupported signatures remain pending; structural/root checks are unchanged.", ""]
        notes += ["The additional primitive array engine checks one-dimensional Int-indexed, Int-valued arrays "
                  "with concrete primitive select/store/constant, Int equality, array extensional "
                  "equality, integer ITE, Boolean conjunction, same-base/index equal-store "
                  "and constant-store/default equality semantics. "
                  "Opaque terms have arbitrary interpretations; "
                  "no rewrite-law axiom or fresh satisfiability query is used. Strict declarations, "
                  "a combined 512-node budget and a 64-store shadow-search limit fail closed. "
                  "Other element/index sorts and broader array operations remain outside this engine. "
                  "Producer certification flags and unrelated replay measurements are preserved.", ""]
        notes += ["Boolean-array replay interprets authenticated native Boolean map/set declarations "
                  "pointwise over Int indices and Bool elements. Exhaustive truth-table soundness "
                  "covers every valuation of at most three opaque array atoms, with 128 combined "
                  "AST nodes; subset and array equality quantify over every Int index. Boolean "
                  "literal constants, NOT, AND, OR, union and difference have concrete primitive "
                  "meanings, not assumed rewrite laws or sampled indices. Opaque mapped functions, "
                  "other carriers and binder/default-array laws remain outside this engine.", ""]
    if any(entry["replay"]["replay_scope"] == "pseudo-boolean" for entry in mixed["scoped_replays"]):
        notes += ["Pseudo-Boolean replay interprets genuine integer threshold/coefficient "
                  "parameters and cardinalities, with exact declarations and Boolean signatures. "
                  "A proved Shannon compiler reduces weighted sums to the existing exhaustive "
                  "Boolean truth-table checker, not a fresh solver query. Scope is closed "
                  "Boolean formulas with at most three atoms, four arguments per weighted "
                  "constraint, depth four and 64 combined AST nodes. Nonintegral native "
                  "parameters and larger signatures remain pending.", ""]
    if any(entry["replay"]["replay_scope"] == "pseudo-Boolean" for entry in mixed["scoped_replays"]):
        notes += ["Pseudo-Boolean replay carries plugin-derived inequality/equality tags and exact "
                  "integer bounds and coefficients, including implicit unit cardinality weights. "
                  "The checker proves equality of signed mathematical sum predicates for every "
                  "valuation of at most three Boolean atoms, independently checks atom coverage, "
                  "and preserves native proof-DAG structural/root checks. Each endpoint has at most "
                  "128 nodes, each constraint at most eight terms, and coefficients/bounds have "
                  "magnitude at most 128. Unsupported signatures, nonintegral transport and malformed "
                  "parameters remain pending. This is exhaustive semantics, not sampled PB predicates, "
                  "rewrite-law axioms or fresh SMT solving.", ""]
    if any(entry["replay"]["replay_scope"] == "array-function" for entry in mixed["scoped_replays"]):
        notes += ["Int-array/function replay authenticates unary/binary uninterpreted Int-function "
                  "declaration identities and signatures in maps, as-array and scalar calls. "
                  "A proved symbolic pointwise normalizer interprets reads, stores, constants, "
                  "Int lambdas and universal scalar equalities over every Int index, not samples. "
                  "Opaque terms must be closed; source occurrences, conditional distribution and "
                  "normal-form output are bounded independently. Other index carriers and broader "
                  "function signatures remain outside this scope.", ""]
    if any(entry["replay"]["replay_scope"] == "binder" for entry in mixed["scoped_replays"]):
        notes += ["Binder replay reuses typed capture-avoiding substitution and quantifier semantics "
                  "for unused declarations, Int-to-Bool lambda beta, flattening, binary distribution, "
                  "Boolean-bound absorption and acyclic DER substitutions. Int and uninterpreted "
                  "carriers retain universal/existential semantics, never finite sampling. Native "
                  "declaration identities, scope/sort checks, bounded normalization and independent "
                  "source/output guards remain enforced. Unsupported or cyclic witnesses remain pending.", ""]
    if any(entry["replay"]["replay_scope"] == "datatype" for entry in mixed["scoped_replays"]):
        notes += ["Datatype replay carries native sort/constructor identity, complete bounded "
                  "constructor shapes and checked recognizer/accessor/update associations. "
                  "The checker proves normalization over concrete tagged products with ordinary "
                  "recognition, field projection, guarded updates and structural equality. "
                  "It supports one or two constructors with at most two Int fields each and "
                  "64 combined AST nodes, in closed scope. Wrong-constructor accessors retain "
                  "an arbitrary primitive fallback; no unconditional accessor/update law, "
                  "producer-certification assumption or fresh solver query is used.", ""]
    notes += ["<!-- arena-scoped-acceptance:end -->"]
    text = replace_report_block(text, "arena-scoped-acceptance", "\n".join(notes))
    REPORT.write_text(text, encoding="utf-8")
    (HERE / "results.json").write_text(json.dumps(mixed, indent=2) + "\n", encoding="utf-8")
    write_certification_history(history)
    refresh_dashboard()


def update(args):
    data = json.loads((args.output / "results.json").read_text(encoding="utf-8"))
    validate_sources(data)
    text = REPORT.read_text(encoding="utf-8")
    rows = matrix_rows(text)
    results = {item["row"]: item for item in data["cases"]}
    if not rows or set(results) != {item["row"] for item in rows}:
        raise ValueError("Only a complete matrix run can update the report")
    history = certification_history(data, args.round, args.round_note, producer_rows=rows)
    if history["rounds"][-1]["timestamp"] != data["pulse_timestamp"]:
        raise ValueError("A fresh replay requires a new --round name to retain its measurement timestamp")
    lines = text.splitlines()
    for row in rows:
        result = results[row["row"]]
        if result["rule"] != row["rule"]:
            raise ValueError(f"Rule identity changed for {result['id']}")
        if "pulse" in result:
            statistic = f"{result['pulse']} {result['pending']}; {result['pulse_ms']:.3f}"
            if result["status"] != "PASS":
                statistic = result["status"] + " / " + statistic
        else:
            statistic = "NATIVE ERROR" if result["status"] == "ERROR" else "UNAVAILABLE"
        original_fields = lines[row["line"]].strip().strip("|").split("|")
        fields = original_fields[:5]
        if result["status"] == "PASS" and result.get("pulse") == "ACCEPT":
            fields[4] = " \u2713 "
        external = "|".join(original_fields[6:]) + "|" if len(original_fields) >= 10 else ""
        lines[row["line"]] = "|" + "|".join(fields) + f"| {statistic} |" + external
    first = lines.index("<!-- arena-rule-matrix:start -->") if "<!-- arena-rule-matrix:start -->" in lines else 0
    for i in range(first, rows[-1]["line"]):
        if lines[i].startswith("| Rule") and "Pulse replay" not in lines[i]:
            lines[i] += " Pulse replay (pending; ms) |"
            lines[i + 1] += "---:|"
    text = "\n".join(lines) + "\n"
    text = replace_report_block(text, "arena-unit-tests", measurement_report(data, history))
    text = text.replace("The matrix records existing proof fixtures, not a new verification run.",
                        "The matrix includes the measured native-proof replay campaign below; "
                        "historical fixture evidence is retained.")
    REPORT.write_text(text, encoding="utf-8")
    omitted = {"prelude", "source", "expected", "options", "exact", "line", "legacy", "arena", "certified", "unit_test"}
    snapshot = dict(data, cases=[{k: v for k, v in item.items() if k not in omitted} for item in data["cases"]])
    (HERE / "results.json").write_text(json.dumps(snapshot, indent=2) + "\n", encoding="utf-8")
    write_certification_history(history)
    refresh_dashboard()


def write_certification_history(history):
    (HERE / "certification_rounds.json").write_text(
        json.dumps(history, separators=(",", ":")) + "\n", encoding="utf-8")


def certification_history(data, name=None, note=None, history=None, producer_rows=None, producer_only=False):
    if history is None:
        history = json.loads((HERE / "certification_rounds.json").read_text(encoding="utf-8"))
    identity = hashlib.sha256(json.dumps(
        [item["rule"] for item in sorted(data["cases"], key=lambda item: item["row"])],
        separators=(",", ":")).encode()).hexdigest()
    if history["matrix_sha256"] != identity:
        raise ValueError("Certification history belongs to different matrix rule identities")
    checked = sorted(item["row"] for item in data["cases"]
                     if item["status"] == "PASS" and item.get("pulse") == "ACCEPT")
    bv = [item for item in data["cases"] if 287 <= item["row"] <= 548]
    arithmetic = [item for item in data["cases"] if 65 <= item["row"] <= 286]
    if producer_rows is None:
        producer_rows = matrix_rows(REPORT.read_text(encoding="utf-8"))
    current = dict(checked_rows=checked, bv_checked_rows=[n for n in checked if 287 <= n <= 548],
                   bv_partial=sum(item.get("pulse") == "PARTIAL" for item in bv),
                   bv_unavailable=sum("pulse" not in item for item in bv),
                   arithmetic_checked_rows=[n for n in checked if 65 <= n <= 286],
                   arithmetic_partial=sum(item.get("pulse") == "PARTIAL" for item in arithmetic),
                   arithmetic_unavailable=sum("pulse" not in item for item in arithmetic),
                   producer_certified_rows=sorted(row["row"] for row in producer_rows
                                                  if row["certified"] == "\u2713"),
                   producer_partial_rows=sorted(row["row"] for row in producer_rows
                                               if row["certified"] == "partial"),
                   producer_provenance_sha256=sha256(ROOT / "src" / "ast" / "arena" / "generated" / "Z3_Arena_Protocol.json"))
    previous = history["rounds"][-1]
    if producer_only and (not name or any(entry["round"] == name for entry in history["rounds"])):
        raise ValueError("A producer snapshot requires a new round name")
    if name and name != previous["round"]:
        if any(entry["round"] == name for entry in history["rounds"]):
            raise ValueError("A certification round name cannot be reused")
        current.update(round=name, timestamp=data["pulse_timestamp"], revision=data["revision"], note=note or "")
        if producer_only:
            current.update(timestamp=datetime.now(timezone.utc).isoformat(),
                           replay_timestamp=data["pulse_timestamp"],
                           revision=subprocess.check_output(
                               ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip())
        history = dict(history, rounds=[*history["rounds"], current])
    elif any(previous.get(key) != value for key, value in current.items()):
        raise ValueError("Changed certification coverage requires a new --round name")
    return history


def progress_report(history):
    def producer_count(rows, previous, bounds=None):
        if rows is None:
            return "\u2014"
        current = {n for n in rows if bounds is None or bounds[0] <= n <= bounds[1]}
        if previous is None:
            return f"{len(current)} (\u2014/\u2014)"
        old = {n for n in previous if bounds is None or bounds[0] <= n <= bounds[1]}
        return f"{len(current)} (+{len(current - old)}/-{len(old - current)})"

    lines = ["#### Certification progress by round", "",
             "Checked counts are matching native cases with zero pending semantic leaves. "
             "Newly checked cases and regressions are set differences against the preceding round, "
             "not net changes. Producer columns separately count matrix rows marked Certified, "
             "not distinct generated rules or native test instances; parentheses show newly certified/regressed rows. "
             "Partial producer columns separately count rows marked partial, whose documented subsets do not earn a full-schema tick. "
             "A dash means no recorded producer snapshot or preceding snapshot, not zero coverage. "
             "Exact row IDs, generated-producer provenance hashes and measurement timestamps are retained in "
             "`arena_unit_tests\\certification_rounds.json`.", "",
             "| Round | BV checked | Newly checked BV | Regressed BV | BV partial | All checked | Newly checked overall | Regressed overall | BV producer rows (new/regressed) | All producer rows (new/regressed) | BV partial producer rows (new/regressed) | All partial producer rows (new/regressed) |",
             "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    unknown = "\u2014"
    previous = None
    for entry in history["rounds"]:
        bv, all_checked = set(entry["bv_checked_rows"]), set(entry["checked_rows"])
        old_bv = set(previous["bv_checked_rows"]) if previous else bv
        old_all = set(previous["checked_rows"]) if previous else all_checked
        producers = entry.get("producer_certified_rows")
        old_producers = previous.get("producer_certified_rows") if previous else None
        partial_producers = entry.get("producer_partial_rows")
        old_partial_producers = previous.get("producer_partial_rows") if previous else None
        lines.append(f"| {entry['round']} | {len(bv)} | {len(bv - old_bv)} | {len(old_bv - bv)} | "
                     f"{entry['bv_partial']} | {len(all_checked)} | {len(all_checked - old_all)} | {len(old_all - all_checked)} | "
                     f"{producer_count(producers, old_producers, (287, 548))} | {producer_count(producers, old_producers)} | "
                     f"{producer_count(partial_producers, old_partial_producers, (287, 548))} | "
                     f"{producer_count(partial_producers, old_partial_producers)} |")
        previous = entry
    lines += ["", "##### Arithmetic certification by round", "",
              "Arithmetic counts cover matrix rows 65-286. Historical checked and producer counts "
              "are derived from their recorded row IDs; a dash for historical partial/unavailable counts "
              "means those per-theory outcomes were not retained. Newly checked/regressed values "
              "are set differences, not net changes. Producer certification remains independent "
              "of rewrite-leaf acceptance.", "",
              "| Round | Arithmetic checked | Newly checked | Regressed | Partial | Unavailable | Certified producer rows (new/regressed) | Partial producer rows (new/regressed) |",
              "|---|---:|---:|---:|---:|---:|---:|---:|"]
    previous = None
    for entry in history["rounds"]:
        checked = {n for n in entry["checked_rows"] if 65 <= n <= 286}
        old = {n for n in previous["checked_rows"] if 65 <= n <= 286} if previous else checked
        producers = entry.get("producer_certified_rows")
        old_producers = previous.get("producer_certified_rows") if previous else None
        partial = entry.get("producer_partial_rows")
        old_partial = previous.get("producer_partial_rows") if previous else None
        lines.append(f"| {entry['round']} | {len(checked)} | {len(checked - old)} | {len(old - checked)} | "
                     f"{entry.get('arithmetic_partial', unknown)} | "
                     f"{entry.get('arithmetic_unavailable', unknown)} | "
                     f"{producer_count(producers, old_producers, (65, 286))} | "
                     f"{producer_count(partial, old_partial, (65, 286))} |")
        previous = entry
    lines += ["", "**Latest round:** " + history["rounds"][-1]["note"], "",
              "The modular-linear engine follows the design of "
              "[sea-arena-lean's linear procedure](https://github.com/seahorn/sea-arena-lean/blob/main/ArenaReplay/V/Lin.lean): "
              "normalize ADD/SUB/NEG/NOT and constant-scaled products modulo `2^w`, collect coefficients, "
              "and check a zero difference. Nonlinear or unsupported terms remain distinct opaque atoms. "
              "The soundness theorem assumes primitive modular operator meanings and typed-value reflection, "
              "not the truth of accepted rewrite schemas. Existing word/slice checks remain available. "
              "These engines do not implement sea-arena-lean's full AC procedures or its "
              "[bit-blast/LRAT fallback](https://github.com/seahorn/sea-arena-lean/blob/main/ArenaReplay/V/Fallback.lean); "
              "remaining PARTIAL cases are not claimed certified.", ""]
    lines += ["`arena_unit_tests\\ArenaBvLinearTests.fst` verifies coefficient collection, cancellation, "
              "complement, distribution, and opaque nonlinear atoms at widths 1, 8, 65, and 256, "
              "plus wrong coefficients/atoms, malformed arity, and exhausted fuel. "
              "It also checks binary product commutativity, modular linear equalities, "
              "invertible-coefficient cancellation, unsigned endpoints and numeral comparisons, "
              "equality-guarded ITE identities, and total unsigned division/remainder identities. "
              "Coefficient cancellation checks a computed modular inverse; even coefficients "
              "cannot be canceled. Total division uses the explicit primitive `division_model`, "
              "not rewrite equations; internal partial-division operators remain opaque. "
              "The normal `pulse` command verifies these fixtures on every run.", "",
              "The signed engine (`theories/bv/Z3.Bv.Signed.fst`) checks SLT/SLE/SGT/SGE, "
              "signed bounds and endpoints, comparison reversal, and total signed DIV/REM/MOD "
              "using a primitive two's-complement model. Division preserves zero-divisor, "
              "MIN/-1 and width-one behavior; remainder follows the dividend and modulo the divisor. "
              "Signed concat order uses a proved signed-concat decomposition: common prefixes "
              "leave unsigned suffix comparisons, while common postfixes leave signed prefix comparisons. "
              "Zero-dividend remainder checks can join signed and unsigned operations only when "
              "both have the same present, proved normal form; two missing normal forms never match. "
              "Configured div0 functions and internal partial operators remain opaque. "
              "Fixtures cover one-bit components and widths 8, 65 and 256, wrong signedness, "
              "reversal and overflow results, malformed declarations, and corrected foundational "
              "ASHR/sign-extension semantics. Runtime regressions compare 768 signed numeral operations "
              "against native SMT-LIB simplification and reject a perturbed result for each.", "",
              "The semantic-bridge checks additionally cover symbolic-count shifts of zero, "
              "the sign-bit ITE for signed division by zero, and unsigned order with unequal "
              "numeral concat prefixes. Symbolic shifts use primitive bit-address semantics; "
              "nonzero operands remain opaque to this zero-input simplification. "
              "Addition hoisting preserves a shared addend across ITE branches, recurses only "
              "through interpreted additions, then uses the existing modular linear checker. "
              "These are proved transformations, not assumptions that native rewrite labels are sound. "
              "Positive/negative fixtures include widths 1, 8, 65 and 256, wrong sign bits, "
              "reversed branches and malformed shift declarations.", "",
              "BIT0/BIT1 have distinct native tags and strictly typed numeral meanings. "
              "BCOMP, REDOR and REDAND use primitive one-bit numeric meanings; their ITE "
              "expansions follow from Boolean equality and choice semantics. Boolean CARRY "
              "and XOR3 use primitive majority and parity meanings, with proved expansions "
              "into canonical Boolean operators. Native tags and width metadata are synchronized "
              "across the fixture exporter, F*/OCaml bridge and Cherry frontend. Positive and "
              "negative fixtures cover widths 1, 8, 65 and 256, reversed comparisons, wrong "
              "branches, malformed parameters/domains/ranges/arities and opaque name lookalikes.", "",
              "The generic `Z3.Proof.BasicRewrite` facility handles reflexive equality and "
              "constant-condition/equal-branch ITE identities at any result sort, alongside "
              "canonical n-ary DISTINCT using the existing recursive pairwise semantics, "
              "including true for zero or one operand. The checker proves false for more than "
              "two Boolean operands or more than `2^w` operands of width `w`. Its optional "
              "`finite_domain_size` recognizes Bool and supported BV sorts; unknown sorts, "
              "including datatype sorts without cardinality evidence, return None. A general "
              "bounded-integer pigeonhole proof removes one occupied value and compresses the "
              "remaining interval; it does not enumerate the domain or branch on the theory. "
              "Its primitive model requires a faithful bounded value encoding and pairwise "
              "DISTINCT semantics, so additional sort cardinalities require evidence for that "
              "encoding rather than a new rewrite axiom. Strict native "
              "declarations and uniform operand sorts are checked. Controls reject an incorrect "
              "target, exact/below-capacity cases, truncated wide capacities, malformed metadata, "
              "mixed sorts, unknown cardinalities and opaque lookalikes. "
              "`arena_unit_tests\\ArenaBasicTests.fst` verifies these cases during every pulse run.", "",
              "The word-equality engine (`theories/bv/Z3.Bv.Equality.fst`) reflects canonical "
              "BV equality into conjunctions of per-bit equalities and uses "
              "`Z3.Bool.Conjunction` to compare flattened, reordered and deduplicated conjuncts. "
              "It covers concat partitions, interleaved literal repacking and word-to-bit "
              "equality blasting without enumerating valuations. Soundness derives from "
              "existing primitive slice/Boolean meanings and quotient reconstruction, not "
              "rewrite axioms. Widths are bounded to 256, each input to 512 AST nodes, and "
              "each bit projection to depth 64. `ArenaBvEqualityTests.fst` verifies positive "
              "and negative partitions/targets, missing bits, wide words, malformed metadata "
              "and over-bound inputs on every pulse run.", "",
              "The unsigned-split engine (`Z3.Bv.UnsignedSplit`) checks the native "
              "zero-prefix/numeral ULE intermediate, preserving implication and unreduced "
              "low extracts. Its proof uses quotient/remainder bounds and the canonical "
              "primitive implication meaning, not a split-rewrite axiom. "
              "`Z3.Bv.PowerOfTwo` proves multiplication/division/remainder by powers of "
              "two through concat/extract arithmetic; `Z3.Bv.BlockArithmetic` proves "
              "carry-free addition of complementary zero-padded blocks. Both compose "
              "with the existing slice checker for bitwise targets, without new bitwise "
              "axioms. `Z3.Bv.SelfShift` proves logical right shift of a word by itself "
              "is zero, using numeric bit reconstruction and `n < 2^n`, without "
              "assigning that meaning to left or arithmetic shifts. "
              "Inputs retain the 512-node and 4096-bit primitive bounds. "
              "`Z3.Bv.PowerContext` transports power-of-two reductions through bitwise contexts. "
              "`Z3.Bv.ShiftArithmetic` supplies modular symbolic-SHL arithmetic; "
              "`ShiftProduct` checks multiplication transport and `ShiftCompose` checks "
              "nested shifts with the native modular count-overflow guard. "
              "`Z3.Bv.OffsetOrder` checks numeral self-bounds, shared-tail n-ary offset "
              "comparisons and wraparound intervals using `Z3.Bv.ModularOrder`. "
              "The unsigned-split, power-of-two, block-arithmetic, self-shift, low-product, "
              "shift-product, shift-composition and offset-order fixtures run every "
              "replay; controls cover 65/66-bit words, constants above bit 64, incorrect "
              "connectives/guards, overlapping blocks, wrong masks/divisors, shift kinds, "
              "opaque shift declarations, count overflow, off-by-one interval endpoints, "
              "changed additive tails and oversized widths.", "",
              "The pointwise bitwise engine (`theories/bv/Z3.Bv.Bitwise.fst`) reduces AND/OR/XOR/NOT at each bit "
              "to `Z3.Bool.TruthTable` skeletons with a common, structurally identified atom set. "
              "The existing verified Boolean truth-table checker establishes bit equality; "
              "a proved reconstruction lemma establishes word equality from all bits. "
              "An opaque-first fallback additionally projects unary XNOR and exactly binary "
              "NAND/NOR/XNOR; larger negated arities remain opaque. "
              "The previous unary-XNOR-only projection is retained when binary expansion exceeds the atom budget. "
              "Primitive assumptions specify operator bit meanings, not accepted rewrite equations. "
              "Checks are bounded to 512 AST nodes per side, depth 64, widths 1 through 4096, "
              "eight opaque atoms per bit, and `width * 2^atoms <= 65536`. "
              "These are fail-closed coverage limits, not a claim of an unbounded SAT fallback.", "",
              "`arena_unit_tests\\ArenaBvBitwiseTests.fst` verifies algebraic identities and factoring "
              "at widths 1, 8, 65, and 256, mixed numeral masks, wrong atoms, high-bit-only "
              "counterexamples, malformed declarations, out-of-range bit indices, and resource limits, "
              "including binary negated operators and opaque-first budget regressions. "
              "It is also verified by the normal `pulse` command.", "",
              "The original canonical slice engine (`theories/bv/Z3.Bv.Slice.fst`), inspired by "
              "[sea-arena-lean's slice procedure](https://github.com/seahorn/sea-arena-lean/blob/main/ArenaReplay/V/Slice.lean), "
              "mapped each output position to a constant "
              "or a structurally identified `(source expression, bit index)` address. Concat "
              "children were normalized LSB-first; extract offsets and zero/sign-extension fill "
              "composed into the same canonical bit-address sequence. It streamed the sequence "
              "rather than enumerating assignments, and proved word equality from equality at "
              "every output bit under primitive slice/extension meanings. Limits remain 512 AST "
              "nodes per side, depth 64, and widths 1 through 4096. Native proof transport now "
              "preserves sign-extension width and extension amount as well as zero extension.", "",
              "`arena_unit_tests\\ArenaBvSliceTests.fst` verifies nested and crossing slices, concat "
              "order and reconstruction, zero/sign/mixed extension fusion, sign fill, malformed "
              "parameters, wrong source/offset/high bit, and resource limits, including widths "
              "1, 8, 65, and 256. The normal `pulse` command verifies it.", "",
              "Slice normalization now composes with AND/OR/XOR/NOT at arbitrary nesting depths "
              "within the same bounds: each bit becomes a Boolean formula whose atoms retain "
              "both source expression and bit index. The generalized, verified Boolean truth-table "
              "checker compares these formulas, allowing bitwise distribution through concat, "
              "extract, and extensions without rewrite-specific rules. Equal formulas bypass "
              "enumeration; otherwise there are at most eight distinct addresses per bit and "
              "`width * 2^addresses <= 65536`. Its theorem composes the existing primitive "
              "bitwise and slice meanings; no rewrite-equivalence assumption was added. "
              "The slice fixtures include mixed masks, sign/zero fill, and negative controls "
              "for swapped sources, distinct indices into the same source, malformed nested "
              "declarations, and address/work limits.", "",
              "The modular-linear normalizer now also compares residues at a requested width "
              "inside wider arithmetic terms. Low extraction and sufficiently wide concat "
              "suffixes project into the same affine form; addition, subtraction, negation, "
              "complement, and constant-scaled multiplication compose with those projections. "
              "Matching nonzero-offset slices compare operand residues modulo `2^(high+1)`, "
              "not just the output width, so all lower carry bits are retained. The theorem "
              "uses the already-required primitive arithmetic and word models; no rewrite "
              "equivalence is assumed. The slice fixtures verify widths 1, 8, 65, and 256, "
              "including negative controls for lost carries, insufficient slice precision, lost narrow-word overflow, "
              "wrong offsets, and projecting beyond the source width. Nonlinear products "
              "remain opaque, and the 512-node, depth-64, width-4096 bounds still apply.", "",
              "Repeat now has faithful native transport (input width plus repetition count) "
              "and a primitive periodic bit-address meaning in the slice engine: output bit "
              "`k` selects input bit `k mod input_width`. Positive counts, result width, domains, "
              "and operand sorts are checked before normalization. The same engine consequently "
              "composes repeat with concat, extract, sign fill, and Boolean operators; no "
              "repeat-specific rewrite equations are assumed. Focused fixtures cover widths "
              "1, 8, 65, and 256, nested repetition, malformed/zero counts, opaque lookalikes, "
              "wrong periods, width limits, and a 65th-bit counterexample. Native F*/OCaml "
              "operator constructors and tags are synchronized; the proof corpus exercises "
              "the C++ exporter, while separate strict tag verification and ML syntax checks "
              "cover the bridge changes, not a full OCaml native-bridge execution.", "",
              "Constant rotations now use the same periodic bit-address engine: left rotation "
              "by `n` maps output bit `k` to `(k + width - n) mod width`, and right rotation "
              "maps it to `(k + n) mod width`. Both parameterized rotations and extended "
              "rotations with canonical numeral counts are transported and checked; symbolic "
              "counts remain opaque. Counts reduce modulo the actual word width, including "
              "non-power-of-two widths, and are not truncated to a machine word. Native "
              "parameterized counts are decoded as unsigned 32-bit quantities, matching Z3's "
              "signed parameter storage. Focused fixtures cover widths 1, 8, 13, 65, and 256, "
              "composition, inverse rotations, XOR distribution, malformed declarations, "
              "incorrect direction/modulus, and count and data bits above bit 64. No "
              "rotation-specific rewrite equations are assumed.", "",
              "Constant SHL, LSHR, and ASHR now normalize through the same bit-address "
              "engine. SHL maps bit `k` to `k - n` when it is nonnegative, LSHR maps to "
              "`k + n` when it is below the width, and their other output bits are zero. "
              "ASHR maps to `min(k + n, width - 1)`, so oversized counts saturate at the "
              "sign bit instead of wrapping or being masked to a machine word. ASHR has "
              "faithful native transport; numeral counts must have the operand's width "
              "and be canonical. Focused fixtures cover widths 1, 8, 13, 65, and 256, "
              "nested shifts, extraction, Boolean composition, sign versus zero fill, "
              "malformed counts, and valid and invalid 65-bit count cases. Symbolic "
              "counts remain outside this engine; sign-controlled targets use the guard "
              "projection described below. "
              "The soundness proof uses primitive bit meanings, not shift-rewrite axioms.", "",
              "Canonical BV conditionals now project each output bit through the proved Boolean "
              "ITE constructor. Guards are structurally matched opaque Boolean atoms, distinct "
              "from addressed word bits; the existing primitive `choice_model` supplies their "
              "branch-selection meaning. Projection composes with NOT/AND/OR/XOR, concat, "
              "extract, and sign/zero extension, including nested conditionals. If a branch "
              "cannot be normalized within the fuel limit, the entire conditional remains "
              "an opaque word atom. No conditional rewrite schema is assumed. "
              "Focused fixtures cover widths 1, 8, 13, 65, and 256, malformed "
              "declarations, mismatched guards, swapped branches, and high-bit preservation. "
              "The next extension connects primitive guards to those addressed word bits.", "",
              "Guard projection now faithfully transports native `bit2bool` with operand width "
              "and bit index, and normalizes it through the same slice engine. One-bit word "
              "equality becomes Boolean equality of the projected bits, proved from primitive "
              "equality reflection and the word's range. Canonical Boolean constants, NOT, "
              "equality, and ITE compose with those projections. The same bounded truth-table "
              "engine now also checks Boolean-valued BV rewrites, with typed Boolean reflection "
              "preserving the value-equality theorem. Only the primitive bit predicate meaning "
              "is added to the model; no sign-fill or conditional rewrite schema is assumed. "
              "Fixtures cover widths 1, 8, 13, 65, and 256, wrong bit addresses and polarity, "
              "malformed metadata, wider-word equality that must not be truncated to one bit, "
              "and high-bit guards above bit 64. Other guards remain opaque; broader word "
              "comparison projection remains future work. The original opaque-guard pass runs "
              "before projection, preserving its successes when projected guard atoms exceed "
              "the truth-table budget; a nine-input guard fixture exercises this fallback.", "",
              "Packed Boolean words (`mkbv`) now project each addressed bit to its Boolean "
              "argument in least-significant-bit-first order. A proved induction over the "
              "existing primitive word encoding connects list selection to numeric bit "
              "selection; no model assumptions or rewrite schemas are added. Packing composes "
              "with guard, conditional, and slice normalization. Fixtures cover widths 1, 8, "
              "13, 65, and 256, reversed bit order, wrong selected indices, malformed metadata "
              "and argument sorts, and preservation of bit 64.", "",
              "Canonical Boolean connectors now compose with bit predicates and packed words: "
              "n-ary AND/OR and binary XOR are normalized into the existing proved Boolean "
              "engine. A structural induction establishes conjunction/disjunction-list semantics. "
              "The primitive Boolean model now gives canonical OR its usual list semantics, "
              "including false for an empty list; no rewrite-equivalence axiom is added. "
              "The previous Boolean and opaque-guard passes run first, preserving coverage "
              "when n-ary projection exceeds the atom budget; nine-input Boolean and packed-word "
              "fixtures check this fallback. Noncanonical declarations remain opaque. Fixtures exercise widths 1, 8, 13, "
              "65, and 256, empty/unary junctions, dropped OR operands, polarity and connector "
              "confusion, malformed metadata and argument sorts, and bit 64.", "",
              "The conversion engine (`Z3.Bv.Conversion`) transports INT2BV, UBV2INT and "
              "SBV2INT with one explicit word width. Exact integer forms and modular word "
              "forms check numerals, signed/unsigned round trips, narrowing, widening, arithmetic "
              "casts, signed conditional expansion, concat positional arithmetic, and unsigned "
              "integer equalities and bounds. Equality alignment checks the native zero-extension "
              "intermediate as well as concat lowering. Nonlinear and n-ary products have a "
              "separate pointwise cast-homomorphism proof; other nonlinear terms remain opaque. "
              "Soundness uses primitive operator meanings and typed integer/word/Boolean "
              "reflection, never conversion-rewrite axioms. The 25 positive and 16 negative "
              "fixtures include widths 1, 8, 65 and 66, negative and large integers, malformed "
              "metadata, wrong sign fill, lost narrow overflow, wrapped integer equality and "
              "changed product factors. Conversion proofs also pass with fresh solvers at "
              "unscaled resource limit 10. The common 512-node, depth-64 and width-4096 "
              "bounds remain fail-closed.", "",
              "The overflow engine (`Z3.Bv.Overflow`) checks negation, signed division, "
              "unsigned/signed addition and subtraction, multiplication overflow, and "
              "unsigned/signed multiplication no-overflow/no-underflow predicates. "
              "Soundness connects guarded AST recognition to primitive arithmetic meanings "
              "using the existing signed-sign and widened-product lemmas; no rewrite "
              "equations are assumed. Widened products retain the width-4096 bound. "
              "The signed positive-one shortcut excludes width one, where bit pattern 1 "
              "denotes -1. The 68 positive and 24 negative fixtures cover widths 1, 8, "
              "65 and 256, constant boundaries, malformed signatures and perturbed "
              "results. Both predicate complements and native direct widened-product "
              "expansions check, including expansions emitted before constant folding. "
              "The new soundness proofs pass with fresh solvers at unscaled resource "
              "limit 10. Native transport "
              "recognizes internal overflow builtins only under OP_INTERNAL and checks "
              "their full signatures; a same-named user function stays opaque. These "
              "are independent checker gains, not new generated producer certifications.", "",
              "The division engine (`Z3.Bv.Division`) recognizes the five genuine internal "
              "division/remainder operators by native kind, with guarded binary signatures "
              "and explicit word widths. Primitive total division semantics justify public/internal "
              "aliases, numeral evaluation, unsigned remainder equalities, narrowing through "
              "matched zero/sign extensions, and nested signed remainders with divisible "
              "nonzero divisor magnitudes. Zero divisors and signed minimum/-1 retain "
              "SMT-LIB bit-vector semantics; configurable div0 functions remain opaque. "
              "Remainder equalities retain the existing width-256 equality-recognizer bound. "
              "The distribution engine (`Z3.Bv.Distribution`) proves one bounded binary "
              "distribution/factoring step, composing with the existing modular-linear "
              "checker and optional outer additive zero. It introduces no new semantic "
              "axiom. The 90 positive and 24 negative fixtures cover widths 1, 8, 65 and "
              "256, negative divisors, zero division, signed overflow, wrong residues, "
              "signs, operands, products and malformed metadata. Both new proof bodies "
              "pass with fresh solvers at unscaled resource limit 10. Native bridge tests "
              "cover all five internal kinds at four widths and an opaque user namesake. "
              "These are checker improvements, not new generated producer certifications.", "",
              "**Next certification steps:** extend verified generated BV producers to remaining native "
              "literal evaluation and polynomial-organization cases, independently of proof-replay gains. "
              "For replay, extend modular-polynomial reasoning beyond bounded binary "
              "distribution/factoring, extend guard projection to wider word comparisons and add symbolic shift/rotation "
              "reasoning, then add a bit-blast fallback with independently "
              "checked LRAT refutations. These remaining steps are not implemented or counted "
              "as certified here.", ""]
    return "\n".join(lines)


def measurement_report(data, history):
    local_count = sum(item.get("engine") in ("legacy-local", "legacy-arith-local") for item in data["cases"])
    constructor_count = sum(item.get("engine") == "arena-construction" for item in data["cases"])
    lines = ["<!-- arena-unit-tests:start -->", "## Measured rewrite unit tests", "",
             f"Measured {data['pulse_timestamp']} against base revision `{data['revision']}` "
             "and the source/binary hashes in `arena_unit_tests\\results.json`.", "",
             "Each matrix row has a named `test_rNNNN` in `arena_unit_tests\\test_rules.py`. "
             "The fixtures cover one representative guarded instance per row, not all branches. "
             "Native extraction checks the independently specified target (separately normalized "
             "unless an exact retained form is required), native proof structure, and the actual "
             "source/result conclusion. Targets allow alpha-renaming and, outside exact mode, "
             "associative/commutative ordering. Original native proofs and transported proof "
             "fixtures are saved under `build\\arena_unit_tests\\native`.", "",
             "**New column:** `ACCEPT 0` means both the Pulse equality-calculus traversal/root "
             "check and every semantic rewrite-leaf check passed. `PARTIAL n` means the same "
             "structure/root checks passed but n leaf occurrences remain undischarged. "
             "Pending leaves are not semantic acceptance, and the count expands shared DAG "
             "occurrences. `MISMATCH` is an incorrect native result; `NATIVE ERROR` is a native "
             "exception; `UNAVAILABLE` means no well-sorted input is representable through "
             "the tested entry points. No checker time is reported when no proof was extracted. "
             "Replay does not change producer-certification ticks; new certified-unit-test "
             "ticks require a matching native result and zero pending leaves.", "",
             "Semantic leaves use the existing Pulse focused arithmetic/BV entry points, then "
             "`Z3.Proof.Checker.check_node` with an empty datatype schema. Their existing typed "
             "theory/model assumptions still apply. Unsupported operators/sorts remain opaque "
             "and distinct; datatype schemas are not transported. Open binder leaves may remain "
             "pending. Thus PARTIAL describes this replay adapter's coverage, not an assertion "
             "that no other checker path can establish the rule. The C++ AST/proof transport "
             "and Cherry/C toolchain are trusted, not newly proved by these tests. Fresh "
             "refutation of the SMT input is never substituted for proof replay.", "",
             f"Nine sequence-helper rows and {local_count} legacy local-reducer rows exercise the actual "
             "native helper/reducer and wrap its returned equality in a rewrite leaf; those "
             "helpers do not themselves return proofs. Their `proof_origin` is recorded "
             "separately from ordinary driver-extracted and certified-producer proofs. Such "
             "leaves still require semantic checking and are not accepted merely for having "
             "a rewrite label.", "",
             f"{constructor_count} arithmetic-construction rows preserve raw n-ary operands in "
             "the transported rewrite leaf and check the actual arena builder result. Their "
             "native AST proofs are only left-folding cross-checks: parser-normalized "
             "reflexivity is not the construction certificate.", "",
             f"**Timing:** milliseconds are medians of {data['repeat']} warmed calls, including "
             "fixture construction, Pulse traversal, semantic leaf checks, and Python ctypes "
             "overhead; F* verification and C compilation are excluded. This is checker "
             "execution latency, not end-to-end solver time or a performance threshold. "
             f"The generated fixture/control/adapter verification took {data['verification_seconds']:.2f} s; "
             f"dependency verification took {data['dependency_verification_seconds']:.2f} s. "
             f"Runtime: `{data['platform']}`; compiler: `{data['compiler']}`. "
             f"F*: `{data['fstar'].splitlines()[0]}`; SMT: `{data['smt']}`. "
             f"Verification uses strict warnings and an SMT resource-limit factor of {data['z3rlimit_factor']}, "
             "without admitting modules or disabling proof obligations.", "",
             "| Theory | Rows | Native matches | Proofs replayed | ACCEPT | PARTIAL | No replay | Sum ms |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    groups = defaultdict(list)
    for item in data["cases"]:
        groups[item["section"]].append(item)
    groups["**Total**"] = data["cases"]
    for name, items in groups.items():
        counts = Counter(item.get("pulse", "NO_REPLAY") for item in items)
        lines.append(f"| {name} | {len(items)} | {sum(i['status'] == 'PASS' for i in items)} | "
                     f"{sum('pulse' in i for i in items)} | {counts['ACCEPT']} | {counts['PARTIAL']} | "
                     f"{counts['NO_REPLAY']} | {sum(i.get('pulse_ms', 0) for i in items):.3f} |")
    lines += ["", "**Known native failures (executed expected-failure tests):**"]
    for item in data["cases"]:
        if item.get("expected_failure"):
            lines.append(f"- `{item['id']}`: {item['expected_failure']}")
    lines += ["", "**Unavailable input shapes:**"]
    for item in data["cases"]:
        if item["status"] == "UNSUPPORTED":
            lines.append(f"- `{item['id']}`: {item['reason']}")
    lines += ["", "**Replay controls:** disconnected transitivity, missing congruence premises, "
              "and a wrong advertised root must REJECT. The invalid rewrite leaves `true = false`, "
              "XOR of distinct bit addresses equaling zero, and complement commuting with zero "
              "extension must remain PARTIAL, never ACCEPT, as must distributing a nonzero-offset "
              "extract over addition while losing lower carry bits, discarding required high-bit "
              "precision, discarding narrow-word overflow, using an incorrect repeat period, "
              "truncating a repeated word above bit 64, reversing rotation direction, using "
              "an incorrect rotation modulus, truncating a wide rotation count, replacing "
              "arithmetic sign fill by zero fill, wrapping a shift count modulo the width, "
              "truncating a wide shift count, changing a conditional guard, swapping conditional "
              "branches, truncating a conditional branch above bit 64, truncating a guard's bit "
              "index, inverting sign or equality guards, accepting malformed bit predicates, "
              "reversing packed bit order, selecting the wrong packed bit, dropping bit 64, "
              "confusing Boolean connectors, dropping n-ary OR operands, or accepting malformed connectors. Valid "
              "extract/complement, low-extract/addition, repeat-expansion, constant-rotation "
              "expansion, wide-count rotation, arithmetic-shift expansion, and wide-count "
              "arithmetic-shift saturation, conditional-extract distribution, and wide conditional "
              "projection, one-bit equality projection, sign-controlled arithmetic fill, Boolean "
              "bit-predicate equality, wide guard projection, opaque-guard budget fallback, "
              "packed-word concatenation and bit selection, and canonical Boolean connector "
              "projections must ACCEPT. Odd-coefficient equalities, wide product commutativity, "
              "total division by zero, and predecessor remainder must ACCEPT; even-coefficient "
              "cancellation, wrong constants/divisors, and wrong endpoint truth values must remain PARTIAL. "
              f"All {len(CONTROLS)} controls are executed by the generated Pulse "
              "entry point and by the Python unit suite.", "",
              "Reproduce after building `test-z3` with CMake (replace the F*/SMT/cache paths "
              "with your local toolchain; the cache is populated by verified dependencies):", "",
              "```powershell", "python arena_unit_tests\\run.py extract", "```", "",
              "In Linux/WSL, with the same checkout/build artifacts:", "", "```text",
              "python3 arena_unit_tests/run.py pulse --fstar <fstar.exe> --smt <checkout-z3> --cache <cache-dir>",
              "python3 -m unittest discover -s arena_unit_tests",
              'python3 arena_unit_tests/run.py update --round "Replay milestone"', "```", "",
              "Use `--rows 1,2,...` and `--output` for focused extraction/replay; only a complete "
              "1,145-row run can update this report. `ARENA_TEST_OUTPUT` selects the unit suite's "
              "artifact directory. Stale source, proof-fragment, checker-dependency, and replay "
              "library hashes are rejected. The suite calls the generated checker again for "
              "each replayable row and checks that pending counts do not exceed the checked-in "
              "baseline; it does not merely test the JSON snapshot. Baseline changes require "
              "an intentional report update. Record each fresh replay, even with unchanged coverage, with "
              "`update --round <name> --round-note <description>`.", "", progress_report(history),
              "<!-- arena-unit-tests:end -->", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("extract", "prepare", "pulse", "update", "update-scoped"))
    parser.add_argument("--output", type=Path, default=ROOT / "build" / "arena_unit_tests")
    parser.add_argument("--test-z3", type=Path, default=ROOT / "build" / "test-z3.exe")
    parser.add_argument("--rows", type=lambda s: {int(x) for x in s.split(",")})
    parser.add_argument("--fstar", type=Path)
    parser.add_argument("--smt", type=Path)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--cc", default="gcc-15")
    parser.add_argument("--c-opt", type=int, choices=(0, 1), default=1,
                        help="C optimization level; 0 reduces validation build time (default: 1)")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--round", help="Append a uniquely named measured certification round")
    parser.add_argument("--round-note", help="Description of the checker changes in this round")
    parser.add_argument("--acceptance-family", choices=tuple(ACCEPTANCE_ROWS),
                        help="Verify/replay only this acceptance family's fixtures and controls")
    parser.add_argument("--minimum-gains", type=int, default=1,
                        help="Minimum genuine scoped conversions (default: one)")
    args = parser.parse_args()
    if args.phase in ("prepare", "pulse") and not all((args.fstar, args.smt, args.cache)):
        parser.error("prepare/pulse require --fstar, --smt, and --cache")
    if args.repeat < 1 or args.jobs < 1:
        parser.error("--repeat and --jobs must be positive")
    {"extract": extract, "prepare": prepare, "pulse": pulse,
     "update": update, "update-scoped": update_scoped}[args.phase](args)


if __name__ == "__main__":
    main()
