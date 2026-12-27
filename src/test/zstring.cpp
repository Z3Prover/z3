#include "util/debug.h"
#include "util/trace.h"
#include "util/zstring.h"
#include <iostream>
#include <random>
#include <string>

// Encode and check for roundtrip all printable ASCII characters.
static void tst_ascii_roundtrip() {
    unsigned ascii_min = 0x20; // ' '
    unsigned ascii_max = 0x7E; // '~'

    for (unsigned i = ascii_min; i <= ascii_max; ++i) {
        zstring input(i);
        std::string expected(1, i);
        bool roundtrip_ok = input.encode() == expected;

        if (!roundtrip_ok) {
            std::cout << "Failed to roundtrip printable ASCII char: " << expected
                      << "\n" << std::flush;
            ENSURE(roundtrip_ok);
        }
    }
}

// Test that control characters are properly escaped.
static void tst_control_chars_escaped() {
    // Test DEL character (0x7F / 127)
    zstring del_char(0x7Fu);
    std::string del_encoded = del_char.encode();
    bool del_ok = del_encoded == "\\u{7f}";
    
    if (!del_ok) {
        std::cout << "Failed to escape DEL character (0x7F): got '" << del_encoded 
                  << "', expected '\\u{7f}'\n" << std::flush;
        ENSURE(del_ok);
    }
    
    // Test a few other control characters below 0x20
    zstring null_char(0x00u);
    std::string null_encoded = null_char.encode();
    bool null_ok = null_encoded == "\\u{0}";
    
    if (!null_ok) {
        std::cout << "Failed to escape NULL character (0x00): got '" << null_encoded 
                  << "', expected '\\u{0}'\n" << std::flush;
        ENSURE(null_ok);
    }
    
    zstring tab_char(0x09u);
    std::string tab_encoded = tab_char.encode();
    bool tab_ok = tab_encoded == "\\u{9}";
    
    if (!tab_ok) {
        std::cout << "Failed to escape TAB character (0x09): got '" << tab_encoded 
                  << "', expected '\\u{9}'\n" << std::flush;
        ENSURE(tab_ok);
    }
}

// Searches agree with std::string on random words over a two-letter alphabet, for patterns
// on both sides of the direct-comparison/KMP threshold.
static void tst_search_matches_reference() {
    std::mt19937 rng(17);
    for (unsigned round = 0; round < 4000; ++round) {
        std::string text, pat, dst;
        unsigned n = rng() % 40, m = rng() % 14, d = rng() % 4;
        for (unsigned i = 0; i < n; ++i) text += "ab"[rng() % 2];
        for (unsigned i = 0; i < m; ++i) pat += "ab"[rng() % 2];
        for (unsigned i = 0; i < d; ++i) dst += 'c';
        if (round % 3 == 0 && m <= n) pat = text.substr(rng() % (n - m + 1), m);
        zstring zt(text.c_str()), zp(pat.c_str()), zd(dst.c_str());
        ENSURE(zt.contains(zp) == (text.find(pat) != std::string::npos));
        for (unsigned offset = 0; offset <= n + 1; ++offset) {
            int expected = offset > n ? -1 : (int)text.find(pat, offset);
            if (pat.empty() && offset <= n) expected = offset;
            if (!pat.empty() && offset == n) expected = -1;
            ENSURE(zt.indexofu(zp, offset) == expected);
        }
        ENSURE(zt.last_indexof(zp) == (pat.empty() ? (int)n : (int)text.rfind(pat)));
        std::string replaced = text;
        if (pat.empty()) replaced = dst + text;
        else if (text.find(pat) != std::string::npos) replaced.replace(text.find(pat), m, dst);
        ENSURE(zt.replace(zp, zd) == zstring(replaced.c_str()));
    }
}

// A long run of one character with a near-miss pattern takes n * m comparisons with direct
// search; the linear search finishes immediately.
static void tst_search_long_runs() {
    std::string text(400000, 'x'), pat(40000, 'x');
    pat += 'y';
    zstring zt(text.c_str()), zp(pat.c_str());
    ENSURE(!zt.contains(zp));
    ENSURE(zt.indexofu(zp, 0) == -1);
    ENSURE(zt.last_indexof(zp) == -1);
    ENSURE(zt.replace(zp, zstring("z")) == zt);
    text += 'y';
    zstring zt2(text.c_str());
    ENSURE(zt2.indexofu(zp, 1) == (int)(text.size() - pat.size()));
    ENSURE(zt2.last_indexof(zp) == (int)(text.size() - pat.size()));
}

void tst_zstring() {
    tst_ascii_roundtrip();
    tst_control_chars_escaped();
    tst_search_matches_reference();
    tst_search_long_runs();
}
