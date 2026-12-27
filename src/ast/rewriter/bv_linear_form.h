/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "util/rational.h"
#include "util/vector.h"
#include <algorithm>

namespace bv {

template<typename T>
struct linear_form {
    struct leaf { T base; unsigned eff; };
    struct item { leaf l; rational k; };
    unsigned w = 0;
    rational c;
    vector<item> items;
    bool arith = false, is_sum = false;

    template<typename Less>
    void normalize(Less const& less) {
        std::stable_sort(items.begin(), items.end(),
                         [&](item const& a, item const& b) { return less(a.l, b.l); });
        unsigned j = 0;
        for (auto const& it : items) {
            if (j && !less(items[j - 1].l, it.l) && !less(it.l, items[j - 1].l))
                items[j - 1].k += it.k;
            else
                items[j++] = it;
        }
        items.shrink(j);
        // mod2k avoids the process-wide power-of-two cache, which holds every power up to
        // 2^w and is quadratic in the width.
        j = 0;
        for (auto const& it : items) {
            rational k = mod2k(it.k, w);
            if (!k.is_zero()) items[j++] = {it.l, k};
        }
        items.shrink(j);
        c = mod2k(c, w);
    }

    void add_scaled(linear_form const& f, rational const& k) {
        SASSERT(w == f.w);
        arith |= f.arith;
        c += k * f.c;
        for (auto const& it : f.items) items.push_back({it.l, k * it.k});
    }
    bool leaf_like() const { return c.is_zero() && items.size() == 1 && items[0].k.is_one(); }
    // k > 2^(width-1), by bit length rather than a cached power of two.
    static bool negative(rational const& k, unsigned width) {
        if (!k.is_pos()) return false;
        unsigned bits = k.get_num_bits();
        return bits != width ? bits > width : !k.is_power_of_two();
    }
};

}
