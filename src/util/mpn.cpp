/*++
Copyright (c) 2011 Microsoft Corporation

Module Name:

    mpn.cpp

Abstract:

    Multi Precision Natural Numbers

Author:

    Christoph Wintersteiger (cwinter) 2011-11-16.

Revision History:

--*/
#include <bit>
#include <cstring>
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64))
#include <intrin.h>
#endif
#include "util/debug.h"
#include "util/trace.h"
#include "util/buffer.h"
#include "util/mpn.h"

typedef uint64_t mpn_double_digit;
static_assert(sizeof(mpn_double_digit) == 2 * sizeof(mpn_digit), "size alignment");

#if defined(__SIZEOF_INT128__) || (defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64)))
#define Z3_MPN_HAS_U64_MUL 1
namespace {
inline uint64_t mul_add_u64(uint64_t a, uint64_t b, uint64_t acc, uint64_t cin, uint64_t & cout) {
#if defined(__SIZEOF_INT128__)
    unsigned __int128 p = static_cast<unsigned __int128>(a) * b + acc + cin;
    cout = static_cast<uint64_t>(p >> 64);
    return static_cast<uint64_t>(p);
#elif defined(_MSC_VER) && defined(_M_X64)
    uint64_t hi = 0;
    uint64_t lo = _umul128(a, b, &hi);
    unsigned char c1 = _addcarry_u64(0, lo, acc, &lo);
    unsigned char c2 = _addcarry_u64(0, lo, cin, &lo);
    cout = hi + c1 + c2;
    return lo;
#else
    uint64_t hi = __umulh(a, b), lo = a * b;
    lo += acc;
    uint64_t c1 = lo < acc;
    lo += cin;
    cout = hi + c1 + (lo < cin);
    return lo;
#endif
}

inline void pack_u32_to_u64(mpn_digit const * src, unsigned len32, uint64_t * dst) {
    unsigned n64 = len32 >> 1;
    if constexpr (std::endian::native == std::endian::little) { if (n64) std::memcpy(dst, src, sizeof(uint64_t) * n64); }
    else { for (unsigned i = 0; i < n64; ++i) dst[i] = static_cast<uint64_t>(src[2 * i]) | (static_cast<uint64_t>(src[2 * i + 1]) << 32); }
    if (len32 & 1) dst[n64] = static_cast<uint64_t>(src[len32 - 1]);
}
inline void unpack_u64_to_u32(uint64_t const * src, mpn_digit * dst, unsigned len32) {
    unsigned n64 = len32 >> 1;
    if constexpr (std::endian::native == std::endian::little) { if (n64) std::memcpy(dst, src, sizeof(uint64_t) * n64); }
    else { for (unsigned i = 0; i < n64; ++i) { dst[2 * i] = static_cast<mpn_digit>(src[i]); dst[2 * i + 1] = static_cast<mpn_digit>(src[i] >> 32); } }
    if (len32 & 1) dst[len32 - 1] = static_cast<mpn_digit>(src[n64]);
}
#if defined(_MSC_VER)
#define Z3_MPN_RESTRICT __restrict
#define Z3_MPN_NOINLINE __declspec(noinline)
#elif defined(__GNUC__) || defined(__clang__)
#define Z3_MPN_RESTRICT __restrict__
#define Z3_MPN_NOINLINE __attribute__((noinline))
#else
#define Z3_MPN_RESTRICT
#define Z3_MPN_NOINLINE
#endif
inline uint64_t add_u64(uint64_t const * a, unsigned na, uint64_t const * b, unsigned nb, uint64_t * dst) {
    SASSERT(na >= nb);
#if defined(_MSC_VER) && defined(_M_X64)
    unsigned char carry = 0;
    for (unsigned i = 0; i < nb; ++i) carry = _addcarry_u64(carry, a[i], b[i], &dst[i]);
    for (unsigned i = nb; i < na; ++i) carry = _addcarry_u64(carry, a[i], 0, &dst[i]);
    return carry;
#else
    uint64_t carry = 0;
    for (unsigned i = 0; i < nb; ++i) {
        uint64_t s = a[i] + b[i], r = s + carry;
        carry = static_cast<uint64_t>(s < a[i]) + static_cast<uint64_t>(r < s);
        dst[i] = r;
    }
    for (unsigned i = nb; i < na; ++i) { uint64_t r = a[i] + carry; carry = static_cast<uint64_t>(r < a[i]); dst[i] = r; }
    return carry;
#endif
}
inline void sub_u64_inplace(uint64_t * a, unsigned na, uint64_t const * b, unsigned nb) {
    SASSERT(na >= nb);
#if defined(_MSC_VER) && defined(_M_X64)
    unsigned char borrow = 0;
    for (unsigned i = 0; i < nb; ++i) borrow = _subborrow_u64(borrow, a[i], b[i], &a[i]);
    for (unsigned i = nb; i < na && borrow; ++i) borrow = _subborrow_u64(borrow, a[i], 0, &a[i]);
    SASSERT(borrow == 0);
#else
    uint64_t borrow = 0;
    for (unsigned i = 0; i < nb; ++i) {
        uint64_t ai = a[i], d = ai - b[i], r = d - borrow;
        borrow = static_cast<uint64_t>(d > ai) + static_cast<uint64_t>(r > d);
        a[i] = r;
    }
    for (unsigned i = nb; i < na && borrow; ++i) { uint64_t ai = a[i]; a[i] = ai - 1; borrow = (ai == 0); }
    SASSERT(borrow == 0);
#endif
}
void mul_u64_basecase(uint64_t const * Z3_MPN_RESTRICT a, unsigned na, uint64_t const * Z3_MPN_RESTRICT b, unsigned nb, uint64_t * Z3_MPN_RESTRICT c) {
    uint64_t v0 = b[0];
    if (v0 == 0) std::memset(c, 0, sizeof(uint64_t) * (na + 1));
    else { uint64_t carry = 0; for (unsigned i = 0; i < na; ++i) c[i] = mul_add_u64(a[i], v0, 0, carry, carry); c[na] = carry; }
    for (unsigned j = 1; j < nb; ++j) {
        uint64_t vj = b[j];
        if (vj == 0) c[j + na] = 0;
        else { uint64_t carry = 0; uint64_t * Z3_MPN_RESTRICT cj = c + j; for (unsigned i = 0; i < na; ++i) cj[i] = mul_add_u64(a[i], vj, cj[i], carry, carry); cj[na] = carry; }
    }
}

constexpr unsigned KARATSUBA_U64_THRESH = 12;

void mul_u64(uint64_t const * a, unsigned na, uint64_t const * b, unsigned nb, uint64_t * c, uint64_t * scratch) {
    if (na < nb) { std::swap(a, b); std::swap(na, nb); }
    if (nb < KARATSUBA_U64_THRESH) { mul_u64_basecase(a, na, b, nb, c); return; }
    if (na >= (nb << 1) - 1) {
        mul_u64(a, nb, b, nb, c, scratch);
        uint64_t * prod = scratch, * next_scratch = prod + (nb << 1);
        for (unsigned off = nb; off < na; off += nb) {
            unsigned chunk = std::min(nb, na - off);
            mul_u64(a + off, chunk, b, nb, prod, next_scratch);
            uint64_t carry = add_u64(c + off, nb, prod, nb, c + off);
            for (unsigned i = nb; i < chunk + nb; ++i) {
                uint64_t r = prod[i] + carry;
                carry = static_cast<uint64_t>(r < prod[i]);
                c[off + i] = r;
            }
            SASSERT(carry == 0);
        }
        return;
    }
    unsigned m = (na + 1) >> 1, na_hi = na - m, nb_hi = nb - m;
    mul_u64(a, m, b, m, c, scratch);
    mul_u64(a + m, na_hi, b + m, nb_hi, c + (m << 1), scratch);
    uint64_t * sa = scratch, * sb = sa + (m + 1), * z1 = sb + (m + 1), * next_scratch = z1 + ((m + 1) << 1);
    uint64_t ca = add_u64(a, m, a + m, na_hi, sa); sa[m] = ca;
    uint64_t cb = add_u64(b, m, b + m, nb_hi, sb); sb[m] = cb;
    unsigned nsa = m + (ca ? 1u : 0u), nsb = m + (cb ? 1u : 0u);
    mul_u64(sa, nsa, sb, nsb, z1, next_scratch);
    unsigned nz1 = nsa + nsb;
    sub_u64_inplace(z1, nz1, c, m << 1);
    sub_u64_inplace(z1, nz1, c + (m << 1), na_hi + nb_hi);
    uint64_t carry = add_u64(c + m, na + nb - m, z1, std::min(nz1, na + nb - m), c + m);
    SASSERT(carry == 0); (void)carry;
}
Z3_MPN_NOINLINE void mul_u64_entry(mpn_digit const * a, unsigned lnga, mpn_digit const * b, unsigned lngb, mpn_digit * c) {
    unsigned na64 = (lnga + 1) >> 1, nb64 = (lngb + 1) >> 1;
    size_t scratch_words = (nb64 >= KARATSUBA_U64_THRESH) ? (5 * static_cast<size_t>(na64) + 64) : 0;
    size_t need = static_cast<size_t>(na64) + nb64 + (na64 + nb64) + scratch_words;
    constexpr size_t STACK_U64 = 448;
    uint64_t stack_u64[STACK_U64];
    uint64_t * buf = (need <= STACK_U64) ? stack_u64 : static_cast<uint64_t *>(memory::allocate(need * sizeof(uint64_t)));
    uint64_t * a64 = buf, * b64 = a64 + na64, * c64 = b64 + nb64, * scratch = c64 + (na64 + nb64);
    pack_u32_to_u64(a, lnga, a64);
    pack_u32_to_u64(b, lngb, b64);
    mul_u64(a64, na64, b64, nb64, c64, scratch);
    unpack_u64_to_u32(c64, c, lnga + lngb);
    if (buf != stack_u64) memory::deallocate(buf);
}
} // namespace
#else
#define Z3_MPN_HAS_U64_MUL 0
#endif

int mpn_manager::compare(mpn_digit const * a, unsigned lnga, 
                         mpn_digit const * b, unsigned lngb) const {
    int res = 0;

    trace(a, lnga);

    unsigned j = std::max(lnga, lngb);
    for (; j-- > 0 && res == 0;) {
        mpn_digit u_j = (j < lnga) ? a[j] : 0;
        mpn_digit v_j = (j < lngb) ? b[j] : 0;
        if (u_j > v_j)
            res = 1;
        else if (u_j < v_j)
            res = -1;
    }

    TRACE(mpn, tout << ((res == 1) ? " > " : (res == -1) ? " < " : " == "); );
    
    trace_nl(b, lngb);
    return res;
}

bool mpn_manager::add(mpn_digit const * a, unsigned lnga,
                      mpn_digit const * b, unsigned lngb,
                      mpn_digit * c, unsigned lngc_alloc,
                      unsigned * plngc) const {
    trace(a, lnga, b, lngb, "+");
    // Essentially Knuth's Algorithm A
    unsigned len = std::max(lnga, lngb);
    SASSERT(lngc_alloc == len+1 && len > 0);    
    mpn_digit k = 0;
    mpn_digit r;
    bool c1, c2;
    for (unsigned j = 0; j < len; ++j) {
        mpn_digit u_j = (j < lnga) ? a[j] : 0;
        mpn_digit v_j = (j < lngb) ? b[j] : 0;
        r = u_j + v_j; c1 = r < u_j;
        c[j] = r + k;  c2 = c[j] < r;
        k = c1 | c2;
    }
    c[len] = k;
    unsigned &os = *plngc;
    for (os = len+1; os > 1 && c[os-1] == 0; ) os--;
    SASSERT(os > 0 && os <= len+1);
    trace_nl(c, os);
    return true; // return k != 0?
}

bool mpn_manager::sub(mpn_digit const * a, unsigned lnga,
                      mpn_digit const * b, unsigned lngb,
                      mpn_digit * c, mpn_digit * pborrow) const {
    trace(a, lnga, b, lngb, "-");
    // Essentially Knuth's Algorithm S
    unsigned len = std::max(lnga, lngb);
    mpn_digit & k = *pborrow; k = 0;
    mpn_digit r;
    bool c1, c2;
    for (unsigned j = 0; j < len; ++j) {
        mpn_digit u_j = (j < lnga) ? a[j] : 0;
        mpn_digit v_j = (j < lngb) ? b[j] : 0;
        r = u_j - v_j; c1 = r > u_j;
        c[j] = r - k;  c2 = c[j] > r;
        k = c1 | c2;
    }
    trace_nl(c, lnga);
    return true; // return k != 0?
}

bool mpn_manager::mul(mpn_digit const * a, unsigned lnga,
                      mpn_digit const * b, unsigned lngb,
                      mpn_digit * c) const {
    trace(a, lnga, b, lngb, "*");
#define DIGIT_BITS (sizeof(mpn_digit)*8)
#define HALF_BITS (sizeof(mpn_digit)*4)
    if (lnga < lngb) { std::swap(a, b); std::swap(lnga, lngb); }
    if (lngb == 0) {
        for (unsigned i = 0; i < lnga; ++i) c[i] = 0;
        trace_nl(c, lnga);
        return true;
    }
    if (lngb == 1) {
        mpn_digit v0 = b[0], k = 0;
        if (v0 == 0) {
            std::memset(c, 0, sizeof(mpn_digit) * (lnga + 1));
        } else {
            for (unsigned i = 0; i < lnga; ++i) {
                mpn_double_digit t = static_cast<mpn_double_digit>(a[i]) * v0 + k;
                c[i] = static_cast<mpn_digit>(t);
                k = static_cast<mpn_digit>(t >> DIGIT_BITS);
            }
            c[lnga] = k;
        }
        trace_nl(c, lnga + 1);
        return true;
    }
#if Z3_MPN_HAS_U64_MUL
    if (lnga == 2 && lngb == 2) {
        uint64_t av = static_cast<uint64_t>(a[0]) | (static_cast<uint64_t>(a[1]) << 32);
        uint64_t bv = static_cast<uint64_t>(b[0]) | (static_cast<uint64_t>(b[1]) << 32);
        uint64_t hi = 0, lo = mul_add_u64(av, bv, 0, 0, hi);
        c[0] = static_cast<mpn_digit>(lo); c[1] = static_cast<mpn_digit>(lo >> 32);
        c[2] = static_cast<mpn_digit>(hi); c[3] = static_cast<mpn_digit>(hi >> 32);
        trace_nl(c, 4);
        return true;
    }
    // The 64-bit path costs packing and unpacking; for a 2-4 limb factor it pays off only
    // once the schoolbook work lnga * lngb is large enough (measured crossover: 14x2, 10x3, 8x4).
    if (lngb >= 5 || (lngb >= 2 && lnga * lngb >= 28)) {
        mul_u64_entry(a, lnga, b, lngb, c);
        trace_nl(c, lnga + lngb);
        return true;
    }
#endif
    unsigned i;
    mpn_digit k;

    for (unsigned i = 0; i < lnga; ++i)
        c[i] = 0;

    for (unsigned j = 0; j < lngb; ++j) {        
        mpn_digit v_j = b[j];
        if (v_j == 0) { // This branch may be omitted according to Knuth.
            c[j+lnga] = 0;
        }
        else {
            k = 0;
            for (i = 0; i < lnga; ++i) {
                mpn_digit u_i = a[i];
                mpn_double_digit t;
                t = ((mpn_double_digit)u_i * (mpn_double_digit)v_j) + 
                    (mpn_double_digit) c[i+j] + 
                    (mpn_double_digit) k;
                
                c[i+j] = (t << DIGIT_BITS) >> DIGIT_BITS;
                k = t >> DIGIT_BITS;
            }
            c[j+lnga] = k;
        }        
    }
    
    trace_nl(c, lnga+lngb);
    return true;
}

#define MASK_FIRST (~((mpn_digit)(-1) >> 1))
#define FIRST_BITS(N, X) ((X) >> (DIGIT_BITS-(N)))
#define LAST_BITS(N, X) (((X) << (DIGIT_BITS-(N))) >> (DIGIT_BITS-(N)))
#define BASE ((mpn_double_digit)0x01 << DIGIT_BITS)

bool mpn_manager::div(mpn_digit const * numer, unsigned lnum,
                      mpn_digit const * denom, unsigned lden,
                      mpn_digit * quot,
                      mpn_digit * rem) {
    trace(numer, lnum, denom, lden, "/");
    bool res = false;    

    if (lnum < lden) {
        for (unsigned i = 0; i < (lnum-lden+1); ++i)
            quot[i] = 0;
        for (unsigned i = 0; i < lden; ++i)
            rem[i] = (i < lnum) ? numer[i] : 0;
        return false;
    }

    SASSERT(denom[lden-1] != 0);

    if (lnum == 1 && lden == 1) {
        *quot = numer[0] / denom[0];
        *rem  = numer[0] % denom[0];
    }
    else if (lnum < lden || (lnum == lden && numer[lnum-1] < denom[lden-1])) {
        *quot = 0;        
        for (unsigned i = 0; i < lden; ++i)
            rem[i] = (i < lnum) ? numer[i] : 0;       
    }        
    else  {
        mpn_sbuffer u, v, t_ms, t_ab;
        unsigned d = div_normalize(numer, lnum, denom, lden, u, v);
        if (lden == 1)
            res = div_1(u, v[0], quot);
        else
            res = div_n(u, v, quot, rem, t_ms, t_ab);
        div_unnormalize(u, v, d, rem);    
    }

    // TRACE(mpn_dbg, display_raw(tout, quot, lnum - lden + 1); tout << ", ";
    //                  display_raw(tout, rem, lden); tout << std::endl; );
    trace_nl(quot, lnum-lden+1);

    trace(numer, lnum, denom, lden, "%");
    trace_nl(rem, lden);

#ifdef Z3DEBUG
    mpn_sbuffer temp(lnum+1, 0);
    mul(quot, lnum-lden+1, denom, lden, temp.data());
    unsigned real_size;
    add(temp.data(), lnum, rem, lden, temp.data(), lnum+1, &real_size);
    bool ok = true;
    for (unsigned i = 0; i < lnum && ok; ++i)
        if (temp[i] != numer[i]) ok = false;
    if (temp[lnum] != 0) ok = false;
    CTRACE(mpn_dbg, !ok, tout << "DIV BUG: quot * denom + rem = "; display_raw(tout, temp.data(), lnum+1); tout << std::endl; );
    SASSERT(ok);
#endif

    return res;
}

unsigned mpn_manager::div_normalize(mpn_digit const * numer, unsigned lnum,
                                  mpn_digit const * denom, unsigned lden,
                                  mpn_sbuffer & n_numer,
                                  mpn_sbuffer & n_denom) const
{    
    unsigned d = 0;
    while (lden > 0 && ((denom[lden-1] << d) & MASK_FIRST) == 0) d++;
    SASSERT(d < DIGIT_BITS);
    
    n_numer.resize(lnum+1);
    n_denom.resize(lden);
    
    if (d == 0) {
        n_numer[lnum] = 0;
        for (unsigned i = 0; i < lnum; ++i)
            n_numer[i] = numer[i];
        for (unsigned i = 0; i < lden; ++i)
            n_denom[i] = denom[i];
    }
    else if (lnum != 0) {
        SASSERT(lden > 0);
        mpn_digit q = FIRST_BITS(d, numer[lnum-1]);
        n_numer[lnum] = q;
        for (unsigned i = lnum-1; i > 0; i--)
            n_numer[i] = (numer[i] << d) | FIRST_BITS(d, numer[i-1]);
        n_numer[0] = numer[0] << d; 
        for (unsigned i = lden-1; i > 0; i--)
            n_denom[i] = denom[i] << d | FIRST_BITS(d, denom[i-1]);
        n_denom[0] = denom[0] << d;   
    }
    else {
        d = 0;
    }

    TRACE(mpn_norm, tout << "Normalized: n_numer="; display_raw(tout, n_numer.data(), n_numer.size()); 
                      tout << " n_denom="; display_raw(tout, n_denom.data(), n_denom.size()); tout << std::endl; );
    return d;
}

void mpn_manager::div_unnormalize(mpn_sbuffer & numer, mpn_sbuffer & denom,
                                  unsigned d, mpn_digit * rem) const {
    if (d == 0) {
        for (unsigned i = 0; i < denom.size(); ++i)
            rem[i] = numer[i];
    }
    else {
        for (unsigned i = 0; i < denom.size()-1; ++i)
            rem[i] = numer[i] >> d | (LAST_BITS(d, numer[i+1]) << (DIGIT_BITS-d));
        rem[denom.size()-1] = numer[denom.size()-1] >> d;
    }
}

bool mpn_manager::div_1(mpn_sbuffer & numer, mpn_digit const denom,
                        mpn_digit * quot) const {
    mpn_double_digit q_hat, temp, ms;
    mpn_digit borrow;

    for (unsigned j = numer.size()-1; j > 0; j--) {
        temp = (((mpn_double_digit)numer[j]) << DIGIT_BITS) | ((mpn_double_digit)numer[j-1]);
        q_hat = temp / (mpn_double_digit) denom;
        if (q_hat >= BASE) {
            UNREACHABLE(); // is this reachable with normalized v?
        }
        SASSERT(q_hat < BASE);
        ms = temp - (q_hat * (mpn_double_digit) denom);
        borrow = ms > temp;
        numer[j-1] = (mpn_digit) ms;
        numer[j] = ms >> DIGIT_BITS;
        quot[j-1] = (mpn_digit) q_hat;
        if (borrow) {
            quot[j-1]--;
            numer[j] = numer[j-1] + denom;
        }
        TRACE(mpn_div1, 
              mpn_double_digit r_hat = temp % (mpn_double_digit) denom;
              tout << "j=" << j << " q_hat=" << q_hat << " r_hat=" << r_hat;
              tout << " ms=" << ms;
              tout << " new numer="; display_raw(tout, numer.data(), numer.size());
              tout << " borrow=" << borrow;
              tout << std::endl; );
    }

    return true; // return rem != 0?
}

bool mpn_manager::div_n(mpn_sbuffer & numer, mpn_sbuffer const & denom,
                        mpn_digit * quot, mpn_digit * rem,
                        mpn_sbuffer & ms, mpn_sbuffer & ab) const {
    SASSERT(denom.size() > 1);

    // This is essentially Knuth's Algorithm D.
    unsigned m = numer.size() - denom.size();
    unsigned n = denom.size();

    SASSERT(numer.size() == m+n);

    ms.resize(n+1);
    
    mpn_double_digit q_hat, temp, r_hat;
    mpn_digit borrow;

    for (unsigned j = m; j-- > 0; ) {
        temp = (((mpn_double_digit)numer[j+n]) << DIGIT_BITS) | ((mpn_double_digit)numer[j+n-1]);
        q_hat = temp / (mpn_double_digit) denom[n-1];
        r_hat = temp % (mpn_double_digit) denom[n-1];
        recheck:
        if (q_hat >= BASE || 
            ((q_hat * denom[n-2]) > ((r_hat << DIGIT_BITS) + numer[j+n-2]))) {
                q_hat--;
                r_hat += denom[n-1];
                if (r_hat < BASE) goto recheck;
        }
        SASSERT(q_hat < BASE);        
        // Replace numer[j+n]...numer[j] with 
        // numer[j+n]...numer[j] - q * (denom[n-1]...denom[0])
        mpn_digit q_hat_small = (mpn_digit)q_hat;
        mul(&q_hat_small, 1, denom.data(), n, ms.data());
        sub(&numer[j], n+1, ms.data(), n+1, &numer[j], &borrow);
        quot[j] = q_hat_small;
        if (borrow) {
            quot[j]--;
            ab.resize(n+2);
            unsigned real_size;
            add(denom.data(), n, &numer[j], n+1, ab.data(), n+2, &real_size);
            for (unsigned i = 0; i < n+1; ++i)
                numer[j+i] = ab[i];
        }
        TRACE(mpn_div, tout << "q_hat=" << q_hat << " r_hat=" << r_hat;
                         tout << " ms="; display_raw(tout, ms.data(), n);
                         tout << " new numer="; display_raw(tout, numer.data(), m+n+1);
                         tout << " borrow=" << borrow;
                         tout << std::endl; );
    }
    
    return true; // return rem != 0?
}

namespace {
constexpr uint32_t TO_STRING_BASE_1E9 = 1000000000u;

constexpr char DEC_DIGITS_200[201] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

inline char * emit_u32_unpadded(uint32_t v, char * dst, char * end) {
    char tmp[10];
    char * p = tmp + 10;
    while (v >= 100) {
        uint32_t q = v / 100;
        unsigned r = static_cast<unsigned>((v - q * 100) * 2);
        v = q;
        *--p = DEC_DIGITS_200[r + 1];
        *--p = DEC_DIGITS_200[r];
    }
    if (v >= 10) {
        unsigned r = static_cast<unsigned>(v * 2);
        *--p = DEC_DIGITS_200[r + 1];
        *--p = DEC_DIGITS_200[r];
    }
    else {
        *--p = static_cast<char>('0' + v);
    }
    size_t len = static_cast<size_t>((tmp + 10) - p);
    size_t avail = static_cast<size_t>(end - dst);
    if (len > avail) len = avail;
    if (len) std::memcpy(dst, p, len);
    return dst + len;
}

inline char * emit_u32_9digits(uint32_t v, char * dst, char * end) {
    char tmp[9];
    uint32_t hi = v / 10000;
    uint32_t lo = v - hi * 10000;
    uint32_t hi2 = hi / 100;
    uint32_t p2 = (hi - hi2 * 100) * 2;
    uint32_t d8 = hi2 / 100;
    uint32_t p1 = (hi2 - d8 * 100) * 2;
    uint32_t lo1 = lo / 100;
    uint32_t p4 = (lo - lo1 * 100) * 2;
    uint32_t p3 = lo1 * 2;
    char * out = (end - dst >= 9) ? dst : tmp;
    out[0] = static_cast<char>('0' + d8);
    std::memcpy(out + 1, DEC_DIGITS_200 + p1, 2);
    std::memcpy(out + 3, DEC_DIGITS_200 + p2, 2);
    std::memcpy(out + 5, DEC_DIGITS_200 + p3, 2);
    std::memcpy(out + 7, DEC_DIGITS_200 + p4, 2);
    if (out == dst) return dst + 9;
    size_t avail = static_cast<size_t>(end - dst);
    if (avail) std::memcpy(dst, tmp, avail);
    return dst + avail;
}
} // namespace

char * mpn_manager::to_string(mpn_digit const * a, unsigned lng, char * buf, unsigned lbuf) const {
    SASSERT(buf && lbuf > 0);
    TRACE(mpn_to_string, tout << "[mpn] to_string "; display_raw(tout, a, lng); tout << " == "; );
    if (!buf || lbuf == 0)
        return buf;

    char * end = buf + (lbuf - 1);
    unsigned cur_len = lng;
    while (cur_len > 0 && a[cur_len - 1] == 0)
        --cur_len;

    if (cur_len == 0) {
        if (lbuf >= 2) { buf[0] = '0'; buf[1] = '\0'; }
        else { buf[0] = '\0'; }
    }
    else if (cur_len == 1) {
        char * p = emit_u32_unpadded(a[0], buf, end);
        *p = '\0';
    }
    else if (cur_len == 2) {
        uint64_t v = (static_cast<uint64_t>(a[1]) << 32) | a[0];
        uint64_t q1 = v / TO_STRING_BASE_1E9;
        uint32_t c0 = static_cast<uint32_t>(v - q1 * TO_STRING_BASE_1E9);
        char * p = buf;
        if (q1 >= TO_STRING_BASE_1E9) {
            uint64_t c2 = q1 / TO_STRING_BASE_1E9;
            uint32_t c1 = static_cast<uint32_t>(q1 - c2 * TO_STRING_BASE_1E9);
            p = emit_u32_unpadded(static_cast<uint32_t>(c2), p, end);
            p = emit_u32_9digits(c1, p, end);
            p = emit_u32_9digits(c0, p, end);
        }
        else {
            p = emit_u32_unpadded(static_cast<uint32_t>(q1), p, end);
            p = emit_u32_9digits(c0, p, end);
        }
        *p = '\0';
    }
    else {
        constexpr unsigned STACK_LIMBS = 64;
        constexpr unsigned STACK_CHUNKS = 72;
        mpn_digit stack_tmp[STACK_LIMBS];
        mpn_digit stack_chunks[STACK_CHUNKS];
        mpn_digit * tmp = stack_tmp;
        mpn_digit * chunks = stack_chunks;
        mpn_digit * heap = nullptr;
        if (cur_len > STACK_LIMBS) {
            size_t max_chunks = static_cast<size_t>(cur_len) + (static_cast<size_t>(cur_len) >> 3) + 2;
            heap = static_cast<mpn_digit *>(memory::allocate((static_cast<size_t>(cur_len) + max_chunks) * sizeof(mpn_digit)));
            tmp = heap;
            chunks = heap + cur_len;
        }
        std::memcpy(tmp, a, sizeof(mpn_digit) * cur_len);

        size_t nchunks = 0;
        while (cur_len > 1 || tmp[0] >= TO_STRING_BASE_1E9) {
            uint64_t rem = 0;
            for (unsigned i = cur_len; i-- > 0; ) {
                uint64_t cur = (rem << 32) | tmp[i];
                uint64_t q = cur / TO_STRING_BASE_1E9;
                tmp[i] = static_cast<mpn_digit>(q);
                rem = cur - q * TO_STRING_BASE_1E9;
            }
            chunks[nchunks++] = static_cast<mpn_digit>(rem);
            while (cur_len > 0 && tmp[cur_len - 1] == 0)
                --cur_len;
        }
        SASSERT(cur_len == 1 && tmp[0] > 0 && tmp[0] < TO_STRING_BASE_1E9);

        char * p = emit_u32_unpadded(tmp[0], buf, end);
        for (size_t i = nchunks; i-- > 0 && p < end; )
            p = emit_u32_9digits(chunks[i], p, end);
        *p = '\0';
        if (heap)
            memory::deallocate(heap);
    }

    TRACE(mpn_to_string, tout << buf << std::endl; );

    return buf;
}

void mpn_manager::display_raw(std::ostream & out, mpn_digit const * a, unsigned lng) const {
    out << "[";
    for (unsigned i = lng; i-- > 0; ) { out << a[i]; if (i != 0) out << "|"; }
    out << "]";
}

void mpn_manager::trace(mpn_digit const * a, unsigned lnga, 
                        mpn_digit const * b, unsigned lngb, 
                        const char * op) const {
#ifdef Z3DEBUG
    char char_buf[4096];
    TRACE(mpn, tout << "[mpn] " << to_string(a, lnga, char_buf, sizeof(char_buf));
                 tout << " " << op << " " << to_string(b, lngb, char_buf, sizeof(char_buf));
                 tout << " == "; );
#endif
}

void mpn_manager::trace(mpn_digit const * a, unsigned lnga) const {
#ifdef Z3DEBUG
    char char_buf[4096];
    TRACE(mpn, tout << to_string(a, lnga, char_buf, sizeof(char_buf)); );
#endif
}

void mpn_manager::trace_nl(mpn_digit const * a, unsigned lnga) const {
#ifdef Z3DEBUG
    char char_buf[4096];
    TRACE(mpn, tout << to_string(a, lnga, char_buf, sizeof(char_buf)) << std::endl; );
#endif
}
