"""Exact zero-float rational and integer verification for the
Reeves-Farr-Blundell-Gallagher-Fink (2016) bricklayer graph conjecture.

Author: Lluis Eriksson
License: MIT

Strict zero-float policy:
- AST audit verifies (0, 0, 0): zero float literals, zero float/complex calls,
  and zero floating-point library imports across verify_zero_float.py and
  certificates.py.
- All logarithms are bracketed by exact rational artanh series with proved
  geometric tail bounds (asserting 0 < x < 1 on every call).
- All 68 base-case spectral bounds are certified by positive integer
  Collatz-Wielandt vectors verified directly against BOTH the exact orbit
  quotient matrix Q_{n,a} AND the full adjacency matrix A(G_{n,a}) in pure
  integer arithmetic, combined with pure integer exponentiation
  a**p < M**(q*(a-1)).
"""

import ast
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certificates import CERTIFICATES


def ln_rat_bounds(r: Fraction, terms: int = 20):
    """Return exact rational interval (lo, hi) containing ln(r) for r > 1.

    Uses ln(r) = 2 * sum_{m=0}^{inf} x^{2m+1} / (2m+1) where x = (r-1)/(r+1).
    Asserts 0 < x < 1 and bounds the tail rigorously by the geometric series:
      0 < tail < 2 * x^{2*terms+1} / ((2*terms + 1) * (1 - x^2)).
    """
    if not isinstance(r, Fraction):
        r = Fraction(r)
    assert r > 1, f"Expected r > 1, got {r}"
    x = (r - 1) / (r + 1)
    assert x > 0 and x < 1, f"Series parameter out of range: x={x}"
    x2 = x * x
    xp = x
    s = Fraction(0, 1)
    for m in range(terms):
        s += xp / (2 * m + 1)
        xp *= x2
    lo = 2 * s
    tail_ub = 2 * xp / ((2 * terms + 1) * (1 - x2))
    hi = lo + tail_ub
    assert lo > 0 and lo < hi
    return lo, hi


def ln_int_bounds(k: int, terms: int = 24):
    """Exact rational interval (lo, hi) for ln(k) for small integers k >= 2."""
    if k == 2:
        return ln_rat_bounds(Fraction(2, 1), terms)
    if k == 3:
        lo2, hi2 = ln_rat_bounds(Fraction(2, 1), terms)
        lo32, hi32 = ln_rat_bounds(Fraction(3, 2), terms)
        return lo2 + lo32, hi2 + hi32
    if k == 4:
        lo2, hi2 = ln_rat_bounds(Fraction(2, 1), terms)
        return 2 * lo2, 2 * hi2
    if k == 5:
        lo4, hi4 = ln_int_bounds(4, terms)
        lo54, hi54 = ln_rat_bounds(Fraction(5, 4), terms)
        return lo4 + lo54, hi4 + hi54
    if k == 6:
        lo2, hi2 = ln_int_bounds(2, terms)
        lo3, hi3 = ln_int_bounds(3, terms)
        return lo2 + lo3, hi2 + hi3
    if k == 7:
        lo2, hi2 = ln_int_bounds(2, terms)
        lo87, hi87 = ln_rat_bounds(Fraction(8, 7), terms)
        return 3 * lo2 - hi87, 3 * hi2 - lo87
    return ln_rat_bounds(Fraction(k, 1), terms)


def kappa_bounds(a: int, terms: int = 24):
    """Exact rational interval (lo, hi) for kappa(a) = (a-1)/(a * ln(a))."""
    ln_lo, ln_hi = ln_int_bounds(a, terms)
    c = Fraction(a - 1, a)
    return c / ln_hi, c / ln_lo


def L_bounds(q: int, t: Fraction, terms: int = 24):
    """Exact rational interval (lo, hi) for L(q, t) where 0 <= t < 1.

    L(q, 0) = 1/ln(1 + 1/q) - q;
    L(q, t) = (1-t)/ln(1 + (1-t)/(q+t)) - t/ln(1 + t/q) for 0 < t < 1.
    """
    if t == 0:
        ln_lo, ln_hi = ln_rat_bounds(Fraction(q + 1, q), terms)
        return Fraction(1, 1) / ln_hi - q, Fraction(1, 1) / ln_lo - q
    r1 = Fraction(q + 1, 1) / (q + t)
    r2 = (q + t) / Fraction(q, 1)
    ln1_lo, ln1_hi = ln_rat_bounds(r1, terms)
    ln2_lo, ln2_hi = ln_rat_bounds(r2, terms)
    lo = (1 - t) / ln1_hi - t / ln2_lo
    hi = (1 - t) / ln1_lo - t / ln2_hi
    return lo, hi


def verify_regime_I_analytic():
    """Verify all Regime I (a >= 5) Rayleigh-Jensen separation inequalities."""
    results = {}

    # 1. a >= 7: L(1, 0^+) > kappa(7) >= kappa(a) for all a >= 7
    L10_lo, L10_hi = L_bounds(1, Fraction(0, 1), 24)
    k7_lo, k7_hi = kappa_bounds(7, 24)
    assert L10_lo > k7_hi, f"a>=7 threshold failed: {L10_lo} <= {k7_hi}"
    results["a>=7_L(1,0)_lo"] = L10_lo
    results["kappa(7)_hi"] = k7_hi

    # 2. a = 6:
    L20_lo, _ = L_bounds(2, Fraction(0, 1), 24)
    _, k6_hi = kappa_bounds(6, 24)
    assert L20_lo > k6_hi, f"a=6 q>=2 failed: {L20_lo} <= {k6_hi}"
    L1_13_lo, _ = L_bounds(1, Fraction(1, 3), 24)
    assert L1_13_lo > k6_hi, f"a=6 q=1 r>=2 failed: {L1_13_lo} <= {k6_hi}"
    assert 6 ** 27 < 7 ** 25, "6^27 < 7^25 failed"
    z6 = Fraction(27, 5)
    R16 = Fraction(1, 6) * (Fraction(1, 1) / (z6 - 5) + Fraction(5, 1) / (z6 + 1))
    assert R16 == Fraction(35, 64) and R16 < z6, f"R16 check failed: {R16}"
    results["a=6_L(2,0)_lo"] = L20_lo
    results["a=6_L(1,1/3)_lo"] = L1_13_lo
    results["kappa(6)_hi"] = k6_hi

    # 3. a = 5:
    _, k5_hi = kappa_bounds(5, 28)
    L29_lo, _ = L_bounds(29, Fraction(0, 1), 28)
    assert L29_lo > k5_hi, f"a=5 q>=29 failed: {L29_lo} <= {k5_hi}"
    for q in range(17, 29):
        lo, _ = L_bounds(q, Fraction(1, 5), 24)
        assert lo > k5_hi, f"a=5 q={q} t=1/5 failed"
    for q in range(5, 17):
        lo, _ = L_bounds(q, Fraction(2, 5), 24)
        assert lo > k5_hi, f"a=5 q={q} t=2/5 failed"
    for q in range(1, 5):
        lo, _ = L_bounds(q, Fraction(3, 5), 24)
        assert lo > k5_hi, f"a=5 q={q} t=3/5 failed"
    results["a=5_L(29,0)_lo"] = L29_lo
    results["kappa(5)_hi"] = k5_hi
    return results


def verify_regime_II_resolvent():
    """Verify Regime II (a in {2, 3, 4}) analytic resolvent boundary conditions."""
    results = {}
    for a in (2, 3, 4):
        ln_lo, ln_hi = ln_int_bounds(a, 24)
        # Condition (4) at d = 3 (monotone for all d >= 3)
        d4 = 3
        R_ub = (Fraction(a, 1) + Fraction(1, a ** d4)) * ln_hi / (a - 1) + Fraction(1, a)
        rhs4 = Fraction(d4 * (a - 1), 1)
        assert R_ub < rhs4, f"Cond(4) failed for a={a}: {R_ub} >= {rhs4}"

        # Condition (3) at d = 5 (monotone for all d >= 5)
        d3 = 5
        x = Fraction(1, a ** (d3 - 1))
        delta_max_hi = Fraction(a - 1, 1) / ln_lo * x / (1 - x)
        assert delta_max_hi < a, f"delta_max >= a for a={a}"
        E1_ub = Fraction(a, (d3 + 1) * (a - 1))
        E2_ub = Fraction(a * a, (d3 + 1) * (d3 + 2) * (a - 1) * (a - 1))
        P1 = Fraction(d3 * (a - 1), a ** d3)
        S_ub = (E1_ub + 2 * E2_ub + P1 / 6) / (a - delta_max_hi)
        rhs3_lb = ln_lo / (a * (a - 1)) * (1 - x)
        assert S_ub < rhs3_lb, f"Cond(3) failed for a={a}: {S_ub} >= {rhs3_lb}"
        results[a] = (R_ub, rhs4, S_ub, rhs3_lb)
    return results


def build_orbit_partition_and_quotient(n: int, a: int):
    """Construct the exact coordinate-symmetry orbit partition of V(G_{n,a}) = {0..n-1}
    and its exact integer equitable quotient matrix Q_{n,a}.
    """
    c = []
    t = n
    while t > 0:
        c.append(t % a)
        t //= a
    L = len(c)
    sizes_per_j = []
    for j in range(L):
        s = {}
        if c[j] > 0:
            s[0] = c[j]
        s[1] = 1
        if c[j] < a - 1:
            s[2] = a - 1 - c[j]
        sizes_per_j.append(s)

    orbits = []

    def gen(j, prefix, cmp_so_far):
        if j < 0:
            if cmp_so_far == -1:
                orbits.append(tuple(prefix))
            return
        for tp in sorted(sizes_per_j[j].keys()):
            if cmp_so_far == 0:
                if tp > 1:
                    continue
                ncmp = -1 if tp == 0 else 0
            else:
                ncmp = -1
            gen(j - 1, prefix + [tp], ncmp)

    gen(L - 1, [], 0)
    orb_idx = {o: i for i, o in enumerate(orbits)}
    m = len(orbits)
    Q = [[0] * m for _ in range(m)]
    for i, o in enumerate(orbits):
        for k, tp in enumerate(o):
            j = L - 1 - k
            Q[i][i] += sizes_per_j[j][tp] - 1
            for tp2, sz2 in sizes_per_j[j].items():
                if tp2 == tp:
                    continue
                o2 = list(o)
                o2[k] = tp2
                o2_t = tuple(o2)
                if o2_t in orb_idx:
                    Q[i][orb_idx[o2_t]] += sz2

    v_to_orb = []
    for u in range(n):
        tmp = u
        digs = [0] * L
        for j in range(L):
            digs[j] = tmp % a
            tmp //= a
        sig = []
        for k in range(L):
            j = L - 1 - k
            d = digs[j]
            if d < c[j]:
                sig.append(0)
            elif d == c[j]:
                sig.append(1)
            else:
                sig.append(2)
        v_to_orb.append(orb_idx[tuple(sig)])

    return Q, v_to_orb, L


def verify_single_certificate(a: int, cert, verify_full_graph: bool = True):
    """Verify one exact integer Collatz-Wielandt certificate (seg, m_lo, n_hi, M, p, q, v)."""
    seg, m_lo, n_hi, M_target, p_cert, q_cert, v = cert
    assert n_hi >= m_lo >= 2
    assert p_cert > 0 and q_cert > 0
    assert all(isinstance(x, int) and x > 0 for x in v), "Certificate vector must be positive integers"

    Q, v_to_orb, L = build_orbit_partition_and_quotient(n_hi, a)
    m = len(Q)
    assert len(v) == m, f"Dimension mismatch for a={a}, n={n_hi}: {len(v)} != {m}"

    Qv = [sum(Q[i][j] * v[j] for j in range(m)) for i in range(m)]
    for i in range(m):
        assert q_cert * Qv[i] <= p_cert * v[i], (
            f"CW quotient check failed for a={a}, n={n_hi}, row={i}: "
            f"{q_cert * Qv[i]} > {p_cert * v[i]}"
        )

    if verify_full_graph:
        v_full = [v[v_to_orb[u]] for u in range(n_hi)]
        for u in range(n_hi):
            acc = 0
            tmp = u
            p_pow = 1
            for _ in range(L):
                d = tmp % a
                tmp //= a
                base = u - d * p_pow
                for d2 in range(a):
                    if d2 == d:
                        continue
                    w = base + d2 * p_pow
                    if w < n_hi:
                        acc += v_full[w]
                p_pow *= a
            assert acc == Qv[v_to_orb[u]], (
                f"Equitability mismatch for a={a}, n={n_hi}, u={u}: {acc} != {Qv[v_to_orb[u]]}"
            )
            assert q_cert * acc <= p_cert * v_full[u]

    assert a ** p_cert < M_target ** (q_cert * (a - 1)), (
        f"Log inequality failed for a={a}, n={n_hi}, M={M_target}, p={p_cert}, q={q_cert}"
    )


def verify_all_certificates(verify_full_graph: bool = True):
    """Verify all 68 base-case certificates AND gap-free interval coverage."""
    total = 0
    for a in (2, 3, 4):
        certs = CERTIFICATES[a]
        covered_main = set()
        covered_strong = set()
        for cert in certs:
            verify_single_certificate(a, cert, verify_full_graph=verify_full_graph)
            seg, m_lo, n_hi, M_target, _, _, _ = cert
            if seg == "main":
                assert M_target == m_lo
                for n in range(m_lo, n_hi + 1):
                    if n != a * a:
                        covered_main.add(n)
            elif seg == "strong":
                assert M_target == m_lo - 1
                for n in range(m_lo, n_hi + 1):
                    covered_strong.add(n)
            else:
                raise AssertionError(f"Unknown segment {seg}")
            total += 1

        expected_main = {n for n in range(a + 1, a ** 3) if n != a * a}
        expected_strong = set(range(a ** 3 + 2, a ** 4))
        assert expected_main.issubset(covered_main), (
            f"a={a} missing main coverage: {sorted(expected_main - covered_main)}"
        )
        assert expected_strong.issubset(covered_strong), (
            f"a={a} missing strong coverage: {sorted(expected_strong - covered_strong)}"
        )

    expected_a5 = {
        6, 7, 11, 12, 16, 17, 21, 22,
        26, 31, 36, 41, 46, 51, 56, 61, 66, 71, 76, 81,
    }
    covered_a5 = set()
    for cert in CERTIFICATES[5]:
        verify_single_certificate(5, cert, verify_full_graph=verify_full_graph)
        seg, m_lo, n_hi, M_target, _, _, _ = cert
        assert seg == "a5_exception" and m_lo == n_hi == M_target
        covered_a5.add(n_hi)
        total += 1
    assert covered_a5 == expected_a5, f"a=5 mismatch: {covered_a5 ^ expected_a5}"
    assert total == 68
    return total


def ast_zero_float_audit(paths):
    """Return (float_literals, float_calls, float_imports) across source files."""
    forbidden_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "flint"}
    forbidden_calls = {"float", "complex"}
    n_lit = 0
    n_call = 0
    n_imp = 0
    for path in paths:
        with open(path, "r", encoding="utf-8") as fp:
            tree = ast.parse(fp.read(), filename=path)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                n_lit += 1
            elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                if node.func.id in forbidden_calls:
                    n_call += 1
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in forbidden_modules:
                        n_imp += 1
            elif isinstance(node, ast.ImportFrom) and node.module:
                if node.module.split(".")[0] in forbidden_modules:
                    n_imp += 1
    return (n_lit, n_call, n_imp)


def frac_trunc_decimal(val: Fraction, digits: int = 10) -> str:
    """Format nonnegative Fraction truncated to `digits` decimal places without floats."""
    assert val >= 0
    scale = 10 ** digits
    scaled = (val.numerator * scale) // val.denominator
    return f"{scaled // scale}.{scaled % scale:0{digits}d}"


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    audit = ast_zero_float_audit([
        os.path.join(here, "verify_zero_float.py"),
        os.path.join(here, "certificates.py"),
    ])
    assert audit == (0, 0, 0), f"Zero-float AST audit failed: {audit}"
    print(f"AST_ZERO_FLOAT_AUDIT: {audit} PASS")

    r1 = verify_regime_I_analytic()
    print("REGIME_I_ANALYTIC: PASS")
    for k, v in r1.items():
        print(f"  {k} = {frac_trunc_decimal(v, 10)}")

    r2 = verify_regime_II_resolvent()
    print("REGIME_II_RESOLVENT: PASS")
    for a, (r_ub, rhs4, s_ub, rhs3) in r2.items():
        print(
            f"  a={a}: R_ub(3)={frac_trunc_decimal(r_ub, 6)} < {rhs4} | "
            f"S_ub(5)={frac_trunc_decimal(s_ub, 6)} < rhs_lb(5)={frac_trunc_decimal(rhs3, 6)}"
        )

    total = verify_all_certificates(verify_full_graph=True)
    print(f"BASE_CERTIFICATES: {total}/68 PASS (full-graph equitability + CW + integer exp)")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
