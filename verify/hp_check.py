"""50-digit mpmath independent cross-check for the Reeves-Farr-Blundell-Gallagher-Fink
(2016) bricklayer graph conjecture resolution.

Author: Lluis Eriksson
License: MIT
"""

import os
import sys
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certificates import CERTIFICATES
from verify_zero_float import build_orbit_partition_and_quotient

mp.mp.dps = 55


def mp_kappa(a: int):
    return mp.mpf(a - 1) / (mp.mpf(a) * mp.log(a))


def mp_L(q: int, t):
    if t == 0:
        return mp.mpf(1) / mp.log(mp.mpf(q + 1) / mp.mpf(q)) - mp.mpf(q)
    qt = mp.mpf(q) + t
    return (1 - t) / mp.log(mp.mpf(q + 1) / qt) - t / mp.log(qt / mp.mpf(q))


def mp_quotient_lambda(n: int, a: int):
    """50-digit principal eigenvalue via exact symmetrized orbit quotient matrix."""
    Q, v_to_orb, _ = build_orbit_partition_and_quotient(n, a)
    m = len(Q)
    sizes = [0] * m
    for o in v_to_orb:
        sizes[o] += 1
    assert sum(sizes) == n
    D = [mp.sqrt(mp.mpf(s)) for s in sizes]
    S = mp.matrix(m, m)
    for i in range(m):
        for j in range(m):
            if Q[i][j] != 0:
                S[i, j] = mp.mpf(Q[i][j]) * D[i] / D[j]
    evals = mp.eigsy(S, eigvals_only=True)
    return max(evals)


def check_regime_I():
    # a >= 7
    L10 = mp_L(1, mp.mpf(0))
    k7 = mp_kappa(7)
    assert L10 > k7
    # a = 6
    L20 = mp_L(2, mp.mpf(0))
    L1_13 = mp_L(1, mp.mpf(1) / 3)
    k6 = mp_kappa(6)
    assert L20 > k6 and L1_13 > k6
    lam76 = mp_quotient_lambda(7, 6)
    rhs76 = 5 * mp.log(7) / mp.log(6)
    assert lam76 < mp.mpf(27) / 5 < rhs76
    # a = 5
    k5 = mp_kappa(5)
    L29 = mp_L(29, mp.mpf(0))
    assert L29 > k5
    for q in range(17, 29):
        assert mp_L(q, mp.mpf(1) / 5) > k5
    for q in range(5, 17):
        assert mp_L(q, mp.mpf(2) / 5) > k5
    for q in range(1, 5):
        assert mp_L(q, mp.mpf(3) / 5) > k5
    print(f"  L(1,0^+) = {mp.nstr(L10, 15)}, kappa(7) = {mp.nstr(k7, 15)}, margin = {mp.nstr(L10 - k7, 8)}")
    print(f"  L(2,0^+) = {mp.nstr(L20, 15)}, kappa(6) = {mp.nstr(k6, 15)}, margin = {mp.nstr(L20 - k6, 8)}")
    print(f"  L(29,0^+) = {mp.nstr(L29, 15)}, kappa(5) = {mp.nstr(k5, 15)}, margin = {mp.nstr(L29 - k5, 8)}")


def check_regime_II_resolvent():
    for a in (2, 3, 4):
        ln_a = mp.log(a)
        # Condition (4) up to d = 25
        for d in range(3, 26):
            zp = (a - 1) * mp.log(mp.mpf(a) ** d + mp.mpf(1) / a) / ln_a
            R_zp = sum(
                mp.binomial(d, k) * (mp.mpf(a - 1) ** k) / (zp - (d * (a - 1) - k * a))
                for k in range(d + 1)
            ) / (mp.mpf(a) ** d)
            R_ub = (a + mp.mpf(a) ** (-d)) * ln_a / (a - 1) + mp.mpf(1) / a
            assert R_zp < R_ub < d * (a - 1) < zp
        # Condition (3) up to d = 25
        for d in range(5, 26):
            zm = (a - 1) * mp.log(mp.mpf(a) ** d - a) / ln_a
            delta = d * (a - 1) - zm
            R_zm = sum(
                mp.binomial(d, k) * (mp.mpf(a - 1) ** k) / (zm - (d * (a - 1) - k * a))
                for k in range(d + 1)
            ) / (mp.mpf(a) ** d)
            assert R_zm < 0
            x = mp.mpf(a) ** (1 - d)
            delta_max = (a - 1) / ln_a * x / (1 - x)
            S_ub = (
                mp.mpf(a) / ((d + 1) * (a - 1))
                + 2 * mp.mpf(a * a) / ((d + 1) * (d + 2) * (a - 1) ** 2)
                + mp.mpf(d * (a - 1)) / (6 * mp.mpf(a) ** d)
            ) / (a - delta_max)
            rhs_lb = ln_a / (a * (a - 1)) * (1 - x)
            assert S_ub < rhs_lb < mp.mpf(1) / (mp.mpf(a) ** d * delta)
    print("  Regime II resolvent checks d <= 25: PASS")


def check_all_68_certificates_50dps():
    checked = 0
    for a in (2, 3, 4, 5):
        ln_a = mp.log(a)
        for seg, m_lo, n_hi, M_target, p_cert, q_cert, _ in CERTIFICATES[a]:
            lam = mp_quotient_lambda(n_hi, a)
            cw_ub = mp.mpf(p_cert) / mp.mpf(q_cert)
            rhs = (a - 1) * mp.log(M_target) / ln_a
            assert lam <= cw_ub + mp.mpf("1e-45"), f"CW violation a={a} n={n_hi}"
            assert cw_ub < rhs, f"RHS violation a={a} n={n_hi}"
            checked += 1
    assert checked == 68
    print(f"  All {checked}/68 certificates verified at 55-digit mpmath precision: PASS")


def main():
    check_regime_I()
    check_regime_II_resolvent()
    check_all_68_certificates_50dps()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
