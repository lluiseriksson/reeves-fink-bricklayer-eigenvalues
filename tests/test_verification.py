"""Pytest verification suite with adversarial negative controls for the
Reeves-Farr-Blundell-Gallagher-Fink (2016) bricklayer graph conjecture.

Author: Lluis Eriksson
License: MIT
"""

import math
import os
import sys
from fractions import Fraction
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "verify"))

import verify_zero_float as vzf
import hp_check
from certificates import CERTIFICATES


def test_ast_zero_float():
    audit = vzf.ast_zero_float_audit([
        os.path.join(ROOT, "verify", "verify_zero_float.py"),
        os.path.join(ROOT, "verify", "certificates.py"),
    ])
    assert audit == (0, 0, 0)


def test_regime_I_and_II_exact():
    r1 = vzf.verify_regime_I_analytic()
    assert r1["a>=7_L(1,0)_lo"] > r1["kappa(7)_hi"]
    r2 = vzf.verify_regime_II_resolvent()
    assert set(r2.keys()) == {2, 3, 4}


def test_all_68_certificates_exact_full_graph():
    assert vzf.verify_all_certificates(verify_full_graph=True) == 68


def test_hp_50_digit_cross_check():
    hp_check.check_regime_I()
    hp_check.check_regime_II_resolvent()
    hp_check.check_all_68_certificates_50dps()


# --- Adversarial Negative Controls ---

def test_negative_control_perturbed_cw_numerator():
    """Decreasing a tight Collatz-Wielandt numerator must fail verification."""
    # Find a certificate where p_cert - 1 fails q*(Q v) <= (p-1)*v
    cert = CERTIFICATES[2][0]  # a=2, n=3, p/q = 29/20 vs sqrt(2) = 1.41421...
    seg, m_lo, n_hi, M_target, p_cert, q_cert, v = cert
    bad_cert = (seg, m_lo, n_hi, M_target, p_cert - 1, q_cert, v)
    with pytest.raises(AssertionError):
        vzf.verify_single_certificate(2, bad_cert, verify_full_graph=True)


def test_negative_control_perturbed_vector_entry():
    """Corrupting a certificate vector coordinate by a large factor must fail."""
    cert = CERTIFICATES[4][-1]  # a=4, n=255
    seg, m_lo, n_hi, M_target, p_cert, q_cert, v = cert
    v_bad = list(v)
    v_bad[0] = max(1, v_bad[0] // 2)
    bad_cert = (seg, m_lo, n_hi, M_target, p_cert, q_cert, tuple(v_bad))
    with pytest.raises(AssertionError):
        vzf.verify_single_certificate(4, bad_cert, verify_full_graph=False)


def test_negative_control_zero_vector_entry_rejected():
    """Non-positive vector entry violates Collatz-Wielandt hypothesis and must fail."""
    cert = CERTIFICATES[5][0]
    seg, m_lo, n_hi, M_target, p_cert, q_cert, v = cert
    v_bad = (0,) + v[1:]
    bad_cert = (seg, m_lo, n_hi, M_target, p_cert, q_cert, v_bad)
    with pytest.raises(AssertionError):
        vzf.verify_single_certificate(5, bad_cert, verify_full_graph=False)


def test_negative_control_regime_I_sharp_threshold_a4():
    """Regime I asymptotic threshold kappa(a) < 1/2 fails strictly at a = 4."""
    k4_lo, _ = vzf.kappa_bounds(4, 24)
    _, k5_hi = vzf.kappa_bounds(5, 24)
    assert k4_lo > Fraction(1, 2)
    assert k5_hi < Fraction(1, 2)


def test_negative_control_cond3_tight_at_d4_a2():
    """At a=2, d=4, the simplified Condition (3) bound S_ub exceeds rhs_lb,
    showing d=5 is the exact analytic threshold for the two-term bound.
    """
    a, d = 2, 4
    ln_lo, ln_hi = vzf.ln_int_bounds(a, 24)
    x = Fraction(1, a ** (d - 1))
    delta_max_lo = Fraction(a - 1, 1) / ln_hi * x / (1 - x)
    E1_ub = Fraction(a, (d + 1) * (a - 1))
    E2_ub = Fraction(a * a, (d + 1) * (d + 2) * (a - 1) * (a - 1))
    P1 = Fraction(d * (a - 1), a ** d)
    S_ub_lo = (E1_ub + 2 * E2_ub + P1 / 6) / (a - delta_max_lo)
    rhs_ub = ln_hi / (a * (a - 1)) * (1 - x)
    assert S_ub_lo > rhs_ub


def test_negative_control_non_bricklayer_star_exceeds_log_bound():
    """A star subgraph K_{1, 20} inside H_{20, 2} has n = 21 vertices and
    spectral radius sqrt(20) > log_2(21), confirming the bound is specific
    to bricklayer's graphs rather than arbitrary Hamming subgraphs.
    """
    n = 21
    lam_star = math.sqrt(n - 1)
    log_bound = math.log2(n)
    assert lam_star > log_bound
