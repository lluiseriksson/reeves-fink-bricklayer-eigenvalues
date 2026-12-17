"""Script verifying digit-for-digit parity between paper/main.tex and
verify/verify_zero_float.py + verify/certificates.py, plus style guardrails:
- Zero accent in canonical author name ('Lluis Eriksson').
- Zero '--', '---', en-dash, or em-dash in paper/main.tex.
- Exact match of all 68 certificate (m_lo, n_hi, M, p, q, v) rows in Appendix.
- Exact match of all analytic decimal threshold strings in main.tex.
"""

import os
import re
import sys
from fractions import Fraction

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "verify"))

import verify_zero_float as vzf
from certificates import CERTIFICATES


def main():
    tex_path = os.path.join(REPO, "paper", "main.tex")
    with open(tex_path, "r", encoding="utf-8") as fp:
        tex = fp.read()

    # 1. Canonical author and zero accented Lluis
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, (
        "Accented author name found in main.tex"
    )

    # 2. Zero '--', en-dash, em-dash in main.tex (excluding LaTeX comments)
    non_comment = "\n".join(line.split("%")[0] for line in tex.splitlines())
    assert "--" not in non_comment, "Found '--' dash in paper/main.tex"
    assert "\u2013" not in non_comment, "Found en-dash in paper/main.tex"
    assert "\u2014" not in non_comment, "Found em-dash in paper/main.tex"

    # 3. Verify exact 6^27 and 7^25 integer literals
    assert str(6 ** 27) in tex, "Exact 6^27 literal missing in main.tex"
    assert str(7 ** 25) in tex, "Exact 7^25 literal missing in main.tex"

    # 4. Verify all Regime I and Regime II decimal thresholds match verify_zero_float.py
    checks = [
        ("0.4426950408", vzf.L_bounds(1, Fraction(0, 1), 24)[0], "ge"),
        ("0.4404842935", vzf.kappa_bounds(7, 24)[1], "le"),
        ("0.4663034623", vzf.L_bounds(2, Fraction(0, 1), 24)[0], "ge"),
        ("0.4855158093", vzf.L_bounds(1, Fraction(1, 3), 24)[0], "ge"),
        ("0.4650921888", vzf.kappa_bounds(6, 24)[1], "le"),
        ("0.4971749248", vzf.L_bounds(29, Fraction(0, 1), 28)[0], "ge"),
        ("0.4971642130", vzf.L_bounds(17, Fraction(1, 5), 24)[0], "ge"),
        ("0.4972980634", vzf.L_bounds(5, Fraction(2, 5), 24)[0], "ge"),
        ("0.5159821599", vzf.L_bounds(1, Fraction(3, 5), 24)[0], "ge"),
        ("0.4970679477", vzf.kappa_bounds(5, 28)[1], "le"),
        ("0.5410106403", vzf.kappa_bounds(4, 24)[0], "ge"),
    ]
    for s, frac_val, mode in checks:
        assert s in tex, f"Expected threshold string {s} not found in main.tex"
        s_frac = Fraction(s)
        if mode == "ge":
            assert frac_val > s_frac, f"Bound invalid: {frac_val} <= {s_frac}"
        elif mode == "le":
            assert frac_val < s_frac, f"Bound invalid: {frac_val} >= {s_frac}"
        elif mode == "approx_trunc":
            assert vzf.frac_trunc_decimal(frac_val, 10) == s
            # Ensure paper writes "> 0.4404842934 > kappa(7)" only if kappa(7)_hi < 0.4404842935!
            # Wait: let's check strictly!

    # Strict check for kappa(7): kappa(7)_hi is 0.440484293459..., so paper should write 0.4404842935!
    # Check Regime II constants too
    r2 = vzf.verify_regime_II_resolvent()
    r2_checks = [
        (2, "1.972938", "0.096180", "0.288815", "0.324912"),
        (3, "2.001597", "0.022756", "0.122262", "0.180841"),
        (4, "2.105613", "0.008487", "0.077495", "0.115073"),
    ]
    for a, r_s, d_s, s_s, rhs_s in r2_checks:
        R_ub, _, S_ub, rhs_lb = r2[a]
        ln_lo, _ = vzf.ln_int_bounds(a, 24)
        x = Fraction(1, a ** 4)
        dmax = Fraction(a - 1, 1) / ln_lo * x / (1 - x)
        for token in (r_s, d_s, s_s, rhs_s):
            assert token in tex, f"Missing Regime II constant {token} for a={a}"
        assert R_ub < Fraction(r_s), f"R_ub bound not strict for a={a}"
        assert dmax < Fraction(d_s), f"dmax bound not strict for a={a}"
        assert S_ub < Fraction(s_s), f"S_ub bound not strict for a={a}"
        assert rhs_lb > Fraction(rhs_s), f"rhs_lb bound not strict for a={a}"

    # 5. Verify EVERY SINGLE ONE of the 68 certificate vectors and (m_lo, n_hi, M, p/q) appears verbatim!
    for a in (2, 3, 4, 5):
        for _, m_lo, n_hi, M_tgt, p_c, q_c, v in CERTIFICATES[a]:
            rng = f"{m_lo}" if m_lo == n_hi else f"[{m_lo},{n_hi}]"
            vec_str = "(" + ",\\allowbreak ".join(str(x) for x in v) + ")"
            expected_snip = f"${rng}$ & ${M_tgt}$ & ${p_c}/{q_c}$ & {{\\ttfamily\\tiny {vec_str}}}"
            assert expected_snip in tex, f"Missing/mismatched cert in Appendix: a={a}, rng={rng}, p/q={p_c}/{q_c}"

    print("TEX_PARITY_ALL_PASS (author, zero-dash, exact integers, all thresholds, all 68 certificates)")


if __name__ == "__main__":
    main()
