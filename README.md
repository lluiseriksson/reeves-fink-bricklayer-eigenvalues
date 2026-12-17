# Complete Resolution of the Conjecture of Reeves, Farr, Blundell, Gallagher, and Fink on Principal Eigenvalues of a-ary Bricklayer's Graphs

**Author:** Lluis Eriksson  
**License:** MIT

## Main Theorem

For every integer alphabet size $a \ge 2$ and every integer $n \ge 1$, the principal adjacency eigenvalue $\lambda_{n,a}$ of the $a$-ary bricklayer's graph $G_{n,a}$ (the induced subgraph of the Hamming graph $H_{d,a} = (K_a)^{\Box d}$ on $\{0, 1, \dots, n-1\}$) satisfies

$$\lambda_{n,a} \le (a - 1)\log_a n,$$

with equality if and only if $n = a^d$ for some integer $d \ge 0$.

This resolves unconditionally the open conjecture of T. Reeves, R. S. Farr, J. Blundell, A. Gallagher, and T. M. A. Fink (*Discrete Mathematics* **339**(4), 2016, pp. 1283 to 1290; `arXiv:1504.03065v2`).

## Repository Structure

- `paper/main.tex` and `paper/main.pdf`: Complete self-contained manuscript including all $68$ exact integer Collatz-Wielandt certificates in Appendix A.
- `verify/certificates.py`: Pure integer data for all $68$ base-case certificates ($a \in \{2, 3, 4, 5\}$).
- `verify/verify_zero_float.py`: Exact rational and integer verifier with AST `(0, 0, 0)` zero-float self-audit, exact rational $\operatorname{artanh}$-series logarithm brackets, full-graph equitability checks, Collatz-Wielandt integer inequalities, and pure integer exponentiation $a^p < M^{q(a-1)}$.
- `verify/hp_check.py`: Independent $55$-digit `mpmath` cross-check (`HP_ALL_PASS`).
- `verify/check_tex_parity.py`: Digit-for-digit parity audit between `paper/main.tex` and `verify/verify_zero_float.py` + `verify/certificates.py`.
- `tests/test_verification.py`: `pytest -W error` suite including adversarial negative controls.
- `lean/`: Lean 4.36.0 (`Init`-only, `-DwarningAsError=true`) formalization of the $2 \times 2$ sum-of-squares positivity and determinant identities, general-dimension Collatz-Wielandt upper bound, reciprocal two-term bound, abstract Regime I quotient-contraction induction, abstract Regime II $a$-ary staircase induction, and exact integer base certificates (`AuditAxioms.lean` confirms all axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$).

## Reproduction

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
python3 verify/check_tex_parity.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```
