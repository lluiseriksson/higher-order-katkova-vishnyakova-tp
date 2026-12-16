# Sharp Higher-Order Katkova-Vishnyakova Criteria for Total Positivity via Gauge-Renormalized Octahedron Recurrences

**Author:** Lluis Eriksson  
**License:** MIT

## Main Results

We provide a sharp affirmative resolution of AIM Problem List `totalpos` Problem 1.65 (higher-order extension of the Katkova-Vishnyakova 2006 local-to-global total positivity theorem, posed by Charles R. Johnson and Steven Karp) across all orders $2 \le k \le s \le \min(p, q)$ within the two-parameter family of two-level contiguous-minor cross-ratio criteria:

1. **Exact Two-Level Sufficiency (Theorem 1.1):** For any strictly $\mathrm{TP}_{k-1}$ matrix $A \in \mathbb{R}^{p \times q}$ and any exponent pair $(\alpha, \beta)$ in the closed cone $\mathcal{C} = \{(\alpha,\beta) \in \mathbb{R}^2 : \alpha \ge 0,\; \beta \ge 0,\; \alpha + \beta \ge 1\}$, the two-level weighted excess condition
   $$R^{(k-1)}_{i,j}(A) - 1 \;\ge\; \mu_*(s,k)\,\bigl(R^{(k-2)}_{i,j}(A)\bigr)^{\alpha}\bigl(R^{(k-2)}_{i+1,j+1}(A)\bigr)^{\beta}$$
   with $\mu_*(s,k) = 4\cos^2(\pi/(s-k+3)) - 1$ (and its multiplicative counterpart with $\lambda_*(s,k) = 4\cos^2(\pi/(s-k+3))$) implies that $A$ is strictly $\mathrm{TP}_s$ for all $s \ge k + 1$ (with strict inequality required at the boundary $s = k$), uniformly with $\mu_* = 3$ and $\lambda_* = 4$ for all matrix sizes.
2. **Exact Sharpness (Theorem 1.2):** For every $2 \le k < s \le \min(p,q)$, every $(\alpha,\beta) \in \mathbb{R}^2$, and every $\varepsilon > 0$, a $(k-2)$-fold iterated integral lift $\mathcal{L}_\varepsilon(T) = S \operatorname{diag}(1, \varepsilon T) S^T$ of a bounded Toeplitz matrix yields an exact-rational strictly $\mathrm{TP}_{s-1}$ matrix beating $\mu_*(s,k) - \varepsilon$ and $\lambda_*(s,k) - \varepsilon$ with $\det A_{[1,s],[1,s]} < 0$.
3. **Complete Exponent Obstruction and Dodgson-TP Separation (Theorem 1.3):** For every $3 \le k < s \le \min(p,q)$, every $(\alpha,\beta) \in \mathbb{R}^2 \setminus \mathcal{C}$, and every $\Lambda > 0$, there exists a strictly $\mathrm{TP}_k$ matrix satisfying both weighted criteria with constant $\Lambda$ yet failing $\mathrm{TP}_{k+1}$. In particular, for $(\alpha,\beta) = (0,0)$ and any $\Lambda \ge 4$, the $(k-1)$-th Dodgson condensed matrix $M^{(k-1)}(A)$ can itself be strictly $\mathrm{TP}$ with all $2 \times 2$ cross-ratios exceeding $\Lambda$ while $\det(A) < 0$.

## Five-Layer Verification Suite

1. `verify/verify_zero_float.py`: AST `(0, 0, 0)` exact-rational (`fractions.Fraction`) and 80-digit `flint.arb` ball-arithmetic verification of Cassini identities, minimal polynomials, 10 exact-rational sharpness witnesses, unweighted/subcritical/negative-exponent obstruction witnesses, and Desnanot-Jacobi/octahedron identities.
2. `verify/hp_check.py`: Independent 100-digit `mpmath` cross-check (`HP_ALL_PASS`), including 14 sharpness witnesses up to $n = 7$ and 1,000 randomized stress tests.
3. `verify/check_constants.py`: Automated parity audit verifying every threshold, table entry, canonical author branding, zero-dash prose compliance, and Lean declaration mapping against `paper/main.tex`.
4. `tests/test_verification.py`: `pytest -W error` suite (10 tests) enforcing AST `(0, 0, 0)` and adversarial negative controls.
5. `lean/HigherOrderKV.lean` and `lean/AuditAxioms.lean`: Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, all 17 audited declarations using only standard axioms subset of `{propext, Quot.sound}`). The full algebraic induction engine of Theorem 1.1 is formalized universally over an abstract linearly ordered field `OrderedField F` (instantiating $\mathbb{R}$ directly at irrational $c = 2\cos(\pi/(L+1))$, irrational $U_m$, and arbitrary real positive gauge profiles), with consistency certified by the constructive rational quotient model `RatQ`, alongside universal integer determinant/lift identities and 3 kernel-checked integer witnesses.

## Reproduction

```bash
python -m pip install python-flint mpmath pytest
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/check_constants.py
pytest -W error -v tests/test_verification.py
cd lean && lake build
```
