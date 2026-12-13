# Uniqueness, Real Analyticity, Exact Endpoint Asymptotics, and Certified Enclosures for the Alzer-Berg Bernstein Boundary

Companion verification repository for the complete resolution of Krasniqi's boundary-contact uniqueness conjecture (Conjecture 9.1 of `arXiv:2609.28707`) and all four accompanying open problems for the two-parameter Alzer-Berg family $F_{a,b}(x) = (1 + a/x)^{x+b}$.

## Main Results

1. **Theorem 1.1 (Boundary-contact uniqueness and strict quadratic contact on $-1 < b \le 0$):**
   For every $-1 < b \le 0$ (including $b = 0$), the optimal boundary density $D_{A(b),-b}(t)$ vanishes at a unique $t_b > 0$ with $D_{tt}(A(b),-b,t_b) > 0$. Proved via Laplace-Descartes variation diminishing across three regimes, an exact factorization of $D''_{a,c}(0)$, an algebraic tail reduction on $c \in [3/4, 1)$, and a six-point exact rational Taylor staircase paired with three degree-(4,4) Bernstein boxes (zero numerical quadrature).
2. **Theorem 1.2 (Real analyticity, exact PDE-integral identity, sharp slope bounds, and unique convexity transition):**
   Establishes real analyticity of $A(b)$ and $t_b$ across $b = 0$, proves the exact identity $D + t D' = a(\partial_c D - \partial_a D) + c e^t (1 - \int_0^t e^{-s} D(s)\,ds)$, deduces $A'(0) = 1$ identically, an exact integral formula for $A''(0) < 0$, $1 < A'(b) < j(t_b)/k(t_b) \le j(T_{\max}(b))/k(T_{\max}(b))$, the global tangent upper bound $A(b) < \alpha_* + b$ sharpening $K_0 + b$ everywhere on $(-1, 0)$, and the unique convexity transition threshold $c_* \in (0, 3/4)$.
3. **Theorem 1.3 (Exact endpoint asymptotics at $b \uparrow 0$ and $b \downarrow -1$):**
   Proves $A(b) = \alpha_* + b + \frac{1}{2}A''(0)b^2 + O(b^3)$ as $b \uparrow 0$, and $T(\varepsilon) - 3\log T(\varepsilon) + 6/T(\varepsilon) + 18/T(\varepsilon)^2 = L + O(L^{-3})$ with $t_{-1+\varepsilon} = T(\varepsilon) + O(\varepsilon L^2 \log L)$ as $\varepsilon = 1 + b \downarrow 0$, where $L = \log(1/\varepsilon)$ and $T(\varepsilon) = 2A(-1+\varepsilon)/\varepsilon$.
4. **Theorem 1.4 (Unimodality certification criterion and 50-digit enclosures):**
   Provides certified 53 to 55-digit enclosures (zero quadrature) for $\alpha_*$, $t_0$, $A''(0)$, $c_*$, the open threshold $\beta(1) = -0.68076299614094175302\ldots$, and a ten-point boundary mesh $b \in \{0, -0.1, \ldots, -0.9\}$.

## Verification Layers

- **`verify/verify_zero_float.py`**: AST `(0, 0, 0)` zero-float verifier (`fractions.Fraction` + 512-bit FLINT/Arb), emitting SHA-256 certificate `verify/certificate.json` (`b3fb8f61efdc2a9a41e943fdf2fc7639848609331b88178f41ca6bdbb33864cd`).
- **`verify/hp_check.py`**: Independent 55-digit `mpmath` and adaptive quadrature cross-check (`HP_ALL_PASS`, 29 checks).
- **`tests/test_verification.py`**: Adversarial test suite (`pytest -v -W error`, 8/8 passing).
- **`lean/AlzerBerg/`**: 49 pure-`Init` Lean 4.36.0 theorems (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms strictly contained in `{propext, Quot.sound}`, zero `Classical.choice`).
- **`paper/main.tex` & `paper/main.pdf`**: Complete manuscript compiled cleanly with zero LaTeX warnings, zero overfull boxes, and zero underfull boxes.

## Reproducing All Checks

```bash
bash run_all.sh
```

## License

MIT License (see [LICENSE](LICENSE)).
