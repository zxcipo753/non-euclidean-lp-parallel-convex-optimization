# Parallel Convex Minimization on ℓₚ Balls

Qian Peng and Peiwei Wu · December 22, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite calculations](verify.py) · [Lean 4 formalization](LpBallsLean_4K_verified.tar.gz)

## Results

A convex function has Lipschitz constant one on the unit ball in the same norm. The algorithm selects a batch before seeing any replies from that batch. The cost is the number of adaptive rounds. The work allowance includes sequential computation between batches.

For sufficiently large fixed polynomial caps on width and work, let $\varepsilon=d^{-\alpha}$ with $0<\alpha<1/4$. Theorem 1 gives the following orders, with constants uniform in $p$ and on compact subintervals of this range of $\alpha$.

| Geometry | Adaptive rounds up to constant factors |
| --- | --- |
| $1\le p\le2$ | $\varepsilon^{-2}(1+\min\{\log d,1/(p-1)\})$ |
| $2<p<\infty$ | $\min\{\varepsilon^{-p},(d/(\varepsilon^2\log d))^{1/3}\}$ |
| Cube | $(d/(\varepsilon^2\log d))^{1/3}$ |

The reciprocal is infinite at one. On the probability simplex in $\ell_1$ the order is $\varepsilon^{-2}\log d$. For each fixed $\alpha\ge1/4$, the exponent of $d$ is $1/2$ in all these geometries. Section 8 describes the remaining logarithmic gaps.

Values at feasible points alone or subgradients at interior points alone suffice. Values permit exact subtraction of a baseline before rounding. On the simplex use relative interior points and the zero-sum representative of a subgradient. The upper algorithm gives expected error at most $\varepsilon$ and success probability at least 0.99. Lower bounds hold separately for expected error and for success probability at least $2/3$ with unrestricted local work. On the balls they allow even whole neighborhoods at arbitrary centers, with radii given in Theorem 1.

### Varying the batch size

For $0<\varepsilon\le1/2$ and integral $\log(2d/\varepsilon)\le\Lambda\le d\varepsilon^4$ set
$$
T_0=\min\{\varepsilon^{-p},(d/(\Lambda\varepsilon^2))^{1/3}\}.
$$
Omit the first term on the cube. The width–depth theorem (W) gives matching orders for $2\le p\le P$ with $P$ fixed and finite, for the cube, and uniformly for $2\le p\le\infty$ when $\varepsilon T_0^{1/p}\le 2^{-16}$. Width and sequential work per round at most $\exp(C\Lambda)$ suffice for an absolute $C$. The lower bound allows any fixed $A>0$ and width at most $\exp(A\Lambda)$. The constants in the round bounds can depend on $P$ in the bounded range and on $A$ for the lower bounds.

- For $1\le p\le2$ and $0<\varepsilon\le2^{-18}$ with the same range of $\Lambda$, Section 6.2 gives the lower bound $\Omega_A(\varepsilon^{-2}(1+\min\{\log(d\varepsilon^4/\Lambda),1/(p-1)\}))$.
- For $S=\sqrt{d/\Lambda}$, $\log(2d/\varepsilon)\le\Lambda=o(d)$ and $d^{-a_0}\le\varepsilon\le S^{-1/2}$ with fixed $a_0>0$, Section 7 gives the lower bound $\Omega_A(S(1+\log(1/(\varepsilon\sqrt S))))$ for every $p$, including infinity.

## Reading the proofs

Sections 2.3 and 2.5 implement a local minimization over predictions. For large $p$ a twelfth-moment constraint controls the shifts needed from a batch. Section 8 explains the difference between arbitrary shifts and shifts with equal absolute coordinates. Appendix A supplies the high-accuracy argument from [Parallel convex minimization at and across the accuracy threshold](https://doi.org/10.5281/zenodo.25509493).

Sections 3 and 4 bound the maximum coordinate of a comparison point by retiring coordinates. When resampling a group, the same attenuation and the same multipliers are used at both locations. Section 5 couples local replies to one fixed objective. Sections 6 and 7 choose support sizes, use predictable weights on the one-norm ball and the cube, transfer the bounds to the simplex, and extend the construction to several levels.

## Reproducing the calculations

The source includes the figure and references. Compile with Tectonic. The Python program uses the standard library and needs no data files. Either invocation runs all checks.

```sh
tectonic -X compile main.tex
python3 -W error verify.py
python3 -O verify.py
```

| Part of the argument | Scope of the program |
| --- | --- |
| Local predictions | One-dimensional affine examples of both updates in (L), power arithmetic for (S), shifted polynomial densities, derivative signs and integration on small rational examples. |
| Lower bounds | Integer parameters, walk counts, a small fourth trace moment with predictable deletion, exact attenuation examples, multiplier certificates, first-hit paths, multiplicative weights, level sums and simplex calculations. |
| Sampling limits | Discrete examples of the packing and the joint likelihood comparison in Section 8. |
| Gaussian frame | Matrix and quadrature identities, conditional products and reduced trajectories. The drift test uses the parent matrix in (A.16) with reduced parameters. Some examples cover earlier Euclidean updates. |
| Sensitivity | Small active sets, examples represented by multiplicities, and deliberately changed formulas that violate the intended inequalities. |

A failed check raises an exception. Exact examples use integers and fractions. Some numerical diagnostics use floating point. The program checks selected finite consequences, including small examples outside the size assumptions of Theorem 3. The probability estimates, uniformity and work bounds have analytic proofs. The program does not run the full optimization algorithms or measure parallel arithmetic depth.

## Lean 4 formal verification

The archive [`LpBallsLean_4K_verified.tar.gz`](LpBallsLean_4K_verified.tar.gz) (SHA-256 `18d4cd97c9abe0a537fd923a9b633e2d319c4feeaf1085f71f0bd8b794fc5193`) contains the Lean 4.35.0 formalization `NonEuclideanLpParallelLean` (60 modules, 21,997 lines, 942 audited declarations including 666 theorems, and 45 native `rfl` specification locks in `SpecGate.lean` with 15/15 deliberate proposition mutations rejected in `negative_controls.py`). It compiles with zero `sorry`, zero custom axioms, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only, passing all four independent kernel checks: `lake --wfail build` (3,290 jobs, 0 errors, 0 warnings), `leanchecker` (60 modules), `leanchecker-paranoid` (60 modules), and Rust `nanoda_bin` (58,434 exported declarations, 0 errors).

- **Proved 100% unconditionally (zero external hypotheses):** the smooth strictly convex lower-bound machinery and asymptotic lower limit in Eq. (1) for all $1 \le p \le \infty$ and $\alpha > 0$; both real-arithmetic moderate-accuracy query-round algorithms (regularized descent $S_p$ and Gaussian-smoothed local-ball acceleration with the $c_p$-weighted factor); the $5$-Lipschitz perspective extension Eq. (5) and midpoint ray-quadrature bridge across feasible value and interior subgradient interfaces; and the full two-sided dimension-exponent limit Eq. (1) for all $1 \le p \le \infty$ and $0 < \alpha \le 1/4$ under both oracle interfaces and both success guarantees (`theorem_1_unconditional_le_quarter`).
- **Proved given the explicit `Prop` hypothesis `EuclideanFrameTheorem` (zero custom axioms):** the Section 2.2 Euclidean reduction (`high_accuracy_upper_of_frame`), the $c_p$-weighted Proposition 2 query-round envelope (`proposition_1_envelope`), and the full two-sided dimension-exponent limit Eq. (1) across all $1 \le p \le \infty$ and all $\alpha > 0$ (`theorem_1_full_limit`), isolating Appendix A's Euclidean Gaussian-frame algorithm as an explicit `Prop` parameter.
- **Analytic in the manuscript (outside the Lean 4 package):** the internal proof of Appendix A, finite-precision sequential bit-work accounting ($W$), the uniform constant-factor and hypercube logarithmic refinements (Sections 2.3, 6.1, and 6.2), the superpolynomial width–depth theorem (W), the probability-simplex corollary (Corollary 5), the sharpened $\alpha \ge 1/4$ lower bounds (Theorem 6 / Section 7), and the Section 8 sampling-impossibility bounds.

To verify the archived bundle on Linux with Lean 4.35.0 and the four kernel tools on `PATH`:

```sh
tar -xzf LpBallsLean_4K_verified.tar.gz
cd NonEuclideanLpParallelLean
sha256sum -c SHA256SUMS.txt
bash check.sh
```
