# Parallel Convex Minimization on $\ell_p$ Balls

Qian Peng and Peiwei Wu · December 22, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py)

## How many rounds are necessary?

Let $f$ be convex and 1-Lipschitz in the same norm that defines its domain, the unit $\ell_p$ ball in dimension $d$. A round may contain polynomially many queries, all chosen before the answers arrive. Fix $p$ and $\alpha>0$ and put $\varepsilon=d^{-\alpha}$. Theorem 1 determines the exponent $\theta$ in $T=d^{\theta+o(1)}$.

| Geometry | Round exponent $\theta$ |
| --- | --- |
| $1\le p\le 2$ | $\min\{2\alpha,1/2\}$ |
| $2<p<\infty$ | $\min\{p\alpha,(1+2\alpha)/3,1/2\}$ |
| $p=\infty$ | $\min\{(1+2\alpha)/3,1/2\}$ |

For example, on the $\ell_4$ ball at error $d^{-1/8}$ the exponent is $5/12$. In the lower bound each hidden direction uses $d^{2/3+o(1)}$ coordinates. Figure 1 shows how this support changes between the transitions at $\alpha=1/10$ and $\alpha=1/4$.

The upper bounds hold for any sufficiently large fixed polynomial caps on batch size and work. Either feasible values alone or interior subgradients alone suffice. The same algorithm for a given interface guarantees expected error at most $\varepsilon$ and success probability at least $0.99$. The value interface permits exact baseline subtraction before rounding the bounded difference. Section 2.5 gives the precision conventions for the geometry.

The lower bounds hold for every fixed polynomial batch cap, even with unrestricted local computation. They apply separately to expected error and to success probability $2/3$. A query can reveal the entire function on a closed ball about an arbitrary center, of Euclidean radius $\varepsilon/(256d^3)$ or $\ell_p$ radius $\varepsilon/(256d^{7/2})$. Sections 3–6 prove the lower exponent. Section 7 gives $\Omega(\sqrt{d\log d})$ for every fixed $\alpha>1/4$. Sharp logarithmic factors, optimal work and dimension-dependent parameters remain open.

## Reading the proofs

- Section 2 constructs the perspective extension from feasible calls. Section 2.2 and Appendix A.7 distinguish the direct Euclidean cost from the cost after simulating those calls on the original ball.
- Sections 4.2–4.3 use the residual $r=y-Hc(h)$ before subtracting the fresh column. Keeping the same two multipliers when moving a signed location cancels the common increment. Section 5 turns the resulting concentration bound into equality on whole neighborhoods.
- Appendix A includes the Gaussian frame argument from the unrefereed preprint by Qian Peng and Peiwei Wu, [Parallel convex minimization at and across the accuracy threshold](https://doi.org/10.5281/zenodo.25423143). The [source snapshot](https://github.com/zxcipo753/parallel-convex-optimization-shrinking-gaussian-frames/blob/e5c39881c466111ddd7e05a7d4bc9cc1d938c628/main.tex) has SHA-256 digest `20dd10c79606ea712b0fb77c9573bdb5e9548996f94cf91c40ce0a9713aa32cf`. The manuscript builds from the single source file here.

## Reproduction

Run these commands in this directory. Tectonic may retrieve TeX packages on its first run. The Python program needs only the standard library on Python 3.8 or later, runs in one thread and uses no input files or network services.

```sh
tectonic -X compile main.tex
python3 -W error verify.py
python3 -O verify.py
```

Each Python run executes all three suites. Failed checks raise exceptions even under `-O`. A successful run ends with `PASS` and exit status zero.

| Suite | What it checks | Limits |
| --- | --- | --- |
| Ball calculations | Rational phase inequalities, integer rounding at breakpoints, work exponents, signed columns, low trace moments, dual certificates, midpoint ties and multilevel examples | The dimension-uniform concentration and adaptivity arguments are analytic. Norm and descent experiments also use floating point. |
| Euclidean calculations | Exact inverse identities, moment and quadrature formulas, finite conditional products, sampling diagnostics and four reduced one-dimensional trajectories | The trajectories use special scalar formulas and four doublings. Three angular and 24 reciprocal lower-bound substitutions, together with scalar obstruction examples, concern the earlier Euclidean analysis. |
| Stress tests | Independent vertex enumeration, non-dyadic floors, two-slab active sets, compressed large examples, noncommuting matrix identities and negative controls | The four-dimensional polytope tests the algebra below the size threshold of the sparse theorem. Separate large examples use exact row multiplicities at admissible parameters. |

The small active-set test produces 96 primal-dual certificates. Both old slab multipliers are nonzero in 53 cases. All 768 directed moves satisfy (21). Replacing $r$ by $r-h$ in its right-hand side produces 103 violations. The matrix test detects an incorrect inverse in all 23 rank-one controls.

Totals are **mixed diagnostic counts**. They include sampled pairs, visits, calls and refinements. Floating-point paths and their counts can vary with the interpreter. The program checks selected finite consequences of the proofs. It neither runs the full polynomial budgets nor formally verifies the asymptotic theorems.
