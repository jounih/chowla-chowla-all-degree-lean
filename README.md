# Differential transcendence of the power theta series

[Read the 13-page paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Bibliography](paper/references.bib)

For every integer $d\ge3$, the formal variable $q$, the series $\Theta_d(q)=\sum_{n\ge0}q^{n^d}$, and all its ordinary derivatives are algebraically independent over ℂ. Theorem 2.1 states the result. Sections 3–5 prove it, including the odd endpoint identity for every positive parameter. Section 6 gives the Lean statement and its dependencies.

## Verify the theorem

From the project root, with Bash, Python 3, Git and elan installed, run

```sh
./verify_all_degrees_lean.sh
```

The script uses the included Lean project, pinned to Lean 4.36.0 and Mathlib `fc4f59e5`. A first build needs network access to fetch the toolchain, packages and Mathlib cache. An already populated checkout builds offline. The script imports the [public theorem](PakStokes/AllD/PakStokesAllDUnconditional.lean), checks its exact axiom report, and runs a separate `leanchecker` process for each project module in the import closure. The three standard axioms are `propext`, `Classical.choice`, and `Quot.sound`.

```lean
theorem CubicTheta.AllD.chowla_chowla_all_degrees (d : ℕ) (hd : 3 ≤ d) :
    AlgebraicIndependent ℂ (CubicTheta.AllD.thetaDCoordinates d)
```

[Coordinate definitions](PakStokes/AllD/AllDFormalTransfer.lean)

## Reproduce the numerical comparison

With Python 3 and mpmath 1.3.0, run

```sh
python3 verify_paper.py
```

At $p=1$ the program checks individual oriented saddle integrals, critical values at frequencies 1 and 2, the real Fourier integrals, and the complete Poisson sum in degrees 3 through 6. It evaluates the incident curves and the translated valley rays separately. For the infinite frequency sum it integrates the geometric series on the translated rays and pairs the odd endpoint before summation. For both odd degrees it also integrates the inverse endpoint branch at $p=5/4$ and compares it with the physical valley integral. The Gaussian control checks that its critical values divided by π² are integer squares. Every comparison uses an absolute tolerance of 10⁻²⁰ and fails with a nonzero exit status on a discrepancy.

## Typeset

```sh
cd paper
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The code is licensed under Apache 2.0 and the manuscript under CC BY 4.0. See [LICENSE](LICENSE).
