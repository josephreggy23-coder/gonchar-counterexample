<!-- umbrella-banner -->
<p align="center"><img src=".github/banner-inter.png" alt="A Lean 4 Counterexample to the Gonchar Polynomial Convexity Conjecture" width="100%"><br><sub>Banner: EEG recording photo by Laurens R. Krol, <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>, cropped and desaturated.</sub></p>
<!-- /umbrella-banner -->

<!-- /umbrella-banner -->

<!-- /umbrella-banner -->

<!-- /umbrella-banner -->

# Counterexample to a conjecture on Gonchar polynomials

Conjecture 4 of Brauchart, Dragnev, Saff and van de Woestijne ([arXiv:1103.3086](https://arxiv.org/abs/1103.3086), Acta Math. Hungar. 137, 2012) says that the zeros of `G(d;z)` in `|z|<1, |z-1|<1` lie on a curve which is convex from the left. **It is false for d = 14**: one such zero lies strictly inside a triangle of three others.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/zeros-dark.png">
  <img src="assets/zeros-light.png" width="100%" alt="Zeros of G(14; z). Left: all 27 zeros and the lens. Right: the lens zeros with the real axis stretched; the red zero lies inside triangle abc.">
</picture>

| File | Purpose |
|---|---|
| [paper.pdf](paper.pdf) | Statement and proof |
| [Gonchar4.lean](Gonchar4.lean) | Complete Lean 4 proof of `gonchar_conj4_false` |
| [exact14.py](exact14.py) | Exact rational certificate, standard library only |
| [independent_check.py](independent_check.py) | Numerical recomputation (python-flint) |

```sh
lake exe cache get
lake env lean Gonchar4.lean
python exact14.py
```

Lean 4.36.0, Mathlib v4.36.0. No `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`. Minimality of 14 is not claimed. Not peer reviewed; priority is not asserted.

Licensed under [Apache-2.0](LICENSE).

Part of [lean-conjectures](https://github.com/josephreggy23-coder/leanconjectures).
