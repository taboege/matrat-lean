# Probability fields of CI counterexamples

For every real algebraic number $\alpha$, one finite conditional independence (CI)
implication has a counterexample over a real subfield $K$ exactly when
$\alpha \in K$. A binary counterexample has probability field exactly
$\mathbb{Q}(\alpha)$. Other counterexamples may use arbitrary finite alphabets.
Taking $\alpha = \sqrt{2}$ answers
[Matúš's rationality question](https://doi.org/10.1017/S0963548399003740)
in the negative.

## Audit

[Challenge.lean](Challenge.lean) imports only Mathlib and contains all
definitions and both statements. Its two proof holes are intentional.
[Solution.lean](Solution.lean) proves the statements independently.
[Comparator](comparator.json) checks the statements and their definitions,
allowing only `propext`, `Quot.sound` and `Classical.choice`.

Lean and Mathlib are pinned to v4.37.1. The ordinary proof build is
`LEAN_NUM_THREADS=1 lake build`. For a separate audit on Linux with
Bubblewrap, the following command runs all bundled kernels from a fresh
checkout without a pre-existing `.lake` directory.

```sh
LEAN_NUM_THREADS=1 lake comparator --paranoid
```

## Proof

* [Assembly](Matrat/Assembly.lean) uses every bit function on a finite
  experiment as a variable. The premises are all its true elementary CIs,
  including functional dependences. The [chain rule](Matrat/Elementary.lean)
  recovers tuple CIs. This choice enlarges the manuscript's list of premises.
* Two [masks](Matrat/Mask.lean) give additive coordinates. Three independent
  test bits yield [multiplication on differences](Matrat/Action.lean) and
  a [common Boolean coordinate](Matrat/Projection.lean) separating two
  source values. The group and endomorphism arguments build on ideas of
  [Matúš](https://doi.org/10.1016/S0012-365X%2899%2900004-7) and
  [Li](https://doi.org/10.1109/TIT.2023.3247570).
* For the [Fourier coefficient](Matrat/Fourier.lean)
  $\Pr(X=0)-\Pr(X=1)$, independent XOR multiplies and fair selection averages, as in
  [Gaines](https://doi.org/10.1007/978-1-4899-5841-9_2) and
  [Alaghi and Hayes](https://doi.org/10.1109/TCAD.2015.2432138).
  [Circuits](Matrat/Circuit.lean) evaluate a scaled rational polynomial.
  [Root isolation](Matrat/Polynomial.lean) recovers $\alpha$ from the source
  coefficient, a signed sum of joint probabilities.

## Citation and license

Tobias Boege. *Probability fields of counterexamples to conditional independence
implications (Lean 4 formalization)*. Version 1.0.0. Zenodo.
`https://doi.org/10.5281/zenodo.<version-record-id>`

[CITATION.cff](CITATION.cff) contains the citation metadata.
The formalization is released under the [Apache License 2.0](LICENSE).

## AI disclosure

*To be completed by the author.*
