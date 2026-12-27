# Lean formalization of a Universality theorem for probability fields of discrete conditional independence structures

This repository contains a Lean formalization of a universality result for
semimatroids, answering a question of Matúš.

The *probability field* of a system of discrete (finite-valued) random
variables is the real number field over the rationals which is generated
by the atomic probabilities of their joint distribution.

For each real algebraic number $\alpha$ we construct a conditional
independence (CI) implication which is invalid (i.e., there exists a
counterexample distribution) and such that any counterexample has its
probability field containing $\alpha$. Moreover, this implication has
a binary counterexample with $\mathbb{Q}(\alpha)$.

Taking $\alpha$ irrational implies the existence of a semimatroid with
no rational realization, answering [Matúš's question](https://doi.org/10.1017/S0963548399003740)
in the negative.

**At the moment there is only an AI-generated manuscript containing the
proof in English. I have spent a bit of time interactively improving
certain aspects of the presentation through an AI agent in order to
understand the entire proof better. That document is not in a presentable
state and therefore not included here. I am working on a human-written
exposition of the core ideas of the proof.**

## Audit

[Challenge.lean](Challenge.lean) imports only Mathlib. It contains the
definitions and statements of `Matrat.universality` and `Matrat.irrational`.
The two proof holes are intentional. [Comparator](comparator.json) checks
[Solution.lean](Solution.lean) against these statements and definitions,
allowing only `propext`, `Quot.sound` and `Classical.choice`.

Lean and Mathlib are pinned to v4.37.1. The proof builds with
`LEAN_NUM_THREADS=1 lake build`. On Linux with Bubblewrap, the following
audit runs all bundled kernels in a fresh copy without a `.lake` directory.

```sh
LEAN_NUM_THREADS=1 lake comparator --paranoid
```

## Proof sketch

This is a very concise overview of the kind of techniques that go into the proof:

1. Force a common additive group \(\mathbb F_2^q\) through a Fano configuration.

2. Certain algebraic gadgets force a Boolean ring structure on the common additive
   group and a simultaneous choice of coordinates in which all prescribed
   arithmetic operations hold exactly.

3. Use Fourier coordinates instead of probability coordinates.
   Independent addition multiplies coordinate biases, uniform random selection
   averages them, and independence of the selected output from the selector
   tests equality. Together these encode polynomial equations.

4. Recover the prescribed algebraic number from a nonconstant coordinate and
   construct a binary witness over its generated field.

## Citation and license

Tobias Boege. *Lean formalization of a Universality theorem for probability fields of discrete conditional independence structures*, v0.1.0. Zenodo.
`https://doi.org/10.5281/zenodo.25685601`

The formalization is released under the [Apache License 2.0](LICENSE).

## AI disclosure

The proof was found by GPT 6 "Astra" on September 7, 2026, by elaborating
on a proof strategy that I had developed in 2022. The strategy was supposed
to transfer my analogous Gaussian CI result to binary random variables and
from there to arbitrary discrete random variables. That followed an idea of
Petr Šimeček to use Fourier coordinates. I got stuck on the first step and
moved on to other problems. GPT resolved the technical difficulty and then
went ahead to also solve the second step.

A Lean formalization was produced also by GPT 6 "Astra" on September 8, 2026,
but the one recorded here was developed by GPT 6.3 "Astra" on December 23, 2026
based on an updated (still AI-generated) manuscript.

## Concurrent work

Seth Douglas and Nidhal Mghirbi uploaded two preprints to Zenodo on
December 23 which resolve the rationality question of Matúš which
was the main target of this project:

* [Matúš's rationality conjecture for discrete conditional independence is false](https://zenodo.org/records/25588331)
* [Strict conditional independence models without rational points at any state count](https://zenodo.org/records/25588273)

They leave the question open which number fields can occur as the
probability fields of counterexamples to invalid CI implications
for discrete random variables. This is settled by our method.
