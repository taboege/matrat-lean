# Probability fields of CI counterexamples

The *probability field* of a finite joint law is the smallest real subfield
containing its joint probabilities. The law is *over* $K$ if this field
is contained in $K$.

For each real algebraic number $\alpha$ we construct one conditional
independence (CI) implication with a counterexample over $K$ exactly when
$\alpha\in K$. A binary counterexample has probability field $\mathbb{Q}(\alpha)$.
Competing laws may use arbitrary finite alphabets.

An elementary CI is $X_i\perp X_j\mid X_C$ with $i,j\notin C$. For $i=j$,
this means that $X_C$ determines $X_i$. The set of all true elementary CIs
of a law is its semimatroid. Taking $\alpha=\sqrt{2}$ gives a semimatroid
with no rational realization, answering
[Matúš's question](https://doi.org/10.1017/S0963548399003740) in the negative.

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

**Encoding a root.** A bit $X$ has bias
$B(X)=\Pr(X=0)-\Pr(X=1)=\mathbb{E}[(-1)^X]$. Addition modulo two (XOR)
multiplies the biases of independent bits. Choosing between two bits
with an independent fair coin averages their biases. These
[identities](Matrat/Fourier.lean) underlie stochastic computing
([Gaines](https://doi.org/10.1007/978-1-4899-5841-9_2),
[Alaghi and Hayes](https://doi.org/10.1109/TCAD.2015.2432138)).

Let $q$ be a nonzero rational polynomial vanishing at $\alpha$. We choose
rational $a,d$ with $d>0$ so that $\alpha$ is the only root in $(a-d,a+d)$.
Using constant bits, fair coins and independent inputs of bias $r$, a
[circuit](Matrat/Circuit.lean) of these operations produces a bit of bias
$p(r)=c q(a+dr)$. The nonzero scale $c$ absorbs denominators and the
factors of two from averaging. At $\beta=(\alpha-a)/d$ the output is fair.
Conversely, a fair output with $-1<r<1$ [forces](Matrat/Polynomial.lean)
$\alpha=a+dr$.

**The implication.** We run the circuit at $\beta$ and independently sample
a bit $s$ of bias $\beta$ and six fair coins. One coin compares biases.
The other five help recover bits from a competing law. Every binary function
on the resulting finite space is a variable. The [premises](Matrat/Assembly.lean)
are all elementary CIs true in this law. The conclusion $s\perp s$ says that
$s$ is constant. Since $s$ takes both values, this law is a binary
counterexample over $\mathbb{Q}(\alpha)$.

**Recovering bits.** In another counterexample, the variable $W_f$ indexed
by a bit $f$ may have a larger alphabet. By the [chain rule](Matrat/Elementary.lean)
the premises preserve independence of entire tuples. Thus values from
independent blocks can occur in any combination.

Let $R,S$ be two of the five extra coins and $f$ a bit defined before
these coins were added. We write $+$ for XOR. By functional dependence,
any two of $W_f,W_R,W_{f+R}$ determine the third. Since $W_{f+R}$ is
independent of $W_f$, changing $W_f$ while holding $W_{f+R}$ fixed permutes
the values of $W_R$. Comparing the permutations via $W_{R+S}$ identifies
them as [translations](Matrat/Mask.lean) of an abelian group with $x+x=0$.
This gives each $W_f$ an injective relabeling in the same group, with XOR
becoming addition. The argument builds on ideas of
[Matúš](https://doi.org/10.1016/S0012-365X%2899%2900004-7) and
[Li](https://doi.org/10.1109/TIT.2023.3247570).

Two more coins let us vary a group value independently of the original
variables. For fixed $W_f$, the change in $W_{fg}$ is a
[linear function](Matrat/Action.lean) of the change in $W_g$. These maps
are projections since $f^2=f$. The last coin lets us prove that they
commute even at different observations. Two values of $W_s$ give distinct
projections, so some [common eigenvector](Matrat/Projection.lean)
distinguishes them. Its eigenvalues give bits $Y_f$ preserving XOR and
multiplication, with $Y_s$ nonconstant. Each $Y_f$ depends only on $W_f$,
so independence is preserved.

**Recovering the root.** Let $r=B(Y_s)$. For a fair bit $x$ independent
of $s$, both $x$ and $x+s$ are independent of $s$. Multiplying biases
twice gives $B(Y_x)=B(Y_x)r^2$. Since $-1<r<1$, $Y_x$ is fair. This applies
to the output and the comparison coin. A fair coin independent of each
of two bits is independent of the bit it selects exactly when their biases
agree. Comparing each input with $s$ thus forces every recovered input
to have bias $r$.

The recovered output has bias $p(r)=0$. Hence $\alpha=a+dr$ lies in the
probability field since $r$ is a signed sum of joint probabilities.
For $\alpha=\sqrt{2}$, every law with the same semimatroid as the binary
counterexample also violates the implication and hence has an irrational
joint probability.

## Citation and license

Tobias Boege. *Probability fields of counterexamples to conditional independence
implications (Lean 4 formalization)*, v0.1.0. Zenodo.
`https://doi.org/10.5281/zenodo.<version-record-id>`

[CITATION.cff](CITATION.cff) contains the citation metadata.
The formalization is released under the [Apache License 2.0](LICENSE).

## AI disclosure

*To be completed by the author.*
