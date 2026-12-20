# erdos-700-lean

Lean 4 proofs of results on [Erdős Problem #700](https://www.erdosproblems.com/700), stated with
the definition of $f$ from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/700.lean`).

Let $f(n) = \min_{1 < k \le n/2} \gcd\left(n, \binom{n}{k}\right)$. Every result here concerns $n = dq$
with $q > d$ a prime, the composite $n$ with $P(n)^2 > n$, where $P(n)$ is the largest prime
factor.

The repository pins **Lean v4.37.0 and Mathlib v4.37.0**. formal-conjectures is on
Lean and Mathlib v4.34.1. From the public formal-conjectures file, the definition of `f` is
copied here verbatim, and so (outside the Challenge, in `Mathlab/Erdos700/Upstream/Defs.lean`)
are its auxiliary definitions `P` and `fSet`; nothing else is copied. That file also proves the case $d$ prime, $f(pq) = p$
(`erdos_700.variants.prime_mul`, a result of Erdős and Szekeres), of which the first theorem
below is the general form for composite $d$, proved by the same argument. The six compared statements are not in that file: they were
written as part of this development, in an unpublished draft extension of it (prepared for a
planned pull request), and the statements here have the same text as that draft. Since they
use only `f` and Mathlib, they can be pasted into the upstream file unchanged. The newer toolchain is for submission to the [Palomar registry](https://github.com/PalomarRegistry),
which needs Lean v4.35.0-rc2 or later. Every `.lean` file uses Lean's module system.

## Palomar submission

* `Challenge.lean` imports only Mathlib. It defines `Erdos700.f` and states, with `sorry`, the six
  theorems of the first table below, under the names `Erdos700.erdos_700.variants.*`.
* `Solution.lean` restates `f` verbatim and proves the same six theorems from
  `Mathlab/Erdos700/Upstream.lean`. Since `f` has a body in the Challenge, `comparator.json`
  lists no `definition_names`; Comparator checks that the Solution's `f` is identical.
* `comparator.json` selects the six theorems. `formalization.yaml` is the metadata.
* The proof development is the `Mathlab` library, which only the Solution imports.

## Statements

They are in `Challenge.lean` (statements) and `Solution.lean` (proofs), namespace `Erdos700`.
The same statements, in namespace `Mathlab.Erdos700.Upstream` and under the names upstream
would use, are in `Mathlab/Erdos700/Upstream.lean`.

| Name | Statement |
|---|---|
| `erdos_700.variants.mul_prime_reduction` | for $2 \le d < q$, $q$ prime: $f(dq) = \min_{1 \le j \le d/2} \gcd(d, \binom{dq}{jq})$ |
| `erdos_700.variants.four_mul_prime` | $f(4q) = 4$ for primes $q > 4$ |
| `erdos_700.variants.eight_mul_prime` | $f(8q) \in \{4, 8\}$ for primes $q > 8$ |
| `erdos_700.variants.eight_mul_prime_eq_four_iff` | for primes $q > 8$: $f(8q) = 4 \iff q = 2^j + 1$ or $3q = 2^j + 1$ |
| `erdos_700.variants.nine_mul_prime` | $f(9q) \in \{3, 9\}$ for primes $q > 9$ |
| `erdos_700.variants.nine_mul_prime_eq_three_iff` | for primes $q > 9$: $f(9q) = 3 \iff 2q = 3^i + 1$ |

`Mathlab/Erdos700/Upstream.lean` also proves six more statements, about the set $L_d$. It contains the integers
$m > d$ coprime to $d$ for which some prime $l \mid d$ and some $1 \le j < d$ have
$v_l\binom{dm}{jm} < v_l(d)$.

| Name | Statement |
|---|---|
| `mul_prime_le` | $f(dq) \le d$ |
| `mul_prime_lt_iff` | $f(dq) < d \iff q \in L_d$ |
| `L_eq_empty_iff` | $L_d = \emptyset \iff d$ is prime or $d = 4$ |
| `L_eight` | an explicit description of $L_8$ |
| `L_nine` | an explicit description of $L_9$ |
| `L_polynomial_growth` | polynomial growth of $\#(L_d \cap [1, x])$ for every other composite $d$ |

There are also three small API tests for `L`. The exact statements are in the source. These
are not part of the Challenge.

## Build

```bash
lake exe cache get   # Mathlib cache
lake build
```

Apart from the six statements of `Challenge.lean`, which are `sorry` by design, the build has
no `sorry`, no `native_decide` and no `axiom` declarations. `#print axioms`
on each of the six `Solution` theorems and the twelve `Upstream` theorems prints only `propext`,
`Classical.choice` and `Quot.sound`.

The checks in the Palomar template (`scripts/check-lean-sources.py`,
`scripts/validate-formalization.rb`, `scripts/verify-comparator.sh`, the last of which needs `bwrap`)
are not copied into this repository.

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean`, `comparator.json` | the Palomar statement, proof and Comparator configuration |
| `Mathlab/Erdos700/PadicCompat.lean` | a few `padicValNat` lemmas restated for the Mathlib v4.37.0 API |
| `Mathlab/Erdos700/Upstream/Defs.lean` | `f`, `P`, `fSet` (verbatim from upstream) and `L` |
| `Mathlab/Erdos700/Upstream.lean` | the twelve statements above, each derived from the results below |
| `Mathlab/Erdos700/Classify*` | the reduction to $L_d$ and the classification of $L_d$ |
| `Mathlab/Erdos700/EightQ*` | $f(4q)$ and $f(8q)$ |
| `Mathlab/Erdos700/Families*` | $f(9q)$ |

Some file comments refer to step labels in the private working notes this code came from,
e.g. `targets/erdos/700-classify/TARGET.md`. They record provenance only; the Lean is
self-contained.

## How this was made

The proofs were written by AI agents (Claude) working against the Lean compiler, in a
pipeline where only Lean can certify a result. The theorem statements were checked
for fidelity to the intended mathematics by independent AI referee agents (Claude). No human has
yet reviewed the statements or the proofs. AI agents also drafted this README, the metadata and the literature
account. A human selected the problem, directed the pipeline, and reviewed and submitted the result.

## License

Apache License 2.0; see `LICENSE`. This is the same license as formal-conjectures.
