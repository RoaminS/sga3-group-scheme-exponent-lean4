# Universal Killing Exponents for Finite Locally Free Group Schemes (Lean 4)

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization by **Romain Kocupyr**, accompanying [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and addressing [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`).

## Main Certified Theorems (21 Pure Mathlib Declarations)

The definitions `IsKilledBy` and `IsUniversalKillingExponent` in [`Challenge.lean`](Challenge.lean) and [`SgaExponent/Obstruction.lean`](SgaExponent/Obstruction.lean), together with the three `killed_by_rank.variants.*` statements, match verbatim those in `FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`.

| Comparator Declaration (`Challenge.lean` / `Solution.lean`) | Universe Scope | Mathematical Result | Proof Location |
|---|---|---|---|
| `killed_by_rank.variants.field` | `Type u, Type v` | SGA 3 Exp. VIIA Prop. 8.5: killed by `n` over any field | [`SgaExponent/FieldPower.lean`](SgaExponent/FieldPower.lean) |
| `killed_by_rank.variants.reduced_base` | `Type u, Type v` | SGA 3 Exp. VIIA Cor. 8.5.2: killed by `n` over any reduced ring | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `killed_by_rank.variants.commutative` | `Type u, Type v` | Deligne's theorem: killed by `n` for commutative group schemes over any ring | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.exists_power` | `Type 0` (`.{0, 0}`) | For every $n \ge 1$, $\exists k \ge 1$ such that $n^k$ is a universal killing exponent | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.explicit_bound` | `Type 0` (`.{0, 0}`) | Explicit universal bound $n!\,n^n$ for every rank $n \ge 1$ | [`SgaExponent/Orbit.lean`](SgaExponent/Orbit.lean), [`SgaExponent/Bounds.lean`](SgaExponent/Bounds.lean) |
| `optimal_exponent.variants.log_bound` | `Type 0` (`.{0, 0}`) | **Quasi-polynomial universal bound $n^{2\lceil \log_2 n \rceil}$** for every rank $n \ge 1$ | [`SgaExponent/LogBound.lean`](SgaExponent/LogBound.lean) |
| `optimal_exponent.variants.ne_zero` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(n) \ne 0$ for every $n \ge 1$ | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.prime_dvd_iff` | `Type 0` (`.{0, 0}`) | $p \mid \operatorname{opt}(n) \iff p \mid n$ for every prime $p$ | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.one` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(1) = 1$ | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.two` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(2) = 2$ | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.three` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(3) = 3$ | [`SgaExponent/RankThree.lean`](SgaExponent/RankThree.lean) |
| `optimal_exponent.variants.four` | `Type 0` (`.{0, 0}`) | **$\operatorname{opt}(4) = 8$** (universal $[8] = 1$ + self-contained order-$8$ witness) | [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean), [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) |
| `optimal_exponent.variants.prime` | `Type 0` (`.{0, 0}`) | **$\operatorname{opt}(p) = p$ for every prime $p$** | [`SgaExponent/Newton.lean`](SgaExponent/Newton.lean), [`SgaExponent/SmallPowers.lean`](SgaExponent/SmallPowers.lean) |
| `optimal_exponent.variants.prime_square` | `Type 0` (`.{0, 0}`) | **Universal $[p^3] = 1$ in every prime-square rank $p^2$** ($\operatorname{opt}(p^2) \in \{p^2, p^3\}$) | [`SgaExponent/PrimePower.lean`](SgaExponent/PrimePower.lean) |
| `optimal_exponent.variants.prime_power` | `Type 0` (`.{0, 0}`) | **Sub-cubic universal $[p^{3r+1}] = 1$ in every prime-power rank $p^{r+1}$** | [`SgaExponent/PrimePower.lean`](SgaExponent/PrimePower.lean) |
| `optimal_exponent.variants.eight_upper` | `Type 0` (`.{0, 0}`) | Universal $[32] = 1$ in rank $8$ ($\operatorname{opt}(8) \in \{8, 16, 32\}$) | [`SgaExponent/SmallPowers.lean`](SgaExponent/SmallPowers.lean) |
| `optimal_exponent.variants.nine_upper` | `Type 0` (`.{0, 0}`) | Universal $[27] = 1$ in rank $9$ ($\operatorname{opt}(9) \in \{9, 27\}$) | [`SgaExponent/SmallPowers.lean`](SgaExponent/SmallPowers.lean) |
| `optimal_exponent.variants.primary_reduction` | `Type 0` (`.{0, 0}`) | **Primary reduction**: reduces composite rank $n$ to prime-power divisors $p^r \mid n$ | [`Solution.lean`](Solution.lean) |
| `optimal_exponent.variants.squarefree` | `Type 0` (`.{0, 0}`) | **Murty–Zong theorem**: $\operatorname{opt}(n) = n$ for **every square-free rank $n \ge 1$** | [`Solution.lean`](Solution.lean) |
| `optimal_exponent.variants.six` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(6) = 6$ | [`Solution.lean`](Solution.lean) |
| `optimal_exponent.variants.twelve` | `Type 0` (`.{0, 0}`) | **$\operatorname{opt}(12) = 24$** (first exact composite non-square-free rank) | [`Solution.lean`](Solution.lean) |

### Scope, Literature Context, and Universe Remarks

- **Exact rank-4 exponent ($\operatorname{opt}(4) = 8$), infinite prime-power families, and quasi-polynomial general bound:** Counterexamples in rank $4$ (Akhil Mathew, `hexagon:2609.00110`, and Mathlib's `Counterexamples/GrothendieckPower.lean` at `0df444a36`, authored by Akhil Mathew and crediting construction and formalization to Codex and Claude) and in prime-square ranks $p^2$ rule out $n$ itself as a universal exponent in general. Here [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean) proves the universal upper bound $[8] = 1$ in rank $4$ and [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) independently verifies an explicit order-$8$ witness over $\mathbb{Z}[a,b]/(a^3,b^3,2-a^2b)$ using Mathlib only (without importing `Counterexamples.GrothendieckPower`), establishing **$\operatorname{opt}(4) = 8$**. Extending translation-trace cyclicity ($\operatorname{tr}(U)(U - I) = 0$) with Cayley–Hamilton power recurrences $\sum c_i x^{ij} = 0$ and integral Newton identities (`Orbit.lean`, `Newton.lean`, `Bounds.lean`, `LogBound.lean`, `SmallPowers.lean`, `PrimePower.lean`) establishes the **quasi-polynomial pure-rank-power bound $n^{2\lceil \log_2 n \rceil}$** for all $n \ge 1$, **$\operatorname{opt}(p) = p$** for every prime $p$, **$[p^3] = 1$ for every prime-square rank $p^2$**, **$[p^{3r+1}] = 1$ for every prime-power rank $p^{r+1}$**, **$[32] = 1$ in rank $8$**, and **$[27] = 1$ in rank $9$**.
- **Primary reduction, full square-free theorem, exact rank $12$, and remaining open problems:** Using Artinian neutral-component localization over the universal framed ring, `optimal_exponent.variants.primary_reduction` proves that $M$ is a universal killing exponent in rank $n$ whenever $d \cdot r \mid M$ for every factorization $n = d m$ with $m = p^r$ a prime power and $r$ universal in rank $m$. Specializing this theorem gives a full Lean 4 formalization of Murty and Zong's square-free theorem (**$\operatorname{opt}(n) = n$ for every square-free $n \ge 1$**, including $\operatorname{opt}(6) = 6$), and combining it with $\operatorname{opt}(4) = 8$ and the product witness $G_4 \times \mu_3$ yields **$\operatorname{opt}(12) = 24$**. Settling the exact values of $\operatorname{opt}(8) \in \{8, 16, 32\}$ and $\operatorname{opt}(9) \in \{9, 27\}$ and determining the general formula across higher prime powers remain open.
- **Lean universe scope (`Type 0`):** The three `killed_by_rank.variants.*` theorems are universe-polymorphic (`Type u`, `Type v`). Matching `google-deepmind/formal-conjectures`, all eighteen compared `optimal_exponent.variants.*` declarations instantiate `IsUniversalKillingExponent.{0, 0}` (`Type 0`); mathematical transfer to arbitrary universes via specialization from `FramedRing n : Type 0` and Zariski-local detection is detailed in [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf).

## Independent Verification (Pinned Commit on `palomar-v4.36`)

Pinned environment in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json):
- Lean **`v4.36.0`** (`leanprover/lean4:v4.36.0`, full `module` system across all 20 `.lean` files)
- Mathlib **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```

Verification summary:
- **`Challenge.lean`**: intentionally contains **21 deliberate `sorry` placeholders** as the Palomar audit surface.
- **`Solution.lean` and `SgaExponent/*.lean`**: **0 errors, 0 warnings, 0 `sorry` / custom axioms**; all **21/21** compared declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, accepted by `lake comparator --config comparator.json` (in our Colab container without `bwrap`, comparator ran with `--inadvisably-no-sandbox`; full Bubblewrap-sandboxed verification is performed by Palomar's CI, where the 10-theorem v2 already passed run `48972073586`).

## Attribution & License

Licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).
- **Left to Solve PR #4358:** base-change and Artinian/neutral-component helpers in `Functoriality.lean` and `FieldPower.lean` adapted under Apache-2.0 from Guillaume Baud and contributors (`lefttosolve2/open-math-agents#4358`, blob `02654fca0806b3fc3282225271d36e55c8b7fb72`; notices preserved in [`licenses/`](licenses/)).
- **Rank-4 counterexample (`Counterexamples/GrothendieckPower.lean`):** Akhil Mathew (`hexagon:2609.00110`) and Mathlib's `Counterexamples/GrothendieckPower.lean` (authored by Akhil Mathew, crediting construction and formalization to Codex and Claude) established the rank-$4$ order-$8$ counterexample phenomenon. `SgaExponent/RankFourWitness.lean` independently verifies a rank-$4$ order-$8$ witness using Mathlib only (without importing `Counterexamples.GrothendieckPower`), and `SgaExponent/RankFour.lean` separately proves the universal upper bound $[8] = 1$.
- Problem definitions (`IsKilledBy`, `IsUniversalKillingExponent`) and the three `killed_by_rank.variants.*` statements originate from `google-deepmind/formal-conjectures` (Apache-2.0).
