# Universal Killing Exponents for Finite Locally Free Group Schemes (Lean 4)

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization by **Romain Kocupyr**, accompanying the paper note [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and addressing [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`).

## Main Certified Theorems (10 Pure Mathlib Declarations)

The definitions `IsKilledBy` and `IsUniversalKillingExponent` in [`Challenge.lean`](Challenge.lean) and [`SgaExponent/Obstruction.lean`](SgaExponent/Obstruction.lean), together with the three `killed_by_rank.variants.*` statements, match verbatim those in `FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`.

| Comparator Declaration (`Challenge.lean` / `Solution.lean`) | Universe Scope | Mathematical Result | Proof Location |
|---|---|---|---|
| `killed_by_rank.variants.field` | `Type u, Type v` | SGA 3 Exp. VIIA Prop. 8.5: killed by `n` over any field | [`SgaExponent/FieldPower.lean`](SgaExponent/FieldPower.lean) |
| `killed_by_rank.variants.reduced_base` | `Type u, Type v` | SGA 3 Exp. VIIA Cor. 8.5.2: killed by `n` over any reduced ring | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `killed_by_rank.variants.commutative` | `Type u, Type v` | Deligne's theorem: killed by `n` for commutative group schemes over any ring | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.exists_power` | `Type 0` (`.{0, 0}`) | For every $n \ge 1$, $\exists k \ge 1$ such that $n^k$ is a universal killing exponent in rank $n$ | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.ne_zero` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(n) \ne 0$ for every $n \ge 1$ | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.prime_dvd_iff` | `Type 0` (`.{0, 0}`) | $p \mid \operatorname{opt}(n) \iff p \mid n$ for every prime $p$ | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.one` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(1) = 1$ | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.two` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(2) = 2$ | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.three` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(3) = 3$ | [`SgaExponent/RankThree.lean`](SgaExponent/RankThree.lean) |
| `optimal_exponent.variants.four` | `Type 0` (`.{0, 0}`) | **$\operatorname{opt}(4) = 8$** (universal upper bound $[8] = 1$ + explicit order-$8$ witness) | [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean), [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) |

### Scope, Literature Context, and Universe Remarks

- **Exact rank-4 exponent ($\operatorname{opt}(4) = 8$) and prior counterexamples:** Counterexamples in rank $4$ (Akhil Mathew, *Frobenius orbit maps and rank-four group schemes*, `arXiv:2609.00110`, and Mathlib's `Counterexamples/GrothendieckPower.lean` at commit `0df444a360eaa60ab8c11dca51a86af692955474`, authored by Akhil Mathew and crediting the construction and formalization to Codex and Claude) and in prime-square ranks $p^2$ rule out $n$ itself as a universal killing exponent in general. In particular, a rank-$4$ group scheme over $\mathbb{Z}[a,b]/(a^3, b^3, 2 - a^2 b)$ whose generic point has exact order $8$ forces $8 \mid \operatorname{opt}(4)$. Here, [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean) proves the matching **universal upper bound $[8] = 1$ for every rank-$4$ finite locally free group scheme over every commutative ring** (via translation-trace cyclicity $\operatorname{tr}(U)(U - I) = 0$, Cayley–Hamilton, Newton's identity $2b = a^2 - \operatorname{tr}(T^2)$ without dividing by $2$, multiplicativity of $T^2$ and $T^4$, and a square-zero counit ideal), while [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) formalizes a self-contained order-$8$ witness over $\mathbb{Z}[a,b]/(a^3, b^3, 2 - a^2 b)$ using Mathlib only (without importing `Counterexamples.*`), establishing **$\operatorname{opt}(4) = 8$**.
- **Square-free ranks and remaining open problem:** In the literature, Murty and Zong (2016, *Group schemes of square free order*, `arXiv:1609.02988`) proved that every finite locally free group scheme of square-free rank $n$ is killed by $n$, which together with $\mu_n = \operatorname{Spec} \mathbb{Q}[\mathbb{Z}/n]$ gives $\operatorname{opt}(n) = n$ for all square-free $n$. This repository directly certifies $n = 1, 2, 3$ in Lean (via local cocommutativity and Deligne's theorem; formalizing Murty–Zong for arbitrary square-free $n$ in Lean remains open). With $\operatorname{opt}(1) = 1$, $\operatorname{opt}(2) = 2$, $\operatorname{opt}(3) = 3$, and $\operatorname{opt}(4) = 8$ established here, the exact general formula for $\operatorname{opt}(n)$ across higher non-square-free ranks ($n = 8, 9, 12, \dots$) remains open.
- **Lean universe scope (`Type 0`):** The three `killed_by_rank.variants.*` theorems are universe-polymorphic (`Type u`, `Type v`). Matching `google-deepmind/formal-conjectures`'s statement of `optimal_exponent`, all seven compared `optimal_exponent.variants.*` declarations instantiate `IsUniversalKillingExponent.{0, 0}`, directly certifying universal killing exponents over base rings and Hopf algebras in `Type 0`. Mathematically, the broader conclusion across arbitrary Lean universes follows from specialization from the universal framed Hopf ring `FramedRing n : Type 0` and Zariski-local detection `SgaExponent.killed_of_localized_values` (and in rank $4$, `Four.free_eight` in `SgaExponent/RankFour.lean` works directly over any free rank-$4$ Hopf algebra without passing through `FramedRing`), while $\mu_n$ and the rank-$4$ witness already live in `Type 0`. This cross-universe transfer is explained mathematically here and in [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and is not included as a separate comparator-checked declaration.

## Independent Verification (Pinned Commit on `palomar-v4.36`)

Pinned environment in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json):
- Lean **`v4.36.0`** (`leanprover/lean4:v4.36.0`, full `module` system across all 14 `.lean` files)
- Mathlib **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**

To reproduce the build and comparator verification on this checkout:

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```

Verification summary for this checkout:
- **`lake build`**: `18,276` jobs, **0 errors, 0 warnings** across `Solution.lean`, `SgaExponent.lean`, and all 11 modules in `SgaExponent/`.
- **`Challenge.lean`**: intentionally contains **10 deliberate `sorry` placeholders** as the human-auditable Palomar challenge surface.
- **`Solution.lean` and `SgaExponent/*.lean`**: **0 occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `extern`; all **10/10** compared theorems depend strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`, verified by `lake comparator --config comparator.json` (in our Colab pre-submission container, where `bwrap` is absent, comparator ran with `--inadvisably-no-sandbox`; full Bubblewrap-sandboxed verification is performed by Palomar's CI).
- **Earlier `formal-conjectures`-toolchain audit (`main` branch):** an earlier 8-theorem build matching `google-deepmind/formal-conjectures`'s toolchain (Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `8,716` jobs, `74/74` `#print axioms` checks via `AuditCheck.lean`) is preserved on branch `main` at commit `7b1c3d434ddeff660aeda5e86699abeb4cda510c`.

## Attribution & License

Licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).
- **Left to Solve PR #4358 (earlier Lean 4 formalization of the field theorem):** base-change convolution-power and neutral-component/Artinian decomposition helper lemmas in [`SgaExponent/Functoriality.lean`](SgaExponent/Functoriality.lean) (`convPow_includeRight`) and [`SgaExponent/FieldPower.lean`](SgaExponent/FieldPower.lean) are adapted under Apache-2.0 from Guillaume Baud and the Left to Solve contributors (`lefttosolve2/open-math-agents#4358`, Git blob `02654fca0806b3fc3282225271d36e55c8b7fb72`), who formalized the field theorem (`killed_by_rank.variants.field`); our `FieldPower.lean` adapts that neutral-component reduction and combines it with a self-contained trace-commutator lemma and Frobenius-kernel/Jacobian prime-power dimension proof, and extends the library to reduced bases, Deligne's theorem, universal killing exponents, prime support, rank $3$, and rank $4$. Full license and notice files are preserved in [`licenses/`](licenses/).
- **Rank-4 counterexample background:** Akhil Mathew (*Frobenius orbit maps and rank-four group schemes*, `arXiv:2609.00110`) and Mathlib's `Counterexamples/GrothendieckPower.lean` (authored by Akhil Mathew, crediting the construction and formalization to Codex and Claude) established the existence of a rank-$4$ group scheme over $\mathbb{Z}[a,b]/(a^3,b^3,2-a^2b)$ not killed by $4$ and killed by $8$. Our [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) provides a self-contained Mathlib-only formalization of such an order-$8$ witness, and [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean) proves the matching universal upper bound $[8] = 1$.
- Problem definitions (`IsKilledBy`, `IsUniversalKillingExponent`) and the three `killed_by_rank.variants.*` statements originate from `google-deepmind/formal-conjectures` (Apache-2.0).
