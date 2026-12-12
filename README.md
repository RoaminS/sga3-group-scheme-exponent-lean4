# Universal Killing Exponents for Finite Locally Free Group Schemes (Lean 4)

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization by **Romain Kocupyr**, accompanying [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and addressing [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`).

## Main Certified Theorems (14 Pure Mathlib Declarations)

The definitions `IsKilledBy` and `IsUniversalKillingExponent` in [`Challenge.lean`](Challenge.lean) and [`SgaExponent/Obstruction.lean`](SgaExponent/Obstruction.lean), together with the three `killed_by_rank.variants.*` statements, match verbatim those in `FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`.

| Comparator Declaration (`Challenge.lean` / `Solution.lean`) | Universe Scope | Mathematical Result | Proof Location |
|---|---|---|---|
| `killed_by_rank.variants.field` | `Type u, Type v` | SGA 3 Exp. VIIA Prop. 8.5: killed by `n` over any field | [`SgaExponent/FieldPower.lean`](SgaExponent/FieldPower.lean) |
| `killed_by_rank.variants.reduced_base` | `Type u, Type v` | SGA 3 Exp. VIIA Cor. 8.5.2: killed by `n` over any reduced ring | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `killed_by_rank.variants.commutative` | `Type u, Type v` | Deligne's theorem: killed by `n` for commutative group schemes over any ring | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.exists_power` | `Type 0` (`.{0, 0}`) | For every $n \ge 1$, $\exists k \ge 1$ such that $n^k$ is a universal killing exponent | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.explicit_bound` | `Type 0` (`.{0, 0}`) | **Explicit universal bound $F(n) = n!\,n^n$** for every rank $n \ge 1$ | [`SgaExponent/Orbit.lean`](SgaExponent/Orbit.lean), [`SgaExponent/Bounds.lean`](SgaExponent/Bounds.lean) |
| `optimal_exponent.variants.ne_zero` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(n) \ne 0$ for every $n \ge 1$ | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.prime_dvd_iff` | `Type 0` (`.{0, 0}`) | $p \mid \operatorname{opt}(n) \iff p \mid n$ for every prime $p$ | [`SgaExponent/MainTheorem.lean`](SgaExponent/MainTheorem.lean) |
| `optimal_exponent.variants.one` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(1) = 1$ | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.two` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(2) = 2$ | [`SgaExponent/Deligne.lean`](SgaExponent/Deligne.lean) |
| `optimal_exponent.variants.three` | `Type 0` (`.{0, 0}`) | $\operatorname{opt}(3) = 3$ | [`SgaExponent/RankThree.lean`](SgaExponent/RankThree.lean) |
| `optimal_exponent.variants.four` | `Type 0` (`.{0, 0}`) | **$\operatorname{opt}(4) = 8$** (universal $[8] = 1$ + self-contained order-$8$ witness) | [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean), [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) |
| `optimal_exponent.variants.prime` | `Type 0` (`.{0, 0}`) | **$\operatorname{opt}(p) = p$ for every prime $p$** | [`SgaExponent/Newton.lean`](SgaExponent/Newton.lean), [`SgaExponent/SmallPowers.lean`](SgaExponent/SmallPowers.lean) |
| `optimal_exponent.variants.eight_upper` | `Type 0` (`.{0, 0}`) | **Universal $[32] = 1$ in rank $8$** ($\operatorname{opt}(8) \in \{8, 16, 32\}$) | [`SgaExponent/SmallPowers.lean`](SgaExponent/SmallPowers.lean) |
| `optimal_exponent.variants.nine_upper` | `Type 0` (`.{0, 0}`) | **Universal $[27] = 1$ in rank $9$** ($\operatorname{opt}(9) \in \{9, 27\}$) | [`SgaExponent/SmallPowers.lean`](SgaExponent/SmallPowers.lean) |

### Scope, Literature Context, and Universe Remarks

- **Exact rank-4 exponent ($\operatorname{opt}(4) = 8$), prime ranks ($\operatorname{opt}(p) = p$), explicit universal bound ($F(n) = n!\,n^n$), and ranks $8, 9$:** Counterexamples in rank $4$ (Akhil Mathew, *Frobenius orbit maps and rank-four group schemes*, `arXiv:2609.00110`, and Mathlib's `Counterexamples/GrothendieckPower.lean` at commit `0df444a360eaa60ab8c11dca51a86af692955474`, authored by Akhil Mathew and crediting the construction and formalization to Codex and Claude) and in prime-square ranks $p^2$ rule out $n$ itself as a universal exponent in general. In rank $4$, [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean) proves the matching universal upper bound $[8] = 1$ and [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) formalizes a self-contained Mathlib-only order-$8$ witness over $\mathbb{Z}[a,b]/(a^3,b^3,2-a^2b)$, establishing **$\operatorname{opt}(4) = 8$**. Extending the same translation-trace cyclicity ($\operatorname{tr}(U)(U - I) = 0$) with Cayley–Hamilton power recurrences $\sum c_i x^{ij} = 0$ and integral Newton identities (`SgaExponent/Orbit.lean`, `Newton.lean`, `Bounds.lean`, `SmallPowers.lean`) yields the **explicit universal killing exponent $F(n) = n!\,n^n$** for all $n \ge 1$, **$\operatorname{opt}(p) = p$ for every prime $p$**, **$[32] = 1$ in rank $8$** (hence $\operatorname{opt}(8) \in \{8, 16, 32\}$), and **$[27] = 1$ in rank $9$** (hence $\operatorname{opt}(9) \in \{9, 27\}$).
- **Square-free ranks and remaining open problems:** In the literature, Murty and Zong (2016, *Group schemes of square free order*, `arXiv:1609.02988`) proved $\operatorname{opt}(n) = n$ for all square-free ranks $n$. Here every prime rank $p$ is certified directly in Lean (`optimal_exponent.variants.prime`); formalizing composite square-free ranks in Lean, settling the exact values of $\operatorname{opt}(8) \in \{8, 16, 32\}$ and $\operatorname{opt}(9) \in \{9, 27\}$, and determining the general formula for $\operatorname{opt}(n)$ across higher non-square-free ranks remain open.
- **Lean universe scope (`Type 0`):** The three `killed_by_rank.variants.*` theorems are universe-polymorphic (`Type u`, `Type v`). Matching `google-deepmind/formal-conjectures`'s statement of `optimal_exponent`, all eleven compared `optimal_exponent.variants.*` declarations instantiate `IsUniversalKillingExponent.{0, 0}`, directly certifying universal killing exponents over base rings and Hopf algebras in `Type 0`. Mathematically, the broader conclusion across arbitrary Lean universes follows from specialization from the universal framed Hopf ring `FramedRing n : Type 0` and Zariski-local detection `SgaExponent.killed_of_localized_values`, while $\mu_n$ and the rank-$4$ witness already live in `Type 0`. This cross-universe transfer is explained mathematically here and in [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and is not included as a separate comparator-checked declaration.

## Independent Verification (Pinned Commit on `palomar-v4.36`)

Pinned environment in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json):
- Lean **`v4.36.0`** (`leanprover/lean4:v4.36.0`, full `module` system across all 18 `.lean` files)
- Mathlib **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**

To reproduce the build and comparator verification on this checkout:

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```

Verification summary for this checkout:
- **`lake build`**: **0 errors, 0 warnings** across `Solution.lean`, `SgaExponent.lean`, and all 15 modules in `SgaExponent/`.
- **`Challenge.lean`**: intentionally contains **14 deliberate `sorry` placeholders** as the human-auditable Palomar challenge surface.
- **`Solution.lean` and `SgaExponent/*.lean`**: **0 occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `extern`; all **14/14** compared theorems depend strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`, verified by `lake comparator --config comparator.json` (in our Colab pre-submission container, where `bwrap` is absent, comparator ran with `--inadvisably-no-sandbox`; full Bubblewrap-sandboxed verification is performed by Palomar's CI).
- **Earlier `formal-conjectures`-toolchain audit (`main` branch):** an earlier 8-theorem build matching `google-deepmind/formal-conjectures`'s toolchain (Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `8,716` jobs, `74/74` `#print axioms` checks via `AuditCheck.lean`) is preserved on branch `main` at commit `7b1c3d434ddeff660aeda5e86699abeb4cda510c`.

## Attribution & License

Licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).
- **Left to Solve PR #4358 (earlier Lean 4 formalization of the field theorem):** base-change convolution-power and neutral-component/Artinian decomposition helper lemmas in [`SgaExponent/Functoriality.lean`](SgaExponent/Functoriality.lean) (`convPow_includeRight`) and [`SgaExponent/FieldPower.lean`](SgaExponent/FieldPower.lean) are adapted under Apache-2.0 from Guillaume Baud and the Left to Solve contributors (`lefttosolve2/open-math-agents#4358`, Git blob `02654fca0806b3fc3282225271d36e55c8b7fb72`), who formalized `killed_by_rank.variants.field`. Full license and notice files are preserved in [`licenses/`](licenses/).
- **Rank-4 counterexample background:** Akhil Mathew (*Frobenius orbit maps and rank-four group schemes*, `arXiv:2609.00110`) and Mathlib's `Counterexamples/GrothendieckPower.lean` (authored by Akhil Mathew, crediting the construction and formalization to Codex and Claude) established the existence of a rank-$4$ group scheme over $\mathbb{Z}[a,b]/(a^3,b^3,2-a^2b)$ not killed by $4$ and killed by $8$. Our [`SgaExponent/RankFourWitness.lean`](SgaExponent/RankFourWitness.lean) provides a self-contained Mathlib-only formalization of such an order-$8$ witness, and [`SgaExponent/RankFour.lean`](SgaExponent/RankFour.lean) proves the matching universal upper bound $[8] = 1$.
- Problem definitions (`IsKilledBy`, `IsUniversalKillingExponent`) and the three `killed_by_rank.variants.*` statements originate from `google-deepmind/formal-conjectures` (Apache-2.0).
