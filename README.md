# Universal Killing Exponents for Finite Locally Free Group Schemes (Lean 4)

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization accompanying the paper note [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and addressing [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`).

## Main Certified Theorems (Pure Mathlib Statements)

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

### Scope, Literature Context, and Universe Remarks

- **Square-free ranks and open question:** In the literature, Murty and Zong (2016, *Group schemes of square free order*, arXiv:1609.02988) proved that every finite locally free group scheme of square-free rank $n$ is killed by $n$. Combined with the lower bound $n \mid \operatorname{opt}(n)$ from $\mu_n = \operatorname{Spec} \mathbb{Q}[\mathbb{Z}/n]$, this establishes $\operatorname{opt}(n) = n$ for every square-free rank $n$. The present Lean formalization directly certifies the exact closed forms for $n = 1, 2$ (formalizing Murty–Zong's general square-free theorem in Lean remains open). The open research problem is determining the **general formula for $\operatorname{opt}(n)$** across non-square-free ranks, including unresolved cases such as rank $n = 4$ (where Mathew's 2026 rank-$4$ witness together with `prime_dvd_iff` yields $8 \mid \operatorname{opt}(4)$).
- **Lean universe scope (`Type 0`):** The three `killed_by_rank.variants.*` theorems are universe-polymorphic (`Type u`, `Type v`). Matching `google-deepmind/formal-conjectures`'s statement of `optimal_exponent`, all five compared `optimal_exponent.variants.*` declarations instantiate `IsUniversalKillingExponent.{0, 0}`, directly certifying universal killing exponents over base rings and Hopf algebras in `Type 0`. Mathematically, the broader conclusion across arbitrary Lean universes follows from the same specialization and Zariski-localization argument: the universal framed Hopf ring `FramedRing n` lives in `Type 0`, so once $P_{n^k} = P_0$ holds over `FramedRing n`, localizing any finite locally free rank-$n$ Hopf algebra $A$ over an arbitrary commutative ring $R$ at each prime ideal $\mathfrak{p} \subset R$ gives a free rank-$n$ Hopf algebra receiving a specialization homomorphism `SgaExponent.specialize : FramedRing n →+* R_p`, and `SgaExponent.killed_of_localized_values` (which is universe-polymorphic) detects equality locally; likewise $\mu_n$ lives in `Type 0` and forces $n \mid m$ for any universal exponent $m$ in any universe. This cross-universe transfer is explained mathematically here and in [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and is not included as a separate comparator-checked declaration.

## Independent Verification (Pinned Commit on `palomar-v4.36`)

Pinned environment in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json):
- Lean **`v4.36.0`** (`leanprover/lean4:v4.36.0`, full `module` system across all 11 `.lean` files)
- Mathlib **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**

To reproduce the build and comparator verification on this checkout:

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```

Verification summary for this checkout:
- **`lake build`**: `18,276` jobs, **0 errors, 0 warnings** across `Solution.lean`, `SgaExponent.lean`, and all 8 modules in `SgaExponent/`.
- **`Challenge.lean`**: intentionally contains **8 deliberate `sorry` placeholders** as the human-auditable Palomar challenge surface.
- **`Solution.lean` and `SgaExponent/*.lean`**: **0 occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `extern`; all **8/8** compared theorems depend strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`, accepted by `lake comparator --config comparator.json` (and independently checked by Palomar's verification pipeline).
- **Earlier `formal-conjectures`-toolchain audit (`main` branch):** an earlier build matching `google-deepmind/formal-conjectures`'s toolchain (Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `8,716` jobs, `74/74` `#print axioms` checks via `AuditCheck.lean`) is preserved on branch `main` at commit `7b1c3d434ddeff660aeda5e86699abeb4cda510c`.

## Attribution & License

Licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).
- **Left to Solve PR #4358 (earlier Lean 4 formalization of the field theorem):** base-change convolution-power and neutral-component/Artinian decomposition helper lemmas in [`SgaExponent/Functoriality.lean`](SgaExponent/Functoriality.lean) (`convPow_includeRight`) and [`SgaExponent/FieldPower.lean`](SgaExponent/FieldPower.lean) are adapted under Apache-2.0 from Guillaume Baud and the Left to Solve contributors (`lefttosolve2/open-math-agents#4358`, Git blob `02654fca0806b3fc3282225271d36e55c8b7fb72`), who formalized the field theorem (`killed_by_rank.variants.field`); our `FieldPower.lean` adapts that neutral-component reduction and combines it with a self-contained trace-commutator lemma and Frobenius-kernel/Jacobian prime-power dimension proof, and extends the library to reduced bases, Deligne's theorem, universal killing exponents, prime support, and ranks 1 and 2. Full license and notice files are preserved in [`licenses/`](licenses/).
- Problem definitions (`IsKilledBy`, `IsUniversalKillingExponent`) and the three `killed_by_rank.variants.*` statements originate from `google-deepmind/formal-conjectures` (Apache-2.0).
