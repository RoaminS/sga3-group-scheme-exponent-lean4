# Universal Killing Exponents for Finite Locally Free Group Schemes (Lean 4)

Self-contained Lean 4 (`v4.33.1`, Mathlib `0df444a36`) formalization accompanying the paper note [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and addressing [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`).

## Main Certified Theorems (Pure Mathlib Statements)

All definitions (`IsKilledBy`, `IsUniversalKillingExponent`) in [`SgaExponent/Obstruction.lean`](SgaExponent/Obstruction.lean) match byte-for-byte those in `FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean` (SHA-256 `02a2dcb32b8755198749bf00687ecd1a4376434b1faf0d2b09cff4bb2ec87baa`).

| Theorem | Mathematical Result | Location |
|---|---|---|
| `killed_by_rank_field` | SGA 3 Exp. VIIA Prop. 8.5 (`killed_by_rank.variants.field`): killed by `n` over any field | [`SgaExponent/FieldPower.lean#L1692`](SgaExponent/FieldPower.lean#L1692) |
| `killed_by_rank_reduced_base` | SGA 3 Exp. VIIA Cor. 8.5.2 (`killed_by_rank.variants.reduced_base`): killed by `n` over any reduced ring | [`SgaExponent/MainTheorem.lean#L200`](SgaExponent/MainTheorem.lean#L200) |
| `killed_by_rank_commutative` | Deligne's theorem (`killed_by_rank.variants.commutative`): killed by `n` for commutative group schemes over any ring | [`SgaExponent/Deligne.lean#L947`](SgaExponent/Deligne.lean#L947) |
| `exists_universal_power_killing_exponent` | For every $n \ge 1$, $\exists k \ge 1$ such that $n^k$ is a universal killing exponent in rank $n$ | [`SgaExponent/MainTheorem.lean#L137`](SgaExponent/MainTheorem.lean#L137) |
| `optimal_exponent_sInf_ne_zero` | $\operatorname{opt}(n) \ne 0$ for every $n \ge 1$ | [`SgaExponent/MainTheorem.lean#L185`](SgaExponent/MainTheorem.lean#L185) |
| `optimal_exponent_prime_dvd_iff` | $p \mid \operatorname{opt}(n) \iff p \mid n$ for every prime $p$ | [`SgaExponent/MainTheorem.lean#L190`](SgaExponent/MainTheorem.lean#L190) |
| `optimal_exponent_one` | $\operatorname{opt}(1) = 1$ | [`SgaExponent/Deligne.lean#L1011`](SgaExponent/Deligne.lean#L1011) |
| `optimal_exponent_two` | $\operatorname{opt}(2) = 2$ | [`SgaExponent/Deligne.lean#L1208`](SgaExponent/Deligne.lean#L1208) |

> **Honest scope:** Determining the exact closed-form value of `optimal_exponent.answer n` for $n \ge 3$ (e.g., whether $\operatorname{opt}(4) = 8$ or strictly larger) remains open.

## Independent Verification

```bash
lake exe cache get
lake build
lake env lean AuditCheck.lean
```

Verified on Lean `v4.33.1` / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`:
- `lake build`: `8,716` jobs, **0 errors, 0 warnings**
- `AuditCheck.lean`: **74 / 74** `#print axioms` checks strictly within `{propext, Classical.choice, Quot.sound}`
- **0** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by`, or `extern` across all Lean source files.

## Attribution & License

Licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).
- Infrastructure lemmas for base change and neutral-component decomposition in `SgaExponent/Functoriality.lean` and `SgaExponent/FieldPower.lean` are adapted under Apache-2.0 from Guillaume Baud and the Left to Solve contributors (`lefttosolve2/open-math-agents#4358`, blob `02654fca0806b3fc3282225271d36e55c8b7fb72`); full license and notice files are preserved in [`licenses/`](licenses/).
- Problem definitions in `SgaExponent/Obstruction.lean` originate from `google-deepmind/formal-conjectures` (Apache-2.0).
