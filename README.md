# Azuma–Hoeffding in Lean 4 (From Scratch on Finite Sets)

A self-contained Lean 4 formalization of discrete probability theory and the **Azuma–Hoeffding inequality** built directly on finite types (`Fintype` / `Finset`), without using `Mathlib.Probability` or `Mathlib.MeasureTheory`.

## Design Philosophy
- **Elementary finite sums:** Probability spaces are `FinProb Ω` structures (non-negative weights summing to `1` over a `[Fintype Ω]`), using only Mathlib's finite-set and algebra/real-analysis foundations.
- **Unified conditional expectation via partitions:** A partition of `Ω` is represented as an equivalence relation on outcomes (whose equivalence classes are disjoint blocks). Conditional expectation `condExpect μ P X : Ω → ℝ` takes a partition `P` and a random variable `X`, unifying:
  - conditioning on a single random variable `Y` (`Partition.ofFun Y`),
  - conditioning on an event `B` (`Partition.ofFun (indicator B)`),
  - conditioning on a martingale history `(M₀, …, Mₖ)`.

## Roadmap

- [x] **Module 1 — Finite Probability & Expectation ([`AzumaHoeffding/Dist.lean`](AzumaHoeffding/Dist.lean))**
  - `FinProb Ω`, `Event Ω`, `Event.prob` (`ℙ[μ, A]`), `expect` (`𝔼[μ, X]`)
  - Basic bounds, monotonicity, linearity of expectation
  - **Markov's inequality** (`expect_markov_inequality`)

- [ ] **Module 2 — Indicators, Partitions & Conditional Expectation ([`AzumaHoeffding/CondExp.lean`](AzumaHoeffding/CondExp.lean))**
  - `indicator` random variables and `expect_indicator`
  - `Partition Ω` (equivalence relations, blocks, `Partition.ofFun`)
  - `ConstantOn P X` (block-constant random variables)
  - `condExpect μ P X` — linearity, monotonicity, pulling out block-constant factors
  - **Law of Total Expectation** (`𝔼[μ, condExpect μ P X] = 𝔼[μ, X]`)
  - Illustrated mathematical guide: [`docs/cond_exp_guide.pdf`](docs/cond_exp_guide.pdf)

- [ ] **Module 3 — Filtrations & Martingales (`AzumaHoeffding/Martingale.lean`)**
  - Refining sequence of partitions (`Filtration Ω n`)
  - Martingale definition (`M k` constant on `P k`, `condExpect μ (P k) (M (k+1)) = M k`)
  - Bounded differences (`|M (k+1) ω - M k ω| ≤ c k`)

- [ ] **Module 4 — Analytic Bounds & Azuma–Hoeffding (`AzumaHoeffding/AzumaHoeffding.lean`)**
  - Exponential convexity bound on `[-c, c]` and `cosh u ≤ exp (u^2 / 2)` (pure calculus helper)
  - Inductive MGF bound: `𝔼[μ, exp(t * (M n - M 0))] ≤ exp((t^2 / 2) * ∑ c_k^2)`
  - **Azuma–Hoeffding inequality** via Markov's inequality and optimizing `t`

- [ ] *(Stretch Goal)* **Bin Packing Concentration (`AzumaHoeffding/BinPacking.lean`)**
  - Doob martingale / McDiarmid bounded-differences corollary
  - 1-Lipschitz property of optimal bin count `optBins` and concentration around `𝔼[optBins]`

## Building

```bash
lake build
```
