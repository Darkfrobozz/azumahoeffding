import AzumaHoeffding.Dist

open scoped BigOperators
open Classical

noncomputable section

/-!
# Module 2: Indicator Variables, Partitions & Conditional Expectation (`CondExp`)

## Goals for this file
1. **Indicator Random Variables (`indicator`)**:
   Turn an event `A : Event Ω` into a `{0, 1}`-valued random variable:
   `indicator (A : Event Ω) : Ω → ℝ := fun ω => if ω ∈ A then 1 else 0`
   - Prove `expect_indicator : 𝔼[μ, indicator A] = ℙ[μ, A]`

2. **Partitions (`Partition Ω`)**:
   Represent a partition of `[Fintype Ω]` into disjoint blocks via an equivalence
   relation `rel : Ω → Ω → Prop` (`refl`, `symm`, `trans` — or `equiv : Equivalence rel`).
   - Define the block of `ω`:
     `Partition.block (P : Partition Ω) (ω : Ω) : Event Ω := Finset.univ.filter (P.rel ω)`
   - Basic block lemmas:
     - `mem_block`: `ω' ∈ P.block ω ↔ P.rel ω ω'`
     - `self_mem_block`: `ω ∈ P.block ω`
     - `block_eq_of_rel`: `P.rel ω₁ ω₂ → P.block ω₁ = P.block ω₂`
   - **Partition induced by a random variable (`Partition.ofFun`)**:
     Given `Y : Ω → β`, define `Partition.ofFun Y` with `rel ω₁ ω₂ := Y ω₁ = Y ω₂`.
     *(In particular, `Partition.ofFun (indicator B)` is the 2-block partition `{B, Bᶜ}`!)*

3. **Block-Constant Random Variables (`ConstantOn P X`)**:
   Define `ConstantOn (P : Partition Ω) (X : Ω → ℝ) : Prop := ∀ ω₁ ω₂, P.rel ω₁ ω₂ → X ω₁ = X ω₂`.
   (Meaning: knowing which block `ω` lies in determines `X ω`.)

4. **Conditional Expectation (`condExpect`)**:
   Always takes a partition `P` and a random variable `X : Ω → ℝ`, returning a random variable `Ω → ℝ`:
   `condExpect μ P X ω := (∑ ω' ∈ P.block ω, X ω' * μ.pmf ω') / ℙ[μ, P.block ω]`
   *(Conditional probability is just `condExpect μ P (indicator A)`, and conditioning on a
   random variable `Y` or event `B` is `condExpect μ (Partition.ofFun Y) X` or
   `condExpect μ (Partition.ofFun (indicator B)) X`. In Lean, `x / 0 = 0` handles zero-prob blocks.)*

5. **Core Properties of `condExpect`**:
   - `condExpect_constantOn`: `ConstantOn P (condExpect μ P X)`
   - `condExpect_const`: `ℙ[μ, P.block ω] ≠ 0 → condExpect μ P (fun _ => c) ω = c`
   - `condExpect_add`: `condExpect μ P (X + Y) ω = condExpect μ P X ω + condExpect μ P Y ω`
   - `condExpect_smul`: `condExpect μ P (fun ω' => c * X ω') ω = c * condExpect μ P X ω`
   - `condExpect_mono`: `(∀ ω', X ω' ≤ Y ω') → condExpect μ P X ω ≤ condExpect μ P Y ω`
   - **Pulling out a block-constant factor (`condExpect_mul_of_constantOn`)**:
     If `ConstantOn P Y`, then
     `condExpect μ P (fun ω' => Y ω' * Z ω') ω = Y ω * condExpect μ P Z ω`

6. **Main Milestone — Law of Total Expectation (`expect_condExpect`)**:
   `𝔼[μ, condExpect μ P X] = 𝔼[μ, X]`
   *(Hint: group `Finset.univ` by the blocks `P.block ω` using `Finset.sum_fiberwise` or
   sum over `Finset.univ.image P.block`.)*
-/
