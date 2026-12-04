import AzumaHoeffding.Dist

open scoped BigOperators
open Classical

noncomputable section

/-!
# Module 2: Indicator Variables, Partitions & Conditional Expectation (`CondExp`)

## Goals for this file
1. **Indicator random variables**:
   - Turn an event into a `{0, 1}`-valued random variable.
   - Prove that its expectation equals the probability of the event.

2. **Partitions**:
   - Represent a partition of `Ω` via an equivalence relation on outcomes.
   - Define the block (equivalence class) containing an outcome, and prove basic
     membership/equality properties (an outcome belongs to its own block; equivalent
     outcomes have the exact same block).
   - Construct the partition induced by any function / random variable `Y`.

3. **Block-constant random variables**:
   - Define what it means for a random variable to be constant on each block of a partition.

4. **Conditional expectation**:
   - Define conditional expectation of a random variable given a partition (weighted
     average over each outcome's block).
   - Prove core properties:
     - Conditional expectation is itself block-constant.
     - Conditional expectation of a constant (on positive-probability blocks).
     - Linearity (addition and scalar multiplication) and monotonicity.
     - **Pulling out a block-constant factor**: if `Y` is constant on `P`, then
       `E[Y * Z | P] = Y * E[Z | P]`.

5. **Main Milestone — Law of Total Expectation**:
   - Prove that taking the expectation of the conditional expectation recovers the
     original expectation: `E[E[X | P]] = E[X]`.
-/

def indicator (A : Event Ω) : Ω → ℝ :=
  fun ω => if ω ∈ A then 1 else 0

variable {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)

theorem indicator_prob (A : Event Ω) : 𝔼[μ, (indicator A)] = ℙ[μ, A] := by
  simp [expect, Event.prob]
  simp [indicator]

structure Partition (Ω : Type*) where
  rel : Ω → Ω → Prop
  equiv : Equivalence rel

def Partition.block (P : Partition Ω) (ω : Ω) : Finset Ω :=
  {w | P.rel ω w}

theorem block_mem (P : Partition Ω) (ω : Ω) : ω ∈ P.block ω := by
  simp [Partition.block]
  exact Equivalence.refl P.equiv ω

theorem block_eqq (P : Partition Ω) (ω₁ ω₂ : Ω) : P.rel ω₁ ω₂ ↔ P.block ω₂ = P.block ω₁ := by
  constructor
  · intro h
    simp [Partition.block]
    apply le_antisymm
    · intro x hx
      simp at hx ⊢ 
      exact Equivalence.trans P.equiv h hx
    · intro x hx
      simp at hx ⊢
      replace h := Equivalence.symm P.equiv h
      exact Equivalence.trans P.equiv h hx
  · simp [Partition.block]
    intro h
    have lefthas : ω₂ ∈ {w | P.rel ω₂ w} := by 
      simp
      exact Equivalence.refl P.equiv ω₂
    rw [Finset.ext_iff] at h
    simp at h lefthas
    have righthas : P.rel ω₁ ω₂ := (h ω₂).mp lefthas 
    exact righthas

