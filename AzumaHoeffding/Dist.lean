import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

structure FinProb (Ω : Type*) [Fintype Ω] where
  pmf : Ω → ℝ
  nonneg : ∀ ω : Ω, 0 ≤ pmf ω
  sum_one : ∑ ω : Ω, pmf ω = 1

abbrev Event (Ω : Type*) := Finset Ω

variable {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)

def Event.prob (A : Event Ω) : ℝ :=
  ∑ ω ∈ A, μ.pmf ω

notation "ℙ[" μ ", " A "]" => Event.prob μ A

theorem Event.nonneg (A : Event Ω) : Event.prob μ A ≥ 0 := by
  simp [Event.prob]
  have nonneg := μ.nonneg
  apply Finset.sum_nonneg
  intro x hx
  exact nonneg x

#check Finset.sum_le_sum_of_subset_of_nonneg

theorem Event.leone (A : Event Ω) : Event.prob μ A ≤ 1 := by
  simp [Event.prob]
  have sum_one := (μ.sum_one).le
  have subset_univ : A ⊆ Finset.univ := by exact?
  apply le_trans _ sum_one
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact subset_univ
  · intro i _ _
    exact μ.nonneg i

@[simp]
theorem Event.empty : Event.prob μ ∅ = 0 := by
  simp [Event.prob]

@[simp]
theorem Event.one : Event.prob μ Finset.univ = 1 := by
  simp [Event.prob]
  exact μ.sum_one

theorem Event.mono (A B : Event Ω) (h : A ⊆ B) : Event.prob μ A ≤ Event.prob μ B := by
  simp [Event.prob]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact h
  · intro i _ _
    exact μ.nonneg i

def expect (X : Ω → ℝ) : ℝ :=
  ∑ ω, (X ω) * (μ.pmf ω)

notation "𝔼[" μ ", " X "]" => expect μ X

@[simp]
theorem expect_const (c : ℝ) : expect μ (fun _ => c) = c := by
  simp [expect]
  have h : c * ∑ x : Ω, μ.pmf x = ∑ x : Ω, c * μ.pmf x := by exact?
  rw [← h]
  rw [μ.sum_one]
  exact?

theorem expect_add (X Y : Ω → ℝ) : 𝔼[μ, X + Y] = 𝔼[μ, X] + 𝔼[μ, Y] := by
  simp [expect]
  simp_rw [add_mul]
  exact?

theorem expect_smul (X : Ω → ℝ) (c : ℝ) : 𝔼[μ, fun ω => c * X ω] = c * 𝔼[μ, X] := by
  simp [expect]
  have h : c * ∑ x : Ω, X x * μ.pmf x = ∑ x : Ω, c * X x * μ.pmf x := by 
    simp_rw [mul_assoc]
    exact?
  rw [h]

theorem expect_mono (X Y : Ω → ℝ) (h : ∀ ω, X ω ≤ Y ω) : 𝔼[μ, X]  ≤ 𝔼[μ, Y] := by
  simp [expect]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right
  · exact h i
  · exact μ.nonneg i

theorem expect_nonneg (X : Ω → ℝ) (h : ∀ ω, 0 ≤ X ω) : 0 ≤ 𝔼[μ, X] := by
  simp [expect]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · exact h i
  · exact μ.nonneg i


theorem expect_markov_inequality (X : Ω → ℝ) (a : ℝ) 
  (h1 : ∀ ω, 0 ≤ X ω) 
  (h2 : a > 0) : a * ℙ[μ, (Finset.univ.filter fun ω => a ≤ X ω)] ≤ 𝔼[μ, X] := by
    simp [Event.prob, expect]
    have hsub : ∑ ω with a ≤ X ω, X ω * μ.pmf ω ≤ ∑ ω, X ω * μ.pmf ω := by 
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact?
      · intro i _ _
        apply mul_nonneg
        · exact h1 i
        · exact μ.nonneg i
    apply le_trans _ hsub
    have htrade : a * ∑ ω with a ≤ X ω, μ.pmf ω = ∑ ω with a ≤ X ω, a * μ.pmf ω := by
      exact?
    rw [htrade]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right
    · 
      simp at hi
      exact hi
    · exact μ.nonneg i













