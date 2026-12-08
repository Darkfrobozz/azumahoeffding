import AzumaHoeffding.Dist

open scoped BigOperators
open Classical

noncomputable section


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

def induce_partition (Y : Ω → ℝ) : Partition Ω where
  rel ω₁ ω₂ := Y ω₁ = Y ω₂
  equiv := by
    constructor
    ·
      intro x
      rfl
    · intro x y hx
      rw [hx]
    · intro x y z hxy hyz
      rw [hxy]
      exact hyz

def Partition.constant (P : Partition Ω) (X : Ω → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Ω, P.rel ω₁ ω₂ → X ω₁ = X ω₂

def Partition.expect (P : Partition Ω) (X : Ω → ℝ) : Ω → ℝ :=
  fun ω₁ => 
    (∑ ω₂ ∈ P.block ω₁, X ω₂ * μ.pmf ω₂)/ (ℙ[μ, P.block ω₁])

notation "𝔼[" μ ", " X " | " P "]" => Partition.expect μ P X

abbrev condProb (P : Partition Ω) (A : Event Ω) : Ω → ℝ :=
  𝔼[μ, indicator A | P]

notation "ℙ[" μ ", " A " | " P "]" => condProb μ P A

abbrev condExpectRV (X Y : Ω → ℝ) : Ω → ℝ :=
  𝔼[μ, X | induce_partition Y]

abbrev condExpectEvent (X : Ω → ℝ) (B : Event Ω) : Ω → ℝ :=
  𝔼[μ, X | induce_partition (indicator B)]


theorem condExpect_block_constant (P : Partition Ω) (X : Ω → ℝ) : P.constant 𝔼[μ, X | P] := by
  simp [Partition.constant]
  intro ω₁ ω₂ hrel
  simp [Partition.expect]
  have h : P.block ω₂ = P.block ω₁ := (block_eqq P ω₁ ω₂).mp hrel
  rw [h]

theorem Partition.constant_compose (P : Partition Ω) (X : Ω → ℝ) (h : P.constant X) (g : ℝ → ℝ) : P.constant (fun ω => g (X ω)) := by
  simp [Partition.constant]
  intro ω₁ ω₂ hxy
  rw [h ω₁ ω₂ hxy]

theorem condExpect_block_constant_pointwise (P : Partition Ω) (X : Ω → ℝ) (ω₁ ω₂ : Ω) (h : P.rel ω₁ ω₂) : 𝔼[μ, X | P] ω₁ = 𝔼[μ, X | P] ω₂ :=
  by
    have h2 : P.constant 𝔼[μ, X | P] := condExpect_block_constant μ P X
    simp [Partition.constant] at h2
    exact h2 ω₁ ω₂ h

theorem condExpect_constant_c (P : Partition Ω) (c : ℝ) (ω : Ω) (h : ℙ[μ, P.block ω] ≠ 0) : 
    𝔼[μ, (fun _ => c) | P] ω = c := by 
    simp [Partition.expect]
    rw [← Finset.mul_sum]
    simp [Event.prob]
    exact mul_div_cancel_right₀ c h

@[simp]
theorem condExpect_zero_block (P : Partition Ω) (X : Ω → ℝ) (ω : Ω)
    (h : ℙ[μ, P.block ω] = 0) :
    𝔼[μ, X | P] ω = 0 := by
  simp [Partition.expect, h]

theorem condExpect_add (P : Partition Ω) (X Y : Ω → ℝ) (ω : Ω) :
    𝔼[μ, X + Y | P] ω = 𝔼[μ, X | P] ω + 𝔼[μ, Y | P] ω := by
  simp [Partition.expect]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, add_div]

theorem condExpect_smul (P : Partition Ω) (X : Ω → ℝ) (c : ℝ) (ω : Ω) :
    𝔼[μ, fun ω' => c * X ω' | P] ω = c * 𝔼[μ, X | P] ω := by
  simp [Partition.expect]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem condExpect_sub (P : Partition Ω) (X Y : Ω → ℝ) (ω : Ω) :
    𝔼[μ, X - Y | P] ω = 𝔼[μ, X | P] ω - 𝔼[μ, Y | P] ω := by
  simp [Partition.expect]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, sub_div]

theorem condExpect_mono (P : Partition Ω) (X Y : Ω → ℝ) (h : ∀ ω', X ω' ≤ Y ω') (ω : Ω) :
    𝔼[μ, X | P] ω ≤ 𝔼[μ, Y | P] ω := by
  simp [Partition.expect]
  apply div_le_div_of_nonneg_right _ (Event.nonneg μ (P.block ω))
  apply Finset.sum_le_sum
  intro ω' _
  exact mul_le_mul_of_nonneg_right (h ω') (μ.nonneg ω')

theorem condExpect_pull (P : Partition Ω) (X Y : Ω → ℝ) (h : P.constant X) : 𝔼[μ, X * Y | P] = X * 𝔼[μ, Y | P] :=
  by
    ext ω
    simp [Partition.expect]
    have h1 : ∑ x ∈ P.block ω, X x * Y x * μ.pmf x = ∑ x ∈ P.block ω, X ω * Y x * μ.pmf x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Partition.block] at hx
      have hX : X x = X ω := (h ω x hx).symm
      rw [hX]
    rw [h1]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc]

theorem condExpect_pull₁ (P : Partition Ω) (X : Ω → ℝ) (ω : Ω)
    (h : P.constant X) (hb : ℙ[μ, P.block ω] ≠ 0) :
    𝔼[μ, X | P] ω = X ω := by
  have h1 : X = X * fun _ => (1 : ℝ) := by ext ω'; simp
  conv_lhs => rw [h1]
  rw [condExpect_pull μ P X (fun _ => 1) h]
  simp [condExpect_constant_c μ P 1 ω hb]

#check Finset.sum_eq_zero_iff_of_nonneg

theorem condExpect_block_avg (P : Partition Ω) (X : Ω → ℝ) (ω : Ω): ∑ ω₁ ∈ P.block ω, 
  𝔼[μ, X | P] ω₁ * μ.pmf ω₁ = ∑ ω₁ ∈ P.block ω, X ω₁ * μ.pmf ω₁ := by
    have h2 : ∑ ω₁ ∈ P.block ω, 𝔼[μ, X | P] ω₁ * μ.pmf ω₁ = ∑ ω₁ ∈ P.block ω, 𝔼[μ, X | P] ω * μ.pmf ω₁ := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Partition.block] at hx
      have h3 : 𝔼[μ, X | P] x = 𝔼[μ, X | P] ω := (condExpect_block_constant_pointwise μ P X ω x hx).symm
      rw [h3]

    rw [h2]
    rw [← Finset.mul_sum]
    simp [Partition.expect]
    simp [Event.prob]
    by_cases hb : ∑ x ∈ P.block ω, μ.pmf x = 0
    · 
      rw [hb, mul_zero]
      have h45 : ∑ ω₁ ∈ P.block ω, μ.pmf ω₁ = 0 ↔ ∀ ω₁ ∈ P.block ω, μ.pmf ω₁ = 0 := by
        exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => μ.nonneg i)
      have h : ∀ ω₁ ∈ P.block ω, μ.pmf ω₁ = 0 := h45.mp hb
      symm
      apply Finset.sum_eq_zero
      intro x hx
      have hx0 : μ.pmf x = 0 := h x hx
      apply mul_eq_zero.mpr
      right
      exact hx0
    · 
      rw [(div_mul_cancel₀ _ hb)]

theorem condExpect_total (P : Partition Ω) (X : Ω → ℝ) : 𝔼[μ, 𝔼[μ, X | P]] = 𝔼[μ, X] := by
  simp [expect]
  rw [← Finset.sum_fiberwise Finset.univ P.block (fun ω => 𝔼[μ, X | P] ω * μ.pmf ω)]
  rw [← Finset.sum_fiberwise Finset.univ P.block (fun ω => X ω * μ.pmf ω)]
  apply Finset.sum_congr rfl
  ·
    simp
    intro blockω
    by_cases h : ∃ ω, P.block ω = blockω
    · 
      obtain ⟨ω, hω⟩ := h 
      rw [← hω]
      have hset : Finset.univ.filter (fun i => P.block i = P.block ω) = P.block ω := by
        simp_rw [← block_eqq]
        simp [Partition.block]
      rw [hset]
      exact condExpect_block_avg μ P X ω
    ·
      have hempty : Finset.univ.filter (fun i => P.block i = blockω) = ∅ := by
        ext a
        constructor
        · 
          simp
          by_contra hb
          tauto
        · 
          simp
      rw [hempty]
      rfl
