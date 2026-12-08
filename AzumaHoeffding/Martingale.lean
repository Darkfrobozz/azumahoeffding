import AzumaHoeffding.CondExp

open scoped BigOperators
open Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)

def filtration (f : ℕ → Partition Ω) : Prop :=
  ∀ n, ∀ ω₁ ω₂, (f (n+1)).rel ω₁ ω₂ → (f n).rel ω₁ ω₂

theorem transitive (f : ℕ → Partition Ω) (n₁ n₂ : ℕ) (hin : n₁ ≤ n₂) (h : filtration f) : ∀ ω₁ ω₂,  (f n₂).rel ω₁ ω₂ → (f n₁).rel ω₁ ω₂ := by
  simp [filtration] at h
  induction hin with
  | refl => tauto
  | @step m hm ih => 
    intro ω₁ ω₂ hix
    simp at hix
    have ht := h m ω₁ ω₂ hix
    exact ih ω₁ ω₂ ht

structure martingale (f : ℕ → Partition Ω) (h : filtration f) where
  X : ℕ → Ω → ℝ
  const : ∀ n, (f n).constant (X n)
  fair : ∀ k, 𝔼[μ, X (k+1) | f k] = X k

variable {μ} {f : ℕ → Partition Ω} {h : filtration f} (M : martingale μ f h)

def martingale.diff (k : ℕ) : Ω → ℝ :=
  M.X (k + 1) - M.X k

theorem martingale.diff_zero_mean (k : ℕ) : 𝔼[μ, (M.diff k) | f k] = 0 := by
  ext ω

  by_cases hb : ℙ[μ, (f k).block ω] = 0
  · 
    simp [Partition.expect, hb]
  ·
    simp
    dsimp [martingale.diff]
    rw [condExpect_sub]
    rw [M.fair]
    have h : (f k).constant (M.X k) := M.const k
    dsimp [Partition.constant] at h
    rw [condExpect_pull₁]
    · ring
    · exact h
    · exact hb 

theorem martingale.past_constant (k : ℕ) (j : ℕ) (h1 : j ≤ k) : (f k).constant (M.X j) := by
  dsimp [Partition.constant]
  intro ω₁ ω₂ hxy
  have hk := transitive f j k h1 h ω₁ ω₂ hxy
  exact M.const j ω₁ ω₂ hk

theorem martingale.diff_constant₀ (k : ℕ) : (f k).constant (M.X k - M.X 0) := by
  dsimp [Partition.constant]
  intro ω₁ ω₂ hxy
  have hb := M.const k ω₁ ω₂ hxy
  have hc := M.past_constant k 0 (Nat.zero_le k) ω₁ ω₂ hxy
  rw [hb, hc]

def martingale.bounded_diff (c : ℕ  → ℝ) : Prop := ∀ k ω, |M.diff k ω| ≤ c k 
