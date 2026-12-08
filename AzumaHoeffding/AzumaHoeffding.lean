import AzumaHoeffding.Martingale
import AzumaHoeffding.Analytic

open scoped BigOperators
open Classical Real

noncomputable section


variable {Ω : Type*} [Fintype Ω] {μ : FinProb Ω}
variable {f : ℕ → Partition Ω} {h : filtration f} (M : martingale μ f h)
variable {c : ℕ → ℝ} (hbound : M.bounded_diff c)
include hbound

abbrev sumSq (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (c k) ^ 2

theorem one_step_mgf (t : ℝ) (k : ℕ) (ω : Ω) :
    𝔼[μ, fun ω' => exp (t * M.diff k ω') | f k] ω ≤ exp (t ^ 2 * (c k) ^ 2 / 2) := by
  have hck : 0 ≤ c k := le_trans (abs_nonneg (M.diff k ω)) (hbound k ω)
  -- Use analytics result
  obtain ⟨a, ha⟩ := exp_le_linear_plus_mgf t (c k) hck

  have hmono : 𝔼[μ, fun ω' => exp (t * M.diff k ω') | f k] ω ≤
      𝔼[μ, (fun _ => exp (t ^ 2 * (c k) ^ 2 / 2)) + (fun ω' => a * M.diff k ω') | f k] ω := by
        apply condExpect_mono
        intro ω₁
        simp
        exact ha (M.diff k ω₁) (hbound k ω₁)

  -- Using analytics result we can split it up by applying conditional expectation helpers
  apply le_trans hmono _
  rw [condExpect_add, condExpect_smul]
  by_cases hba : ℙ[μ, (f k).block ω] = 0   
  · 
    simp [hba]
    exact (exp_pos (t^2 * (c k)^2 / 2)).le
  · 
    rw [condExpect_constant_c]
    rw [M.diff_zero_mean]
    simp
    exact hba

theorem induct_mgf (n : ℕ) (t : ℝ) : 𝔼[μ, fun ω' => exp (t * (M.X n ω' - M.X 0 ω'))] ≤ exp ((t^2 /2) * sumSq c n) := by
  induction n with
  | zero => 
    simp [sumSq]
  | succ n ih =>
    calc
      𝔼[μ, fun ω' => exp (t * (M.X (n + 1) ω' - M.X 0 ω'))]

        = 𝔼[μ, (fun ω' => exp (t * (M.X n ω' - M.X 0 ω'))) *
            (fun ω' => exp (t * M.diff n ω'))] := by
              congr 1
              ext ω'
              simp [martingale.diff]
              rw [← exp_add]
              congr 1
              ring

      _ = 𝔼[μ, 𝔼[μ, (fun ω' => exp (t * (M.X n ω' - M.X 0 ω'))) *
            (fun ω' => exp (t * M.diff n ω')) | f n]] := by
              rw [condExpect_total]

      _ = 𝔼[μ, (fun ω' => exp (t * (M.X n ω' - M.X 0 ω'))) * 𝔼[μ, 
            (fun ω' => exp (t * M.diff n ω')) | f n]] := by
              have h : (f n).constant (fun ω' => exp (t * (M.X n ω' - M.X 0 ω'))) := by 
                exact (f n).constant_compose (M.X n - M.X 0) (M.diff_constant₀ n) (fun x => exp (t * x))
              rw [condExpect_pull]
              exact h

      _ ≤ 𝔼[μ, fun ω' => exp (t ^ 2 * (c n) ^ 2 / 2) * exp (t * (M.X n ω' - M.X 0 ω'))] := by
              apply expect_mono
              intro ω
              simp only [Pi.mul_apply]
              rw [mul_comm (exp (t ^ 2 * (c n) ^ 2 / 2))]
              exact mul_le_mul_of_nonneg_left (one_step_mgf M hbound t n ω) (exp_pos _).le

      _ = exp (t ^ 2 * (c n) ^ 2 / 2) * 𝔼[μ, fun ω' => exp (t * (M.X n ω' - M.X 0 ω'))] := by
              rw [expect_smul]

      _ ≤ exp (t ^ 2 * (c n) ^ 2 / 2) * exp (t^2/2 * sumSq c n) := by
              apply mul_le_mul_of_nonneg_left
              · exact ih
              · exact (exp_pos (t^2 * c n ^ 2 / 2)).le

      _ = exp (t^2/2 * sumSq c (n+1)) := by
              rw [← exp_add]
              simp [sumSq]
              rw [Finset.sum_range_succ]
              ring


theorem azuma_upper (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (hS : 0 < sumSq c n) :
    ℙ[μ, Finset.univ.filter fun ω => lam ≤ M.X n ω - M.X 0 ω] ≤
      exp (-(lam ^ 2) / (2 * sumSq c n)) := by
  -- Edge case: `lam = 0` is trivial since probability ≤ 1 = exp 0
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
    exact Event.leone μ _
  · -- Pick the optimal `t = lam / sumSq c n > 0`
    set t := lam / sumSq c n
    have ht : 0 < t := div_pos hlam_pos hS
    -- Event equivalence: `lam ≤ M_n - M_0 ↔ exp (t * lam) ≤ exp (t * (M_n - M_0))`
    have hev :
        (Finset.univ.filter fun ω => lam ≤ M.X n ω - M.X 0 ω) =
          (Finset.univ.filter fun ω =>
            exp (t * lam) ≤ exp (t * (M.X n ω - M.X 0 ω))) := by
      ext ω
      simp [exp_le_exp, mul_le_mul_iff_right₀ ht]
    calc
      ℙ[μ, Finset.univ.filter fun ω => lam ≤ M.X n ω - M.X 0 ω]
        = ℙ[μ, Finset.univ.filter fun ω =>
            exp (t * lam) ≤ exp (t * (M.X n ω - M.X 0 ω))] := by
              rw [hev]
      _ ≤ 𝔼[μ, fun ω => exp (t * (M.X n ω - M.X 0 ω))] / exp (t * lam) := by
              rw [le_div_iff₀ (exp_pos _), mul_comm]
              exact expect_markov_inequality μ
                (fun ω => exp (t * (M.X n ω - M.X 0 ω)))
                (exp (t * lam))
                (fun ω => (exp_pos _).le)
                (exp_pos _)
      _ ≤ exp ((t ^ 2 / 2) * sumSq c n) / exp (t * lam) := by
              exact div_le_div_of_nonneg_right (induct_mgf M hbound n t) (exp_pos _).le
      _ = exp ((t ^ 2 / 2) * sumSq c n - t * lam) := by
              rw [← exp_sub]
      _ = exp (-(lam ^ 2) / (2 * sumSq c n)) := by
              congr 1
              have hS0 : sumSq c n ≠ 0 := ne_of_gt hS
              simp only [t]
              field_simp
              ring
