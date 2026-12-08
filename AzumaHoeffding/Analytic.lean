import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Analytic Helper Lemma (`Analytic`)

The single pure-calculus inequality needed by the Azuma–Hoeffding proof
(Lemma 3 in `docs/azuma_hoeffding_proof.pdf`), separated from the probability
modules so the probabilistic proof stays self-contained.
-/

/-- **One-step exponential bound for Azuma–Hoeffding:**
For any `t : ℝ` and `c ≥ 0`, there exists a constant slope `a : ℝ` (depending only on `t` and `c`)
such that for all `x` with `|x| ≤ c`:
`exp (t * x) ≤ exp (t^2 * c^2 / 2) + a * x`. -/
theorem exp_le_linear_plus_mgf (t c : ℝ) (hc : 0 ≤ c) :
    ∃ a : ℝ, ∀ x : ℝ, |x| ≤ c →
      Real.exp (t * x) ≤ Real.exp (t ^ 2 * c ^ 2 / 2) + a * x := by
  sorry
