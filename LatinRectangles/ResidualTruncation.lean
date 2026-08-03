import LatinRectangles.TruncationExistence

/-!
# A uniform cutoff for all residual matrices in a sublinear range
-/

open Filter
open scoped Topology

namespace LatinRectangles

theorem eventually_valid_residual_truncation
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ m ≤ K n,
      ValidTruncationParameters n (2 * (m : ℝ))
          (standardTruncationOrder n) ∧
        72 * (standardTruncationOrder n : ℝ) ^ 3 ≤ (n : ℝ) := by
  have htwo : Tendsto
      (fun n : ℕ ↦ (2 * (K n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun n : ℕ ↦ (2 : ℝ) * ((K n : ℝ) / (n : ℝ)))
        atTop (𝓝 ((2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul hK
    simpa [mul_div_assoc] using hmul
  have hvalid := eventually_valid_standardTruncationParameters
    (fun n : ℕ ↦ 2 * (K n : ℝ))
    (by filter_upwards [] with n; positivity) htwo
  filter_upwards [hvalid,
    eventually_const_mul_standardTruncationOrder_cube_le 72 (by norm_num)]
      with n hn hthreshold
  intro m hm
  have hmreal : 2 * (m : ℝ) ≤ 2 * (K n : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 hm)
  exact ⟨hn.mono_s (by positivity) hmreal, hthreshold⟩

end LatinRectangles
