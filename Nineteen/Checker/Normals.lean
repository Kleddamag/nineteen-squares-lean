import Nineteen.Geometry.Separation

/-! With the angles known only up to intervals ("bins"), finitely many normals suffice: those at the ends of the two bins. The reason is
that a linear function that is negative at two vectors is negative at all vectors between them. The ends may be any integer vectors, so that
no angles and no roots are left. -/
open Real Set

/-- `w` lies between `u 0` and `u 1`. -/
def Between (u : Fin 2 → ℝ × ℝ) (w : ℝ × ℝ) : Prop := ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ w = s • u 0 + t • u 1

theorem Between.of_cross {u : Fin 2 → ℝ × ℝ} {w : ℝ × ℝ} (h : 0 < cross (u 0) (u 1)) (h0 : 0 ≤ cross (u 0) w) (h1 : 0 ≤ cross w (u 1)) :
    Between u w := by
  refine ⟨_, _, div_nonneg h1 h.le, div_nonneg h0 h.le, ?_⟩
  ext <;> simp <;> field_simp <;> simp only [cross] <;> ring

theorem dot_le {u v : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) (hu : dot u u ≤ r ^ 2) (hv : dot v v = 1) : dot u v ≤ r := by
  have : dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by simp only [dot, cross]; ring
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (cross u v)]) hr).2

/-- What holds at both ends, in proportion to bounds `r` for their lengths, holds for the unit vectors between them. -/
theorem Between.le {v : Fin 2 → ℝ × ℝ} {r : Fin 2 → ℝ} {w z : ℝ × ℝ} {m : ℝ} (h : Between v w) (hr : ∀ j, 0 ≤ r j)
    (hv : ∀ j, dot (v j) (v j) ≤ r j ^ 2) (hw : dot w w = 1) (hm : 0 ≤ m) (hz : ∀ j, m * r j ≤ dot (v j) z) : m ≤ dot w z := by
  have l (j) := dot_le (hr j) (hv j) hw
  obtain ⟨s, t, hs, ht, e⟩ := h
  have e (z) : dot w z = s * dot (v 0) z + t * dot (v 1) z := by rw [e]; simp [dot]; ring
  rw [e] at hw ⊢
  have : 1 ≤ s * r 0 + t * r 1 := hw ▸ add_le_add (mul_le_mul_of_nonneg_left (l 0) hs) (mul_le_mul_of_nonneg_left (l 1) ht)
  nlinarith [mul_le_mul_of_nonneg_left (hz 0) hs, mul_le_mul_of_nonneg_left (hz 1) ht, mul_le_mul_of_nonneg_left this hm]

/-- If a linear function is not negative at a vector between two others, it is not negative at one of these. This is why the ends of the bins
suffice: if a side normal between the ends separates the two squares, one of the two ends does too. -/
theorem Between.exists_end {u : Fin 2 → ℝ × ℝ} {w : ℝ × ℝ} (h : Between u w) (hw : w ≠ 0) {f : ℝ × ℝ → ℝ} (hf : IsLinearMap ℝ f) (h0 : 0 ≤ f w) :
    ∃ e, 0 ≤ f (u e) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  by_contra! H
  rw [hf.map_add, hf.map_smul, hf.map_smul, smul_eq_mul, smul_eq_mul] at h0
  rcases hs.eq_or_lt with rfl | hs <;> rcases ht.eq_or_lt with rfl | ht
  · simp at hw
  all_goals nlinarith [H 0, H 1]
