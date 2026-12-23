import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! When a point lies in a convex polygon that is given by its corners. -/

/-- `p` lies in the convex hull of the corners `l`: in every half-plane that contains them. -/
def Hull (l : List (ℤ × ℤ)) (p : ℝ × ℝ) : Prop := ∀ a b c : ℝ, (∀ v ∈ l, a * v.1 + b * v.2 ≤ c) → a * p.1 + b * p.2 ≤ c

/-- Not negative if `p` lies to the left of the way from `u` to `v`. -/
def left (u v : ℤ × ℤ) (p : ℝ × ℝ) : ℝ := (v.1 - u.1) * (p.2 - u.2) - (v.2 - u.2) * (p.1 - u.1)
/-- The polygon that starts at `u` and goes on along the list runs counterclockwise, seen from `u`, and `p` lies to the left of all its edges
but the first. -/
def Inside (u : ℤ × ℤ) (p : ℝ × ℝ) : List (ℤ × ℤ) → Prop
  | v :: w :: l => 0 < left u v (w.1, w.2) ∧ 0 ≤ left v w p ∧ Inside u p (w :: l)
  | [v] => 0 ≤ left v u p
  | [] => True

/-- Such a point lies in the hull: the diagonals from `u` cut the polygon into triangles, and one of them holds `p`. -/
theorem Hull.of_inside {u : ℤ × ℤ} {p : ℝ × ℝ} : ∀ {l : List (ℤ × ℤ)} {v w}, 0 ≤ left u v p → Inside u p (v :: w :: l) →
    Hull (u :: v :: w :: l) p := by
  have tri {v w : ℤ × ℤ} (h0 : 0 < left u v (w.1, w.2)) (h1 : 0 ≤ left u v p) (h2 : 0 ≤ left v w p)
      (h3 : 0 ≤ left w u p) : Hull [u, v, w] p := fun a b c H => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
    refine le_of_mul_le_mul_left ?_ h0
    simp only [left] at *
    linarith [mul_le_mul_of_nonneg_left H.1 h2, mul_le_mul_of_nonneg_left H.2.1 h3, mul_le_mul_of_nonneg_left H.2.2 h1]
  intro l
  induction l with
  | nil => exact fun h1 ⟨h0, h2, h3⟩ => tri h0 h1 h2 h3
  | cons x l ih =>
    intro v w h1 ⟨h0, h2, h3⟩ a b c H
    by_cases h : 0 ≤ left w u p
    · exact tri h0 h1 h2 h a b c fun v hv => H v (by simp at hv ⊢; tauto)
    · exact ih (by simp only [left] at *; linarith) h3 a b c fun v hv => H v (by simp at hv ⊢; tauto)
