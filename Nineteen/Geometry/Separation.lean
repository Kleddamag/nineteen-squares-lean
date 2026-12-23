import Nineteen.Statement
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Two unit squares have disjoint interiors if and only if a side normal of one of them separates their centres by
`width`, which is `(1 + |cos (α - β)| + |sin (α - β)|) / 2` for squares at the angles `α` and `β`. -/
open Real Set

section
variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R]

def dot (u v : R × R) : R := u.1 * v.1 + u.2 * v.2
def cross (u v : R × R) : R := u.1 * v.2 - u.2 * v.1

/-- `k` quarter turns. The signed side normals of a square with direction `u` are the `turn k u`. -/
def turn : Fin 4 → R × R → R × R
  | 0, u => u
  | 1, u => (-u.2, u.1)
  | 2, u => (-u.1, -u.2)
  | 3, u => (u.2, -u.1)
end

noncomputable def dir (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

/-- Distance along a side normal at which unit squares with directions `u` and `v` separate. -/
noncomputable def width (u v : ℝ × ℝ) : ℝ := (1 + |dot u v| + |cross u v|) / 2

/-! ### Directions -/

theorem dot_dir (θ : ℝ) : dot (dir θ) (dir θ) = 1 := by simp [dot, dir, ← sq]

theorem dot_dir_dir (α β : ℝ) : dot (dir α) (dir β) = cos (α - β) := by rw [cos_sub]; simp only [dot, dir]

theorem dot_turn (k : Fin 4) (u : ℝ × ℝ) : dot (turn k u) (turn k u) = dot u u := by
  fin_cases k <;> simp only [dot, turn] <;> ring

theorem turn_turn (i j : Fin 4) (u : ℝ × ℝ) : turn i (turn j u) = turn (i + j) u := by
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem width_comm (u v : ℝ × ℝ) : width u v = width v u := by
  simp only [width, dot, cross, abs_sub_comm (u.1 * v.2), mul_comm]

theorem width_turn (k : Fin 4) (u v : ℝ × ℝ) : width (turn k u) v = width u v := by
  have h (a b c d : ℝ) (h : a = c ∧ b = d ∨ a = d ∧ b = -c ∨ a = -c ∧ b = -d ∨ a = -d ∧ b = c) :
      (1 + |a| + |b|) / 2 = (1 + |c| + |d|) / 2 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [add_right_comm]
  refine h _ _ _ _ ?_
  fin_cases k <;> simp [dot, cross, turn] <;> grind

theorem one_le_width {u v : ℝ × ℝ} (hu : dot u u = 1) (hv : dot v v = 1) : 1 ≤ width u v := by
  have : |dot u v| ^ 2 + |cross u v| ^ 2 = 1 := by simp only [dot, cross, sq_abs] at *; grind
  rw [width]
  nlinarith [abs_nonneg (dot u v), abs_nonneg (cross u v)]

/-! ### One square -/

/-- A square is a ball in the coordinates along its sides. -/
theorem square_eq (z : ℝ × ℝ) (θ : ℝ) : square z θ = (fun p => (dot (dir θ) p, cross (dir θ) p)) ⁻¹'
    Metric.closedBall (dot (dir θ) z, cross (dir θ) z) (1 / 2) := by
  ext p
  simp only [square, dot, cross, dir, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, Prod.dist_eq, dist_eq,
    max_le_iff]
  ring_nf

theorem convex_square (z : ℝ × ℝ) (θ : ℝ) : Convex ℝ (square z θ) := by
  rw [square_eq]
  refine (convex_closedBall _ _).is_linear_preimage ⟨?_, ?_⟩ <;> intros <;> ext <;> simp [dot, cross] <;> ring

theorem center_mem (z : ℝ × ℝ) (θ : ℝ) : z ∈ interior (square z θ) := by
  rw [square_eq]
  refine preimage_interior_subset_interior_preimage (by unfold dot cross; fun_prop) ?_
  exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))

theorem subset_closure_interior (z : ℝ × ℝ) (θ : ℝ) : square z θ ⊆ closure (interior (square z θ)) := by
  rw [(convex_square z θ).closure_interior_eq_closure_of_nonempty_interior ⟨z, center_mem z θ⟩]
  exact subset_closure

/-- A quarter turn doesn't change a square … -/
theorem square_periodic : Function.Periodic (fun θ z => square z θ) (π / 2) := fun θ => by
  ext z p
  simp only [square, mem_ofPred_eq, cos_add_pi_div_two, sin_add_pi_div_two]
  grind

/-- … so it has an angle in the first quadrant. -/
theorem exists_angle (θ : ℝ) : ∃ θ' ∈ Icc 0 (π / 2), ∀ z, square z θ = square z θ' := by
  obtain ⟨θ', h', e⟩ := square_periodic.exists_mem_Ico₀ (by positivity) θ
  exact ⟨θ', Ico_subset_Icc_self h', congrFun e⟩

/-- The corner between the normals `turn k u` and `turn (k + 1) u`. -/
theorem corner_mem (z : ℝ × ℝ) (θ : ℝ) (k : Fin 4) :
    z + (1 / 2 : ℝ) • (turn k (dir θ) + turn 1 (turn k (dir θ))) ∈ square z θ := by
  have := cos_sq_add_sin_sq θ
  fin_cases k <;> simp [square, turn, dir, abs_le] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- A turned square is wider: the walls keep its centre at the distance `(|cos θ| + |sin θ|) / 2`. -/
theorem wall {z : ℝ × ℝ} {θ S : ℝ} (h : square z θ ⊆ Icc 0 S ×ˢ Icc 0 S) :
    let r := (|cos θ| + |sin θ|) / 2; z ∈ Icc r (S - r) ×ˢ Icc r (S - r) := by
  have h0 := h (corner_mem z θ 0)
  have h1 := h (corner_mem z θ 1)
  have h2 := h (corner_mem z θ 2)
  have h3 := h (corner_mem z θ 3)
  simp [turn, dir, -Icc_prod_Icc] at h0 h1 h2 h3
  rcases abs_cases (cos θ) with ⟨c, -⟩ | ⟨c, -⟩ <;> rcases abs_cases (sin θ) with ⟨s, -⟩ | ⟨s, -⟩ <;> rw [c, s] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Half the width of a square along any vector `n`. -/
theorem abs_dot_le {z p : ℝ × ℝ} {θ : ℝ} (h : p ∈ square z θ) (n : ℝ × ℝ) :
    |dot n (p - z)| ≤ width n (dir θ) - 1 / 2 := by
  have e : dot n (p - z) = dot n (dir θ) * ((p.1 - z.1) * cos θ + (p.2 - z.2) * sin θ) +
      -cross n (dir θ) * ((p.2 - z.2) * cos θ - (p.1 - z.1) * sin θ) := by
    simp only [dot, cross, dir, Prod.fst_sub, Prod.snd_sub]
    linear_combination -(n.1 * (p.1 - z.1) + n.2 * (p.2 - z.2)) * cos_sq_add_sin_sq θ
  rw [e, width]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  nlinarith [mul_le_mul_of_nonneg_left h.1 (abs_nonneg (dot n (dir θ))),
    mul_le_mul_of_nonneg_left h.2 (abs_nonneg (cross n (dir θ)))]

/-! ### Two squares -/

/-- Every vector `g ≠ 0` lies in one of the four quadrants between neighbouring normals of a square. -/
theorem exists_quadrant (θ : ℝ) {g : ℝ × ℝ} (h : g ≠ 0) :
    ∃ k, 0 < dot (turn k (dir θ)) g ∧ 0 ≤ cross (turn k (dir θ)) g := by
  by_contra! H
  have h0 := H 0; have h1 := H 1; have h2 := H 2; have h3 := H 3
  simp only [turn, dot, cross, dir] at h0 h1 h2 h3
  have hX : cos θ * g.1 + sin θ * g.2 = 0 := by grind
  have hY : cos θ * g.2 - sin θ * g.1 = 0 := by grind
  have := cos_sq_add_sin_sq θ
  exact h (Prod.ext (by simp; grind) (by simp; grind))

/-- Let `g` lie in the first quadrant of the normals `e` and of the normals `f`, with `f` on the left of `e`. Then `g`
is a combination of `f` and `turn 1 e`; so if `g` separates two squares, `f` or `turn 1 e` does. -/
theorem sector {e f g D : ℝ × ℝ} (he : dot e e = 1) (hf : dot f f = 1) (h1 : 0 < dot e g ∧ 0 ≤ cross e g)
    (h2 : 0 < dot f g ∧ 0 ≤ cross f g) (h : dot e g + cross e g + dot f g + cross f g ≤ 2 * dot g D)
    (hs : 0 ≤ cross e f) :
    width e f ≤ dot f D ∨ width e f ≤ dot (turn 1 e) D := by
  have hc : 0 < dot e f := by
    have : dot g g * dot e f = dot e g * dot f g + cross e g * cross f g := by simp only [dot, cross]; ring
    refine pos_of_mul_pos_right (a := dot g g) ?_ (by simp only [dot, ← sq]; positivity)
    nlinarith
  by_contra! H
  rw [width, abs_of_pos hc, abs_of_nonneg hs] at H
  have key : dot e g * (1 + dot e f + cross e f - 2 * dot f D) +
      cross f g * (1 + dot e f + cross e f - 2 * dot (turn 1 e) D) =
      dot e f * (dot e g + cross e g + dot f g + cross f g - 2 * dot g D) := by
    simp only [dot, cross, turn] at *
    grind
  nlinarith

/-- **Separation.** If unit squares at the angles `α`, `β` have disjoint interiors, some signed side
normal of one of them separates the centres by `width`. -/
theorem separation {x y : ℝ × ℝ} {α β : ℝ} (h : Disjoint (interior (square x α)) (interior (square y β))) :
    ∃ k, width (dir α) (dir β) ≤ dot (turn k (dir α)) (y - x) ∨
      width (dir α) (dir β) ≤ dot (turn k (dir β)) (y - x) := by
  obtain ⟨f, t, f0, hx, hy⟩ := geometric_hahn_banach_of_nonempty_interior (convex_square x α) (convex_square y β)
    ((h.closure_right isOpen_interior).mono_right (subset_closure_interior y β)) ⟨x, center_mem x α⟩
    ⟨y, interior_subset (center_mem y β)⟩
  obtain ⟨g, hf⟩ : ∃ g, ∀ p, f p = dot g p := ⟨(f (1, 0), f (0, 1)), fun p => by
    rw [show p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • (0, 1) by simp, map_add, map_smul, map_smul]; simp [dot, mul_comm]⟩
  have g0 : g ≠ 0 := fun h => f0 (ContinuousLinearMap.ext fun p => by simp [hf, h, dot])
  obtain ⟨i, hi⟩ := exists_quadrant α g0
  obtain ⟨j, hj⟩ := exists_quadrant β g0
  have h1 := hx _ (corner_mem x α i)
  have h2 := hy _ (corner_mem y β (2 + j))
  rw [← turn_turn] at h2
  have ei := (dot_turn i _).trans (dot_dir α)
  have ej := (dot_turn j _).trans (dot_dir β)
  rw [← width_turn i, width_comm, ← width_turn j]
  have ti := turn_turn 1 i (dir α)
  have tj := turn_turn 1 j (dir β)
  generalize he : turn i (dir α) = e at *
  generalize he' : turn j (dir β) = e' at *
  have h : dot e g + cross e g + dot e' g + cross e' g ≤ 2 * dot g (y - x) := by
    simp [hf, dot, cross, turn] at *; linarith
  rcases le_total 0 (cross e e') with hs | hs
  · rw [width_comm]
    exact (sector ei ej hi hj h hs).elim (fun h => ⟨j, .inr (he' ▸ h)⟩) fun h => ⟨1 + i, .inl (ti ▸ h)⟩
  · have hs : 0 ≤ cross e' e := by simp only [cross] at *; linarith
    exact (sector ej ei hj hi (by linarith) hs).elim (fun h => ⟨i, .inl (he ▸ h)⟩) fun h => ⟨1 + j, .inr (tj ▸ h)⟩

/-- The converse of `separation`, for a side normal of the first square. -/
theorem disjoint_of_width {x y : ℝ × ℝ} {α β : ℝ} {k : Fin 4}
    (h : width (dir α) (dir β) ≤ dot (turn k (dir α)) (y - x)) :
    Disjoint (interior (square x α)) (interior (square y β)) := by
  refine Set.disjoint_left.2 fun p hp hq => ?_
  -- a point that lies a little further along the normal is still in the first square
  have hc : Continuous fun ε : ℝ => p + ε • turn k (dir α) := by fun_prop
  obtain ⟨ε, h1, h0 : 0 < ε⟩ := (((hc.tendsto' 0 p (by simp)).eventually (isOpen_interior.mem_nhds hp)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  have a1 := (abs_le.1 (abs_dot_le (interior_subset h1) (turn k (dir α)))).2
  have a2 := (abs_le.1 (abs_dot_le (interior_subset hq) (turn k (dir α)))).1
  have e : dot (turn k (dir α)) (p + ε • turn k (dir α) - x) = dot (turn k (dir α)) (p - y) +
    dot (turn k (dir α)) (y - x) + ε * dot (turn k (dir α)) (turn k (dir α)) := by simp [dot]; ring
  have self : width (dir α) (dir α) = 1 := by simp [width, dot_dir, cross, mul_comm]
  rw [dot_turn, dot_dir] at e
  rw [width_turn] at a1 a2
  linarith
