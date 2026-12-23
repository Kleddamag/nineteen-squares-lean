import Nineteen.Statement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! The claim once more, in everyday terms: no angles, no coordinates of centres. A square of side `s` is any set in the Euclidean plane that is the
image of `[0, s] × [0, s]` under a map that keeps all distances. So the big square, too, may stand anywhere, turned as you like. The unit squares lie in it,
and no two of them have an inner point in common. `fits_iff` proves that this says the same as `Statement.lean`, for every number of squares and every side. -/
open Real Set
namespace Own

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def box (s : ℝ) : Set Plane := {p | ∀ i, 0 ≤ p i ∧ p i ≤ s}
def SquareOfSide (s : ℝ) (Q : Set Plane) : Prop := ∃ f : Plane → Plane, Isometry f ∧ Q = f '' box s

/-- `n` unit squares fit into a square of side `s`. -/
def Fits (n : ℕ) (s : ℝ) : Prop :=
  ∃ Q, SquareOfSide s Q ∧ ∃ q : Fin n → Set Plane, (∀ i, SquareOfSide 1 (q i) ∧ q i ⊆ Q) ∧ ∀ i j, i ≠ j → interior (q i ∩ q j) = ∅

/-! The rest is the proof that both say the same. -/

/-- the points as pairs, as in `Statement.lean`; both planes have the same open sets -/
noncomputable def φ : Plane ≃ₜ ℝ × ℝ := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow

/-- a map that keeps distances is onto and has an inverse -/
noncomputable def equiv {f : Plane → Plane} (h : Isometry f) : Plane ≃ᵃⁱ[ℝ] Plane := h.affineIsometryOfStrictConvexSpace.toAffineIsometryEquiv rfl

theorem image_box (s : ℝ) : φ '' box s = Icc 0 s ×ˢ Icc 0 s := by
  ext x; obtain ⟨p, rfl⟩ := φ.surjective x
  rw [φ.injective.mem_set_image]; exact Fin.forall_fin_two

theorem image_eq {f : Plane → Plane} (h : Isometry f) {z : ℝ × ℝ} {θ : ℝ} (X : ∀ p, (f p 0 - z.1) * cos θ + (f p 1 - z.2) * sin θ = p 0 - 1 / 2)
    (Y : ∀ p, |(f p 1 - z.2) * cos θ - (f p 0 - z.1) * sin θ| = |p 1 - 1 / 2|) : φ '' (f '' box 1) = square z θ := by
  ext x; obtain ⟨q, rfl⟩ := φ.surjective x; obtain ⟨p, rfl⟩ : ∃ p, f p = q := (equiv h).surjective q
  rw [φ.injective.mem_set_image, h.injective.mem_set_image]
  change (∀ i, 0 ≤ p i ∧ p i ≤ 1) ↔ |(f p 0 - z.1) * cos θ + (f p 1 - z.2) * sin θ| ≤ 1 / 2 ∧ |(f p 1 - z.2) * cos θ - (f p 0 - z.1) * sin θ| ≤ 1 / 2
  rw [X, Y, Fin.forall_fin_two, abs_le, abs_le]
  constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- every image of the unit square, mirrored or not, is a `square` -/
theorem exists_square {f : Plane → Plane} (h : Isometry f) : ∃ z θ, φ '' (f '' box 1) = square z θ := by
  let L := (equiv h).linearIsometryEquiv
  have dot (a b : Plane) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have diff (p c) : L (p - c) = f p - f c := (equiv h).map_vsub p c
  let e : Plane := !₂[1, 0]
  have ve := L.inner_map_map e e; rw [dot, dot] at ve; simp [e] at ve
  obtain ⟨θ, h0, h1⟩ : ∃ θ, cos θ = L e 0 ∧ sin θ = L e 1 := by
    have n : ‖(⟨L e 0, L e 1⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one, ve]
    exact ⟨_, by rw [Complex.cos_arg (norm_ne_zero_iff.1 (n ▸ one_ne_zero)), n, div_one], by rw [Complex.sin_arg, n, div_one]⟩
  -- the other direction of the square comes from `(0, 1)` or `(0, -1)`
  obtain ⟨u, hu⟩ := L.surjective !₂[-sin θ, cos θ]
  have u0 := L.inner_map_map u e; have uu := L.inner_map_map u u
  rw [hu, dot, dot, ← h0, ← h1] at u0; rw [hu, dot, dot] at uu; simp [e] at u0 uu
  have u1 : |u 1| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; nlinarith [cos_sq_add_sin_sq θ]
  let c : Plane := !₂[1 / 2, 1 / 2]
  refine ⟨φ (f c), θ, image_eq h (fun p => ?_) fun p => ?_⟩
  · change (f p 0 - f c 0) * cos θ + (f p 1 - f c 1) * sin θ = _
    have := L.inner_map_map (p - c) e
    rw [diff, dot, dot, ← h0, ← h1] at this; simpa [e, c] using this
  · change |(f p 1 - f c 1) * cos θ - (f p 0 - f c 0) * sin θ| = _
    have := L.inner_map_map (p - c) u
    rw [diff, hu, dot, dot, ← u0] at this
    trans |(p 1 - 1 / 2) * u 1|
    · congr 1; simp [c] at this ⊢; linarith
    · rw [abs_mul, u1, mul_one]

/-- every `square` is an image of the unit square -/
theorem exists_isometry (z : ℝ × ℝ) (θ : ℝ) : ∃ f : Plane → Plane, Isometry f ∧ φ '' (f '' box 1) = square z θ := by
  have cs := cos_sq_add_sin_sq θ
  let f (p : Plane) : Plane := !₂[z.1 + (p 0 - 1 / 2) * cos θ - (p 1 - 1 / 2) * sin θ, z.2 + (p 0 - 1 / 2) * sin θ + (p 1 - 1 / 2) * cos θ]
  have h : Isometry f := Isometry.of_dist_eq fun p q => by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, f, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * cs
  refine ⟨f, h, image_eq h (fun p => ?_) fun p => congrArg _ ?_⟩ <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination (p 0 - 1 / 2) * cs
  · linear_combination (p 1 - 1 / 2) * cs

theorem apart_iff (H : Plane ≃ₜ ℝ × ℝ) (A B : Set Plane) : Disjoint (interior (H '' A)) (interior (H '' B)) ↔ interior (A ∩ B) = ∅ := by
  rw [← H.image_interior, ← H.image_interior, disjoint_image_iff H.injective, interior_inter, disjoint_iff_inter_eq_empty]

/-- **Both statements say the same**, for every number of squares and every side. -/
theorem fits_iff {n : ℕ} {s : ℝ} : Fits n s ↔ Packs n s := by
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, q, hq, hd⟩
    -- the big square goes back to `[0, s] × [0, s]`, and the others with it
    let G := equiv hg
    let H : Plane ≃ₜ ℝ × ℝ := G.symm.toHomeomorph.trans φ
    have sq (i) : ∃ z θ, H '' q i = square z θ := by
      obtain ⟨f, hf, e⟩ := (hq i).1
      obtain ⟨z, θ, h⟩ := exists_square (G.symm.isometry.comp hf)
      exact ⟨z, θ, by rw [← h, e, image_comp, ← image_comp φ]; rfl⟩
    choose z θ hz using sq
    refine ⟨z, θ, fun i => ?_, fun i j hij => by rw [← hz, ← hz, apart_iff]; exact hd i j hij⟩
    rw [← hz, ← image_box]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (hq i).2 hp
    exact ⟨b, hb, congrArg φ (G.symm_apply_apply b).symm⟩
  · rintro ⟨z, θ, hin, hd⟩
    choose f hf e using fun i => exists_isometry (z i) (θ i)
    refine ⟨box s, ⟨id, isometry_id, (image_id _).symm⟩, fun i => f i '' box 1, fun i => ⟨⟨_, hf i, rfl⟩, ?_⟩, fun i j hij => ?_⟩
    · rw [← image_subset_image_iff φ.injective, e, image_box]; exact hin i
    · rw [← apart_iff φ, e, e]; exact hd i j hij

/-- the theorem in these terms -/
theorem goal_iff : IsLeast {s | Fits 19 s} (3 + 4 * √2 / 3) ↔ Goal := by simp only [fits_iff, Goal]
end Own
