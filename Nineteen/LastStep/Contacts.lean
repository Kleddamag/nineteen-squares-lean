import Nineteen.Geometry.Ball

/-! Beyond which side of a square a point lies that is not inside it, if the place of the square is known roughly: `Clear` rules out the other three sides, by ball
arithmetic over `ℚ` that the kernel evaluates. -/
open Real Ball

theorem inside {z p : ℝ × ℝ} {θ : ℝ} (h : ∀ k, dot (turn k (dir θ)) (z - p) < 1 / 2) : p ∈ interior (square z θ) := by
  refine mem_interior.2 ⟨{p | ∀ k, dot (turn k (dir θ)) (z - p) < 1 / 2}, fun q hq => ?_, ?_, h⟩
  · have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
    simp [dot, turn, dir] at h0 h1 h2 h3
    refine ⟨abs_le.2 ?_, abs_le.2 ?_⟩ <;> constructor <;> linarith
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by unfold dot; fun_prop) continuous_const

theorem go_mem {z : ℝ × ℝ} {θ a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) : go z (dir θ) a b ∈ square z θ := by
  simp only [square, go, dir, Set.mem_ofPred_eq]
  constructor
  · convert ha using 2; linear_combination a * cos_sq_add_sin_sq θ
  · convert hb using 2; linear_combination b * cos_sq_add_sin_sq θ

theorem mem_abs {x : ℝ} {I : Ball} (h : x ∈ I) : |x| ≤ |(I.m : ℝ)| + I.r := by
  linarith [abs_sub_abs_le_abs_sub x I.m, show |x - I.m| ≤ I.r from h]

section
variable {n : ℕ} {T : Rough n} {S : ℝ} {z : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (hT : Fits T z θ)
  {p : ℝ × ℝ} {P : Ball × Ball}
include hT

/-- *Out:* a point that is not inside square `j` lies beyond the only side that the table allows. -/
theorem out {j k} (hp : p ∉ interior (square (z j) (θ j))) (hP : In p P) (h : Clear T P j k) :
    1 / 2 ≤ dot (turn k (dir (θ j))) (z j - p) := by
  by_contra! H
  refine hp (inside fun l => ?_)
  rcases h l with rfl | h
  · exact H
  have h := (Rat.cast_lt (K := ℝ)).2 h
  push_cast at h
  linarith [(abs_le.1 (show |_ - _| ≤ _ from ((hT j).2.turn l).dot ((hT j).1.sub hP))).2]
end
