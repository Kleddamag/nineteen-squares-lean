import Nineteen.Geometry.Separation
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! Wainwright's packing of side `3 + 4√2 / 3`: eleven upright squares, and eight turned by 45 degrees. All its numbers are
`(a + b√2) / 6` with integers `a` and `b`, so the kernel checks the packing exactly, in the ring `ℤ√2`.

The centres and angles are taken from the table in section 1 of `PROOF.md` in Migael Strydom's proof (https://github.com/migaelstrydom/s19-square-packing, v1.1),
Copyright 2026 Migael Strydom, Apache License 2.0 (see `LICENSES.md`). Changed here: times six, written as `a + b√2` with integers, and its square 15 stands
eleventh. That this is a packing is proved here. -/
open Real Set

namespace Upper

/-- `⟨a, b⟩` is `a + b√2`. -/
noncomputable abbrev φ : ℤ√2 →+* ℝ := Zsqrtd.toReal zero_le_two

/-- `a + b√2` isn't negative, because it isn't with 1.4142 and with 1.4143 in the place of `√2`. -/
def Pos (x : ℤ√2) : Prop := 0 ≤ 10000 * x.re + 14142 * x.im ∧ 0 ≤ 10000 * x.re + 14143 * x.im
instance (x : ℤ√2) : Decidable (Pos x) := instDecidableAnd

theorem Pos.real {x : ℤ√2} (h : Pos x) : 0 ≤ φ x := by
  have h1 : (0 : ℝ) ≤ 10000 * x.re + 14142 * x.im := by exact_mod_cast h.1
  have h2 : (0 : ℝ) ≤ 10000 * x.re + 14143 * x.im := by exact_mod_cast h.2
  have a : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have b : √2 ≤ 1.4143 := sqrt_le_iff.2 (by norm_num)
  simp only [φ, Zsqrtd.toReal_apply, Int.cast_ofNat]
  linarith [mul_nonneg h1 (sub_nonneg.2 b), mul_nonneg h2 (sub_nonneg.2 a)]

/-- six times the side of the box -/
def L : ℤ√2 := ⟨18, 8⟩

/-- six times the centres; the last eight squares are turned -/
def z : Fin 19 → (ℤ√2) × ℤ√2 := ![(3, L - 3), (9, L - 3), (3, L - 9), (L - 3, 3), (L - 9, 3), (L - 15, 3), (L - 3, 9), (L - 9, 9),
  (L - 3, 15), (L - 3, L - 3), (3, 3), (⟨9, 9⟩, ⟨15, 4⟩), (⟨9, 6⟩, ⟨15, 7⟩), (⟨12, 4⟩, ⟨12, 3⟩), (⟨12, 1⟩, ⟨12, 6⟩), (⟨3, 4⟩, ⟨9, -1⟩),
  (⟨3, 1⟩, ⟨9, 2⟩), (⟨6, 5⟩, ⟨6, 4⟩), (⟨6, 2⟩, ⟨6, 7⟩)]

/-- twice the direction of a side of the square `i` -/
def d (i : Fin 19) : (ℤ√2) × ℤ√2 := if i < 11 then (2, 0) else (⟨0, 1⟩, ⟨0, 1⟩)
/-- the centre of the square `i` … -/
noncomputable abbrev centre (i : Fin 19) : ℝ × ℝ := (φ (z i).1 / 6, φ (z i).2 / 6)
/-- … and its angle -/
noncomputable def θ (i : Fin 19) : ℝ := if i < 11 then 0 else π / 4

theorem dir_eq (i) : dir (θ i) = (φ (d i).1 / 2, φ (d i).2 / 2) := by
  unfold dir θ d; split_ifs <;> simp

/-- twelve times the `width` of two squares -/
def w (i j : Fin 19) : ℤ√2 := if d i = d j then 12 else ⟨6, 6⟩

theorem width_eq (i j) : width (dir (θ i)) (dir (θ j)) = φ (w i j) / 12 := by
  have : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  unfold dir θ w d width dot cross; split_ifs <;> simp_all [abs_of_pos] <;> grind

/-- The normal `k` of the square `i` separates it from the square `j`. -/
def Sep (i j : Fin 19) (k : Fin 4) : Prop := Pos (dot (turn k (d i)) (z j - z i) - w i j)
/-- The coordinate `x` of the square `i` is far enough from both walls. -/
def In (i : Fin 19) (x : ℤ√2) : Prop := Pos (2 * x - (w 0 i - 6)) ∧ Pos (2 * (L - x) - (w 0 i - 6))
instance (i j k) : Decidable (Sep i j k) := inferInstanceAs (Decidable (Pos _))
instance (i x) : Decidable (In i x) := instDecidableAnd

theorem Sep.disjoint {i j k} (h : Sep i j k) :
    Disjoint (interior (square (centre i) (θ i))) (interior (square (centre j) (θ j))) := by
  refine disjoint_of_width (k := k) ?_
  have := h.real
  rw [width_eq, dir_eq]
  fin_cases k <;> simp [dot, turn, -Zsqrtd.toReal_apply] at this ⊢ <;> linarith

theorem In.mem {i x} (h : In i x) {t : ℝ} (ht : |t - φ x / 6| ≤ width (dir (θ 0)) (dir (θ i)) - 1 / 2) : t ∈ Icc 0 (φ L / 6) := by
  have h1 := h.1.real
  have h2 := h.2.real
  rw [width_eq, abs_le] at ht
  simp only [map_sub, map_mul, map_ofNat] at h1 h2
  constructor <;> linarith

/-- Nineteen unit squares fit. -/
theorem upper : Packs 19 (3 + 4 * √2 / 3) := by
  have side : 3 + 4 * √2 / 3 = φ L / 6 := by simp [L]; ring
  rw [side]
  refine ⟨centre, θ, fun i p hp => ?_, fun i j hij => ?_⟩
  · have := (by decide +kernel : ∀ i, In i (z i).1 ∧ In i (z i).2) i
    have hx := abs_dot_le hp (dir (θ 0))
    have hy := abs_dot_le hp (turn 1 (dir (θ 0)))
    rw [width_turn] at hy
    exact ⟨this.1.mem (by simpa [dot, dir, θ] using hx), this.2.mem (by simpa [dot, turn, dir, θ] using hy)⟩
  · obtain ⟨k, h | h⟩ := (by decide +kernel : ∀ i j, i ≠ j → ∃ k, Sep i j k ∨ Sep j i k) i j hij
    exacts [h.disjoint, h.disjoint.symm]
end Upper
