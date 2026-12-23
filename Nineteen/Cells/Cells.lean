import Nineteen.Cells.Cover
import Nineteen.Geometry.Polygon
import Nineteen.Cells.Shapes

/-! Every centre of a packing lies in one of the 24 cells of `Cells/Shapes.lean`, and the symmetries of the box permute the cells. -/
namespace Places
/-- The point `p`, measured from the middle of the box, lies in the cell `c`. -/
def At (c : ℕ) (p : ℝ × ℝ) : Prop := Hull (corners c) (500000 * p.1, 500000 * p.2)
/-- The cells under `(x, y) ↦ (y, x)` and `(x, y) ↦ (-x, y)`. -/
def swap : Fin 24 → Fin 24 := ![1, 0, 3, 2, 4, 7, 6, 5, 9, 8, 11, 10, 12, 15, 14, 13, 17, 16, 19, 18, 21, 20, 23, 22]
def flip : Fin 24 → Fin 24 := ![2, 1, 0, 3, 5, 4, 7, 6, 10, 9, 8, 11, 13, 12, 15, 14, 23, 18, 17, 20, 19, 22, 21, 16]

theorem at_swap {c : Fin 24} {p : ℝ × ℝ} (h : At c p) : At (swap c) (p.2, p.1) := fun a b d H => by
  have e := (by decide +kernel : ∀ c : Fin 24, ∀ v ∈ corners c, (v.2, v.1) ∈ corners (swap c)) c
  linarith [h b a d fun v hv => by linarith [H _ (e v hv)]]
theorem at_flip {c : Fin 24} {p : ℝ × ℝ} (h : At c p) : At (flip c) (-p.1, p.2) := fun a b d H => by
  have e := (by decide +kernel : ∀ c : Fin 24, ∀ v ∈ corners c, (-v.1, v.2) ∈ corners (flip c)) c
  linarith [h (-a) b d fun v hv => by have := H _ (e v hv); push_cast at this; linarith]

/-- Proves that `p` lies in the cell `c`. -/
local macro "cell" c:term:max : tactic => `(tactic| (refine ⟨$c, .of_inside ?_ ?_⟩ <;>
  norm_num [left, Inside, A, B, C, D, E, W, m, s] at * <;> (try constructorm* _ ∧ _) <;> linarith))

/-- The cells cover the square of the centres. -/
theorem cover {p : ℝ × ℝ} (h : |p.1| ≤ (4.88562 - 1) / 2 ∧ |p.2| ≤ (4.88562 - 1) / 2) : ∃ c : Fin 24, At c p := by
  obtain ⟨x, y⟩ := p
  wlog hx : 0 ≤ x generalizing x -- by symmetry an eighth of the square is enough
  · exact have ⟨_, hc⟩ := this (-x) (by simpa using h) (by linarith); ⟨_, by simpa using at_flip hc⟩
  wlog hy : 0 ≤ y generalizing y
  · exact have ⟨_, hc⟩ := this (-y) (by simpa using h) (by linarith); ⟨_, by simpa using at_swap (at_flip (at_swap hc))⟩
  wlog hxy : y ≤ x generalizing x y
  · exact have ⟨_, hc⟩ := this y hy x h.symm hx (by linarith); ⟨_, at_swap hc⟩
  replace h := (abs_le.1 h.1).2
  -- cuts along the edges of the cells; the second case is on the left of the way from `u` to `v`
  have cut (u v : ℤ × ℤ) := le_total (left u v (500000 * x, 500000 * y)) 0
  rcases cut B D with h1 | h1
  · rcases cut E B with h2 | h2
    · rcases cut D W with h3 | h3; exacts [by cell 16, by cell 12]
    · cell 8
  · rcases cut (m A) A with h2 | h2
    · rcases cut A B with h3 | h3; · cell 8
      rcases cut D (s D) with h4 | h4; exacts [by cell 12, by cell 4]
    · rcases cut C A with h3 | h3; exacts [by cell 0, by cell 4]

/-- The 24 cells in the box of side 4.88562, a hair more than `3 + 4√2 / 3`. -/
noncomputable def _root_.cells : Cells 24 :=
  { side := 4.88562, At, swap, flip, cover, at_swap, at_flip,
    swap_swap := (by decide +kernel : ∀ c, swap (swap c) = c), flip_flip := (by decide +kernel : ∀ c, flip (flip c) = c) }
end Places
