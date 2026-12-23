import Nineteen.Wainwright.Packing
import Nineteen.Certificates.Twins
import Nineteen.LastStep.Five
import Nineteen.Certificates.Impossible
import Nineteen.Cells.Groups

/-! # The smallest square that holds nineteen unit squares has the side `3 + 4√2 / 3`

`Statement.lean` says what this means. Nineteen squares fit (`Upper`). In a smaller box every square has a cell of its own (`one_each`), so five of the
24 cells stay empty. For each choice of these five, a symmetry of the box leads to a group of cells that can't all be filled (`impossible`), or to one of
five groups around Wainwright's packing, which need the full side (`Five.captured`). -/
open Real Set

theorem side_bounds : 4.8856 < 3 + 4 * √2 / 3 ∧ 3 + 4 * √2 / 3 < 4.88562 := by
  have a : 1.41421 < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have b : √2 < 1.414214 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- No cell holds two of the squares: a symmetry moves it to one of the five cells of `Certificates/Twins.lean`. -/
theorem one_each {n : ℕ} (c : Fin 24) : ∃ k, cells.Single n (cells.walk k c) :=
  have ⟨k, h⟩ := (by decide +kernel : ∀ c : Fin 24, ∃ k : Fin 8, (cells.walk k c : ℕ) ∈ kinds) c
  ⟨k, single _ h⟩

/-- **Nineteen squares.** -/
theorem goal : Goal := by
  refine ⟨Upper.upper, fun S ⟨z, θ, h⟩ => not_lt.1 fun small => ?_⟩
  obtain ⟨l, u⟩ := side_bounds
  -- a packing in a smaller box is also one in a box of side 4.8856 or a bit more
  have hm : max S 4.8856 < 3 + 4 * √2 / 3 := max_lt small l
  have hz : Centres (max S 4.8856) fun i => z i - (S / 2, S / 2) :=
    Centres.widen (S := S) ⟨θ, by simpa only [sub_add_cancel] using h⟩ (le_max_left ..)
  obtain ⟨k, -, g, hg, has⟩ := cells.search (n := 19) (special := Five.classes) one_each impossible covered (hm.trans u).le hz
  exact hm.not_ge (Five.captured g hg _ ⟨le_max_right .., (hm.trans u).le⟩ _ (hz.moved k) has)

theorem minSide_nineteen : minSide 19 = 3 + 4 * √2 / 3 := goal.minSide_eq

example : Goal := goal
