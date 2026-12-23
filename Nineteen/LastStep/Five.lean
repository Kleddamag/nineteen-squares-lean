import Nineteen.Meaning.Bridge
import Nineteen.LastStep.Certificate
import Nineteen.LastStep.Fifteen
import Nineteen.LastStep.Table
/-! All five classes around the best packing: one certificate with one stage, and `Fifteen.last`. -/
open Real Set
namespace Five
def classes : List ℕ := [14614489, 14613469, 14612959, 16708573, 16708063]
/-- the places with a square -/
def mask : ℕ := 14612959
/-- in which cell of the class `g` the square of the place `c` is -/
def home (g c : ℕ) : ℕ := if g.testBit c then c else if c = 1 then 9 else if c = 2 then 10 else 21
/-- the places of the fifteen squares of `Fifteen.last`, in its order -/
def cell : Fin 15 → ℕ := ![13, 18, 1, 0, 4, 12, 15, 22, 19, 7, 23, 2, 3, 6, 14]
deriving instance DecidableEq for Piece
theorem homes : ∀ g ∈ classes, ∀ c < 24, mask.testBit c → (home g c < 24 ∧ g.testBit (home g c)) ∧ ∀ p ∈ places (home g c), p ∈ FiveStart c := by decide +kernel
theorem apart : ∀ g ∈ classes, ∀ c < 24, mask.testBit c → ∀ c' < 24, mask.testBit c' → home g c = home g c' → c = c' := by decide +kernel

/-- **Around the best packing.** -/
theorem captured : ∀ g ∈ classes, ∀ S ∈ Icc (4.8856 : ℝ) 4.88562, ∀ z : Fin 19 → ℝ × ℝ, Centres S z → cells.Has g z → 3 + 4 * √2 / 3 ≤ S := by
  intro g hg S hS z ⟨θ, hz⟩ ⟨f, hf⟩
  have ne : ∀ c < 24, mask.testBit c → ∀ c' < 24, mask.testBit c' → f (home g c) = f (home g c') → c = c' := fun c hc b c' hc' b' e =>
    have h := (homes g hg c hc b).1; have h' := (homes g hg c' hc' b').1; apart g hg c hc b c' hc' b' (hf.2 _ h.1 h.2 _ h'.1 h'.2 e)
  have first : Placed FiveStart mask (fun c => f (home g c)) z θ := fun c hc b =>
    have ⟨h, k⟩ := homes g hg c hc b; have ⟨p, hp, hx⟩ := Homes.placed hf θ _ h.1 h.2; ⟨p, k p hp, hx⟩
  have last := FiveCert.placed FiveGrid.ok FiveStart.start (hz.widen hS.2) ne first
  have hS : S ∈ Icc ((4.8856 : ℚ) : ℝ) (4.88562 : ℚ) := by push_cast; exact hS
  obtain ⟨φ, hp, hT⟩ := last.table hz ne (cell := cell) (by decide) (by decide) (by decide +kernel) hS
  exact Fifteen.last (by decide +kernel) (Ball.mem_ends hS) hp hT
end Five
