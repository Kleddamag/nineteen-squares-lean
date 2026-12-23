import Nineteen.Cells.Cells
import Nineteen.Certificates.CellPlaces
import Nineteen.Checker.Sound
/-! From squares in the 24 cells to squares in places. Centres are measured from the middle of the box. -/
/-- The square `f c` is in the cell `c`, for each cell of `g`, always a different one. So `cells.Has g z` is `∃ f, Homes g z f`. -/
def Homes (g : ℕ) {n : ℕ} (z : Fin n → ℝ × ℝ) (f : ℕ → Fin n) : Prop := (∀ c < maxPlaces, g.testBit c → cells.At c (z (f c))) ∧
  ∀ c < maxPlaces, g.testBit c → ∀ c' < maxPlaces, g.testBit c' → f c = f c' → c = c'
theorem Homes.placed {g n : ℕ} {z : Fin n → ℝ × ℝ} {f : ℕ → Fin n} (h : Homes g z f) (θ : Fin n → ℝ) : Placed places g f z θ :=
  fun c hc b => ⟨_, List.mem_singleton_self _, h.1 c hc b, OnArc.all _⟩
