import Nineteen.Checker.Grid
import Nineteen.Cells.Shapes
/-- The 24 cells as places for the checker, with any angle. -/
def places (c : Nat) : Place := [⟨Places.corners c, (1, 0), (0, 1)⟩]
