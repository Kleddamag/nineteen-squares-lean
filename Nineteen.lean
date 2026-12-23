-- What is claimed, and the same claim with other definitions
import Nineteen.Statement
import Nineteen.OwnStatement
-- Geometry: when two squares are apart, when a point lies in a polygon, how to calculate with real numbers
import Nineteen.Geometry.Separation
import Nineteen.Geometry.Polygon
import Nineteen.Geometry.Ball
-- Wainwright's packing exists
import Nineteen.Wainwright.Packing
-- The box is divided into 24 cells: which groups of cells have to be excluded
import Nineteen.Cells.Shapes
import Nineteen.Cells.Cover
import Nineteen.Cells.Cells
import Nineteen.Cells.Groups
-- The checker for certificates, and the proof that it is right
import Nineteen.Checker.Check
import Nineteen.Checker.Grid
import Nineteen.Checker.Load
import Nineteen.Checker.MakeGrid
import Nineteen.Checker.Normals
import Nineteen.Checker.Lanes
import Nineteen.Checker.Step
import Nineteen.Checker.Run
import Nineteen.Checker.Sound
-- What the certificates mean for packings: cells, two cases for an angle, facts that many certificates share, and chains
import Nineteen.Certificates.CellPlaces
import Nineteen.Meaning.Bridge
import Nineteen.Meaning.Cases
import Nineteen.Meaning.Facts
-- The certificates: no two squares in one cell
import Nineteen.Certificates.Grid48
import Nineteen.Certificates.Twins
-- The shared facts, and the groups of cells that can't all be occupied
import Nineteen.Checker.LoadFacts
import Nineteen.Certificates.Facts1
import Nineteen.Certificates.Facts2
import Nineteen.Certificates.Groups1
import Nineteen.Certificates.Groups2
import Nineteen.Certificates.Groups3
import Nineteen.Certificates.Groups4
-- The hard groups, in several stages on finer angles
import Nineteen.Certificates.Stages1
import Nineteen.Certificates.Stages2
import Nineteen.Certificates.Stages3
import Nineteen.Certificates.Grids1
import Nineteen.Certificates.Grids2
import Nineteen.Certificates.Grids3
import Nineteen.Certificates.Hard1
import Nineteen.Certificates.Hard2
import Nineteen.Certificates.Hard3
import Nineteen.Certificates.Hard4
import Nineteen.Certificates.Hard5
import Nineteen.Certificates.Hard6
import Nineteen.Certificates.Hard7
import Nineteen.Certificates.Hard8
import Nineteen.Certificates.Hard9
import Nineteen.Certificates.Hard10
import Nineteen.Certificates.Hard11
import Nineteen.Certificates.Hard12
import Nineteen.Certificates.Hard13
import Nineteen.Certificates.Hard14
import Nineteen.Certificates.Hard15
import Nineteen.Certificates.Impossible
-- The last step: around Wainwright's packing there is no smaller one
import Nineteen.LastStep.Contacts
import Nineteen.LastStep.Fifteen
import Nineteen.LastStep.Table
import Nineteen.LastStep.Start
import Nineteen.LastStep.Certificate
import Nineteen.LastStep.Five
-- Everything together
import Nineteen.Main

/-! # The smallest square that holds nineteen unit squares is Wainwright's

`Goal` is stated in `Nineteen/Statement.lean`, and once more in everyday terms in `Nineteen/OwnStatement.lean`. The build stops here if it is not proved,
or if a proof needs more than the three standard axioms of Lean. -/
example : Goal := goal
/-- info: 'goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goal
example : IsLeast {s | Own.Fits 19 s} (3 + 4 * √2 / 3) := Own.goal_iff.2 goal
/-- info: 'Own.goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Own.goal_iff
