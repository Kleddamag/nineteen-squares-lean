/-! The 24 cells for the centres of the squares: convex polygons, given by their corners counterclockwise, measured from the
middle of the box in units of 1/500000. The eight symmetries permute them. They lie like this, 0 to 3 around the middle:

    13  18   9  17  12
    23   5   1   4  16
    10   2   +   0   8
    20   6   3   7  19
    14  21  11  22  15
-/
namespace Places
/-- `A` is a corner of the cells 0, 4, 8, and `B` of 4, 8, 16, `C` of 0, 1, 4, `D` of 4, 12, 16; `E` and `W` are the ends of 16 at the wall. -/
def A : Int × Int := (480000, 131250)  def B : Int × Int := (547500, 212500)
def C : Int × Int := (217500, 217500)  def D : Int × Int := (620000, 500000)
def E : Int × Int := (971425, 100000)  def W : Int × Int := (971425, 595000)
/-- the mirror images `(y, x)` and `(x, -y)` -/
def s (p : Int × Int) : Int × Int := (p.2, p.1)  def m (p : Int × Int) : Int × Int := (p.1, -p.2)

/-- the cells 0, 4, 8, 12, 16 and 17 -/
def first : Nat → List (Int × Int)
  | 0 => [(0, 0), m C, m A, A, C]
  | 1 => [C, A, B, D, s D, s B, s A]
  | 2 => [m E, E, B, A, m A, m B]
  | 3 => [W, (971425, 971425), s W, s D, D]
  | 4 => [E, W, D, B]
  | _ => [s B, s D, s W, s E]
/-- The corners of the cell `c`: one of these six after some quarter turns. -/
def corners (c : Nat) : List (Int × Int) :=
  let (i, k) := if c < 16 then (c / 4, c % 4) else if c % 2 = 0 then (4, (c - 16) / 2) else (5, (25 - c) / 2)
  k.repeat (·.map fun p => (-p.2, p.1)) (first i)
end Places
