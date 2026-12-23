import Nineteen.Checker.Check
/-! What is tested for a grid, for the first regions and for the last ones, by plain evaluation. Nothing here is trusted:
`Checker/Sound.lean` proves what the tests mean. -/

/-- The centre lies in the convex hull of `corners`, measured from the middle of the box in units of `1 / unitSide`, and the angle on the arc
from the direction `lo` to the direction `hi`, both between 0 and 90 degrees. -/
structure Piece where (corners : List (Int × Int)) (lo hi : Nat × Nat)
/-- What is known of a unit square: it is in one of these pieces. So the region for the centre may depend on the angle. -/
abbrev Place := List Piece
/-- the corners of the box with the lower left corner `u` and the upper right corner `v` -/
def rect (u v : Int × Int) : List (Int × Int) := [v, (u.1, v.2), u, (v.1, u.2)]

/-- the entries of the tables -/
def entry (n i : Nat) : Nat := Nat.mod (Nat.shiftRight n (Nat.mul 40 i)) 1099511627776
/-- `k` quarter turns -/
def quart : Nat → Int × Int → Int × Int | 0, v => v | k + 1, v => (-(quart k v).2, (quart k v).1)
/-- the sum of the numbers `n i * 2 ^ (w * i)` -/
def packed (w : Nat) (n : Nat → Int) : Nat → Int | 0 => 0 | i + 1 => packed w n i + n i * 2 ^ (w * i)
/-- `f a` for all `a < n` -/
noncomputable def every (f : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun a ih => f a && ih) n
/-- `v` is the same direction as `u` or comes after it, counterclockwise -/
def before (u v : Nat × Nat) : Bool :=
  Nat.ble 1 (Nat.add u.1 u.2) && Nat.ble 1 (Nat.add v.1 v.2) && Nat.ble (Nat.mul u.2 v.1) (Nat.mul u.1 v.2)

namespace Grid
variable (G : Grid)
/-! ### The grid -/
/-- where bin `j` begins -/
def ray (j : Nat) : Nat × Nat := (entry G.xs j, entry G.ys j)
/-- the direction of lane `l`; lane 0 points up -/
def vec (l : Nat) : Int × Int := let (x, y) := G.ray (l % G.K); quart (l / G.K + 1) (x, y)
/-- the half-width of bin `a` in direction `l` -/
def radius (a l : Nat) : Nat := Nat.mod (Nat.div (nth 0 G.radii a) (Nat.pow 2 (Nat.mul G.w (Nat.mod l G.K)))) (Nat.pow 2 G.w)

section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:70 (priority := high) " * " => Nat.mul
/-- twice the half-width of bin `b` in direction `l` is at most `|u · v| + |u × v|` for both ends `v` of the bin -/
def radiusOk (b l : Nat) : Bool :=
  let x := entry G.xs; let y := entry G.ys; let r := G.radius b l
  Nat.ble r G.M && [0, 1].all fun f =>
    let p := x l * y (b + f); let n := y l * x (b + f)
    Nat.ble (2 * r * entry G.hs (b + f) + unitSide * (bif Nat.ble l b then n else p))
      (unitSide * (x l * x (b + f) + y l * y (b + f) + (bif Nat.ble l b then p else n)))
end

/-- a point as one number, as in the certificates -/
def code (v : Int × Int) : Nat := (v.1 + 2 ^ G.t).toNat + (v.2 + 2 ^ G.t).toNat * 2 ^ (G.t + 1)
/-- the corners are in range: they can be read back from their numbers -/
def fine (V : List (Int × Int)) : Bool := V.all fun v =>
  decide ((G.code v % 2 ^ (G.t + 1) : Nat) = v.1 + 2 ^ G.t ∧ (G.code v / 2 ^ (G.t + 1) % 2 ^ (G.t + 1) : Nat) = v.2 + 2 ^ G.t)
/-- the bounds of the region with these corners -/
def hull (V : List (Int × Int)) : Nat :=
  V.foldr (fun v => G.lower G.all (G.row (G.code v))) G.top
/-- how far from the middle the walls let a square with its angle in bin `a` go -/
def reach (a : Nat) : Nat :=
  let r (j : Nat) := unitSide * (entry G.xs j + entry G.ys j) / (2 * entry G.hs j)
  halfBox - min (r a) (r (a + 1))
/-- the walls for bin `a` -/
def walls (a : Nat) : List (Int × Int) := rect (-G.reach a, -G.reach a) (G.reach a, G.reach a)

/-- the finite test of a grid; `radii` comes in five parts to save memory, see `one_by_one` -/
structure Ok : Prop where
  K : 1 < G.K
  room : 3 * G.M + 1 < 2 ^ G.g
  size : ∀ l < G.W, 2 ^ G.t * ((G.vec l).1.natAbs + (G.vec l).2.natAbs) ≤ G.M
  ux : (G.ux : Int) = packed G.w (fun l => (G.vec l).1) G.W
  uy : (G.uy : Int) = packed G.w (fun l => (G.vec l).2) G.W
  first : G.ray 0 = (1, 0)
  last : G.ray G.K = (0, 1)
  unit : ∀ j < G.K + 1, entry G.xs j ^ 2 + entry G.ys j ^ 2 ≤ entry G.hs j ^ 2 ∧ 0 < entry G.hs j
  next : ∀ a < G.K, entry G.ys a * entry G.xs (a + 1) < entry G.xs a * entry G.ys (a + 1)
  fine : ∀ a < G.K, G.fine (G.walls a) = true
  mean : ∀ a < G.K, entry G.gx a ^ 2 + entry G.gy a ^ 2 ≤ (10 ^ 12) ^ 2
  rows : ∀ a < G.K, nth 0 G.radii a < 2 ^ (G.w * G.K)
  own : ∀ a < G.K, ∀ e < 2, 2 * G.radius a (a + e) * 10 ^ 12 ≤ unitSide * (entry G.xs (a + e) * entry G.gx a + entry G.ys (a + e) * entry G.gy a)
  radii : ∀ r < 5, every (fun i => Nat.ble G.K (5 * i + r) || every (G.radiusOk (5 * i + r)) (G.K + 1)) G.K = true

/-! ### The first regions -/
/-- bin `a` has more in common with the arc of `p` than an end -/
def meets (a : Nat) (p : Piece) : Bool := !before p.hi (G.ray a) && !before (G.ray (a + 1)) p.lo
/-- the bins below `n` that meet a piece of `P`, with the bounds from the walls and from the hull of all pieces that they meet -/
def live (P : Place) : Nat → Bins
  | 0 => .nil
  | a + 1 => match P.filter (G.meets a) with
    | [] => live P a
    | Q => .cons a (G.raise G.all (G.hull (G.walls a)) (G.hull (Q.flatMap (·.corners)))) (live P a)
/-- the regions `b` are right for all squares of `P`: the steps `cs`, without partners, cut them out of the first ones -/
noncomputable def starts (P : Place) (b : Bins) (cs : List Caps) : Bool :=
  P.all (fun p => before p.lo p.hi && !before p.hi p.lo && G.fine p.corners) && G.bins (fun _ => none) (fun r => decide (r = b)) cs (G.live P G.K) .nil
/-- the finite test of the first regions -/
def Start (cells : List Bins) (P : Nat → Place) (cuts : Nat → List Caps) : Prop := ∀ j < maxPlaces, G.starts (P j) (nth .nil cells j) (cuts j) = true

/-! ### The last regions -/
/-- The bounds `N` keep a region on the left of the way from `v` to `w`: the outer normal of this way lies between the directions of the lanes
`l` and `l + 1`, so a bound for it follows from the bounds in these two. -/
def along (N : Nat) (v w : Int × Int) (l : Nat) : Bool :=
  let n := (w.2 - v.2, v.1 - w.1); let u := G.vec l; let u' := G.vec (l + 1)
  let s := n.1 * u'.2 - n.2 * u'.1; let t := u.1 * n.2 - u.2 * n.1
  decide (l < G.W ∧ 0 ≤ s ∧ 0 ≤ t ∧ s * (G.M - G.num N l) + t * (G.M - G.num N (G.lane l 1)) ≤ (u.1 * u'.2 - u.2 * u'.1) * (n.1 * v.1 + n.2 * v.2))
/-- the same for all sides but the first of a polygon that starts at `u`; it runs counterclockwise, seen from `u` -/
def within (N : Nat) (u : Int × Int) : List (Int × Int) → List Nat → Bool
  | v :: w :: V, l :: L => decide (0 < (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)) && G.along N v w l && within N u (w :: V) L
  | [v], [l] => G.along N v u l
  | _, _ => false
/-- a square in bin `a` with the bounds `N` is in the piece `p`; `L` names a lane for each side of its polygon -/
def keeps (a N : Nat) (p : Piece) (L : List Nat) : Bool := before p.lo (G.ray a) && before (G.ray (a + 1)) p.hi && match p.corners, L with
  | u :: v :: w :: V, l :: L => G.along N u v l && G.within N u (v :: w :: V) L
  | _, _ => false
/-- `f` holds for every bin -/
def _root_.Bins.all (f : Nat → Nat → Bool) : Bins → Bool | .nil => true | .cons a N t => f a N && t.all f
/-- the end test: what is left lies in the places `P`; `L` are the lanes for the sides of all pieces -/
def inside (L : Nat → List (List Nat)) (P : Nat → Place) (s : St) : Bool :=
  (List.range maxPlaces).all fun j => (s j).bins.all fun a N => ((P j).zip (L j)).any fun (p, l) => G.keeps a N p l
end Grid

/-- One theorem for each `j`, because Lean's kernel remembers all it computes for one theorem. -/
macro "one_by_one" : tactic => `(tactic| (intro j hj; repeat first | omega | (rcases j with _ | j; focus decide +kernel)))
macro "test_grid" : tactic => `(tactic| (constructor; (case radii => one_by_one); all_goals decide +kernel))
macro "test_start" : tactic => `(tactic| (unfold Grid.Start maxPlaces; one_by_one))
