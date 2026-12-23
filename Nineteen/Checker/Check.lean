/-! Checker for statements about unit squares in given places, written for Lean's kernel (bare recursors run fastest there).

The angles from 0 to 90 degrees are cut into `K` bins. The region for the centre of a square with its angle in one bin is
`{x | ∀ l, u l · x ≤ M - n l}`, where the `u l` are `W = 4 K` directions, the ends of the bins and their quarter turns, and `M` bounds all
values. The numbers `n l` sit in one large number, a lane of `w` bits each; larger means tighter, and 0 says nothing. The point `P` has the
numbers `M - u l · P`. So one subtraction compares it with a region in all directions at once.

A step removes a triangle `A, S, B` from a region. All three corners lie in the zone that a partner square forbids, which is convex;
`A, S` lie beyond the bound in lane `m`, `S, B` beyond the one in lane `m'`. Then in the directions between `m` and `m'` the farther one of
`A` and `B` is a new bound. A single point beyond both bounds (`A = S = B`) is itself one and needs no zone. A certificate is a list of
rounds, and each of them cuts all regions of one square. It ends when a square has no place left or when all regions pass a given test. Nothing
is searched here, and nothing here is trusted: `Checker/Sound.lean` proves what an accepted certificate means. -/

/-- The side of a unit square is 500000, and half the side of the box is 1221405. So the box has the side 4.88562. -/
notation "unitSide" => 500000
notation "halfBox" => 1221405

/-- One angle grid. The ends of its `K` bins are the directions `(x j, y j) / h j` for `j ≤ K`, and `(gx a, gy a) / 10 ^ 12` is a vector in the
middle of bin `a`, not longer than 1; each table is one number with 40 bits an entry. Lengths are in units of `1 / unitSide`, measured from the
middle of the box; corners have coordinates below `2 ^ t`. `ux`, `uy` hold all directions. A bin has a half-width in each
direction, at most that of any unit square with its angle in the bin; `radii` holds them. -/
structure Grid where
  (K g t M xs ys hs gx gy ux uy : Nat)
  (radii : List Nat)

/-- live angle bins of a square, each with its bounds -/
inductive Bins | nil | cons (a N : Nat) (t : Bins)
/-- `edge`: how far it reaches at least in each lane, for all partners (`Grid.edge`) -/
structure Sq where (edge : Nat) (bins : Bins)
/-- the squares by the numbers of their places -/
abbrev St := Nat → Sq

/-- Steps for one bin; `j` is the partner. A point `(x, y)` is stored as one number, `x + 2 ^ t + (y + 2 ^ t) 2 ^ (t + 1)`.
`cap`: the triangle `A, S, B` gives new bounds for the lanes from `m` to `m + l`. `dead`: the bounds in lane `l` and in the opposite one leave
no room. -/
inductive Caps
  | keep
  | dead (l : Nat)
  | cap (j m l A S B : Nat) (t : Caps)
/-- a certificate: for each round the number of the square and the steps for its bins -/
abbrev Cert := List (Nat × List Caps)

def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d | x :: _, 0 => x | _ :: l, n + 1 => nth d l n

section
/-! `+` and the like are the functions on `Nat` that Lean's kernel calculates directly. -/
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:75 (priority := high) " ^ " => Nat.pow
local infixl:60 (priority := high) " &&& " => Nat.land
/-- `b`, then `x` -/
local notation:30 b:31 " ⇒ " x:30 => Bool.rec (motive := fun _ => Bool) false x b

namespace Grid
variable (G : Grid)
/-- lanes, and bits of a lane -/
def W : Nat := 4 * G.K
def w : Nat := G.g + 1
/-- `n` ones, a one in every `b`-th bit -/
def rep (n b : Nat) : Nat := (2 ^ (b * n) - 1) / (2 ^ b - 1)

/-! ### Sets of lanes, as numbers with the top bit of each -/
def below (n : Nat) : Nat := rep n G.w * 2 ^ G.g
def all : Nat := G.below G.W
def mark (m : Nat) : Nat := 2 ^ (G.w * m + G.g)
/-- a pattern of `K` lanes in all four quarters -/
def four (n : Nat) : Nat := rep 4 (G.w * G.K) * n
/-- the lane `l` places after `m` -/
def lane (m l : Nat) : Nat := (m + l) % G.W
/-- the lanes strictly between `m` and `lane m l` -/
def window (m l : Nat) : Nat := bif Nat.ble (m + l) G.W then G.below (m + l) - G.below (m + 1)
  else G.all - G.below (m + 1) + G.below (m + l - G.W)
/-- less than a half turn from `m` to `lane m l` -/
def turn (m l : Nat) : Bool := Nat.ble (m + 1) G.W && Nat.ble 1 l && Nat.ble (l + 1) (2 * G.K)

/-! ### Comparison in all lanes at once -/
/-- the lanes in `e` with `A ≥ B` -/
def ge (e A B : Nat) : Nat := A + G.all - B &&& e
/-- the lanes of `A - B` where `A ≥ B` and in `e`, and 0 in the others -/
def more (e A B : Nat) : Nat := (fun t => A + G.all - B &&& (t - t / 2 ^ G.g)) (G.ge e A B)
/-- the point with the numbers `P` lies beyond the bounds `N` in all directions of `e` -/
def beyond (e N P : Nat) : Bool := Nat.beq (G.ge e P N) 0
/-- the larger number in the lanes of `e`, and `N` in the others -/
def raise (e R N : Nat) : Nat := N + G.more e R N
/-- the smaller number in the lanes of `e`, and `N` in the others -/
def lower (e R N : Nat) : Nat := N - G.more e N R
/-- `2 M + 1` in all lanes: every point lies beyond -/
def top : Nat := rep G.W G.w * (2 * G.M + 1)
/-- the numbers of the point `P` -/
def row (P : Nat) : Nat := rep G.W G.w * G.M + 2 ^ G.t * (G.ux + G.uy) -
  (P % 2 ^ (G.t + 1) * G.ux + P / 2 ^ (G.t + 1) % 2 ^ (G.t + 1) * G.uy)
/-- the half-widths of bin `a` -/
def radiiOf (a : Nat) : Nat := G.four (nth 0 G.radii a)

/-! ### Squares and their partners -/
/-- in each lane the smallest "bound + half-width" of the bins: the square reaches at least this far -/
noncomputable def edge (b : Bins) : Nat := Bins.rec (motive := fun _ => Nat) G.top (fun a N _ ih => G.lower G.all (N + G.radiiOf a) ih) b
noncomputable def sq (b : Bins) : Sq := ⟨G.edge b, b⟩
/-- no square: it forbids nothing -/
def none : Sq := ⟨0, .nil⟩
/-- The square `q` forbids the point `P` to the bin `a`: in every lane `P` is nearer than the two half-widths together.
This is right because disjoint unit squares are apart, in an end direction of one of their two bins, by at least the sum of the half-widths
of the bins (`one_end`). Which end it is depends on the angles, so a point is forbidden only if it is too near in all of them.
More lanes only make the zone smaller; a smaller zone is still right, and one number `edge` is then enough for all partners. -/
def zone (q : Sq) (a P : Nat) : Bool := G.beyond G.all (q.edge + G.radiiOf a) (G.row P)
/-- a forbidden triangle, or a single point: `A, S` beyond the bound in lane `m`, `S, B` beyond the one in `m'` -/
def tri (q : Sq) (a N m m' A S B : Nat) : Bool := (Nat.beq A S && Nat.beq S B || G.zone q a A && G.zone q a S && G.zone q a B) &&
  (G.beyond (G.mark m) N (G.row A) && G.beyond (G.mark m) N (G.row S) && G.beyond (G.mark m') N (G.row S) && G.beyond (G.mark m') N (G.row B))
/-- the number in lane `l` -/
def num (N l : Nat) : Nat := N / 2 ^ (G.w * l) % 2 ^ G.w
/-- the bounds in lane `l` and in the opposite one leave no room -/
def empty (N l : Nat) : Bool := Nat.ble (l + 1) G.W && Nat.ble (2 * G.M + 1) (G.num N l + G.num N (G.lane l (2 * G.K)))

/-- one bin: `k` continues with the final bounds, `d` when the region is empty -/
noncomputable def caps (s : St) (a : Nat) (k : Nat → Bool) (d : Bool) (c : Caps) : Nat → Bool :=
  Caps.rec (motive := fun _ => Nat → Bool) k
    (fun l N => G.empty N l ⇒ d)
    (fun j m l A S B _ ih N => G.turn m l ⇒ G.tri (s j) a N m (G.lane m l) A S B ⇒
      ih (G.raise (G.window m l) (G.lower G.all (G.row B) (G.row A)) N)) c
/-- all live bins of one square: `o` are still to do, `r` are done and stay, and `k` gets these at the end -/
noncomputable def bins (s : St) (k : Bins → Bool) (cs : List Caps) : Bins → Bins → Bool :=
  List.rec (motive := fun _ => Bins → Bins → Bool) (fun o r => Bins.rec (motive := fun _ => Bool) (k r) (fun _ _ _ _ => false) o)
    (fun c _ ih o r => Bins.rec (motive := fun _ => Bool) false
      (fun a N o' _ => G.caps s a (fun N' => ih o' (.cons a N' r)) (ih o' r) c N) o) cs
def isNil (b : Bins) : Bool := Bins.casesOn b true fun _ _ _ => false

def set (s : St) (i : Nat) (q : Sq) : St := fun j => bif Nat.beq j i then q else s j

/-- `true` only if some square has no place left, or `e` accepts all regions that remain. The treated square must have live bins,
and it is not its own partner. -/
noncomputable def run (e : St → Bool) (c : Cert) : St → Bool := List.rec (motive := fun _ => St → Bool) e
  (fun r _ ih s => Bool.not (isNil (s r.1).bins) ⇒ G.bins (set s r.1 none) (fun b => bif isNil b then true else ih (set s r.1 (G.sq b))) r.2 (s r.1).bins .nil) c
end Grid
end

/-- A statement speaks of the squares in some of these places. There is a limit only to make the tests of all places finite. -/
abbrev maxPlaces : Nat := 24
/-- the squares in the places of `mask`, with these regions -/
noncomputable def Grid.start (G : Grid) (cells : List Bins) (mask : Nat) : St := fun j => bif Nat.blt j maxPlaces && Nat.testBit mask j then G.sq (nth .nil cells j) else none

deriving instance DecidableEq for Bins
/-- the end test of a piece of a long certificate: the regions are those in the list `t` -/
def reaches (mask : Nat) (t : List Bins) (s : St) : Bool := (List.range maxPlaces).all fun j => !Nat.testBit mask j || decide ((s j).bins = nth .nil t j)
/-- Certificates lead from the squares in the places of `mask`, with the regions `cells`, to regions that `e` accepts, in one piece or, to save
memory, in several. -/
inductive Leads (G : Grid) (mask : Nat) (e : St → Bool) : List Bins → Prop
  | last {cells : List Bins} (c : Cert) (h : G.run e c (G.start cells mask) = true) : Leads G mask e cells
  | next {cells : List Bins} (t : List Bins) (c : Cert) (h : G.run (reaches mask t) c (G.start cells mask) = true) (h' : Leads G mask e t) : Leads G mask e cells
