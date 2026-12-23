import Lean
import Nineteen.Checker.Grid
/-! `certified name Grid Start "file"` reads a certificate from a file and proves `name : Leads Grid.grid mask test Start.cells`: it leads from the regions
`Start.cells` to regions that pass the test. If the file ends with places, the test says that what is left lies in these, and they are called
`name.places`; otherwise it is `never`, so no regions are left.

Nothing here is trusted: Lean checks the finished term, and mask and test are part of the statement. A long certificate is cut into pieces with a
theorem each.

A file has one line for each step. It names bounds, and the corners of the triangles are calculated from them.
* `M mask`: the occupied places. `R i`: a round for the square `i`. For each of its bins there follow `C` and `I` lines and then `K` or `D`.
* `C j m l a b`: a triangle in the zone that the square `j` forbids gives new bounds for the lanes between `m` and `m + l`. One corner is where
  these two bounds meet; the others are where they meet the sides `m + a` and `m + l - b` of the zone. `I m l`: only the first corner.
* `K`: the bin stays. `D l`: the bounds in lane `l` and in the opposite one leave no room, so the bin is dead.
* `P c j k x y x y ..` at the end: a piece of the place `c`, from the beginning of bin `j` to that of bin `k`, with these corners. -/
open Lean Elab Command
deriving instance Inhabited for Bins
deriving instance Inhabited for Caps
deriving instance Inhabited for Sq

/-! ### Reading -/
/-- the integer point just beyond the bounds of `N` in lane `l` and of `N'` in lane `l'`, less than a half turn further; both first move out so
far that rounding does not cross them -/
def Grid.meet (G : Grid) (N l N' l' : Nat) : Nat :=
  let side (N l : Nat) : Int × Int × Int := let (a, b) := G.vec l; (a, b, 2 * (G.M - G.num N l : Int) + a.natAbs + b.natAbs + 1)
  let (a, b, c) := side N l; let (a', b', c') := side N' l'; let d := a * b' - b * a'
  let near (x : Int) := (x + d) / (2 * d)
  G.code (near (c * b' - c' * b), near (a * c' - a' * c))
/-- the square with these bins -/
def Bins.sq (G : Grid) (b : Bins) : Sq :=
  let rec edge : Bins → Nat | .nil => G.top | .cons a N t => G.lower G.all (N + G.radiiOf a) (edge t)
  ⟨edge b, b⟩

section
variable (G : Grid) (ls : Array (Char × Array Nat)) (s : Array Sq)
/-- the steps from line `i` on for the bin `a` with the bounds `N`, its bounds after them if it stays, and the next line -/
partial def readCaps (a N i : Nat) : Caps × Option Nat × Nat :=
  let (k, f) := ls.getD i ('D', #[0]); if k == 'K' then (.keep, some N, i + 1) else if k == 'D' then (.dead f[0]!, none, i + 1) else
    let (j, m, l) := if k == 'I' then (maxPlaces, f[0]!, f[1]!) else (f[0]!, f[1]!, f[2]!)
    let m' := G.lane m l; let S := G.meet N m N m'
    let (A, B) := if k == 'I' then (S, S) else let Z := s[j]!.edge + G.radiiOf a; (G.meet N m Z (G.lane m f[3]!), G.meet Z (G.lane m' (G.W - f[4]!)) N m')
    let (c, N, i) := readCaps a (G.raise (G.window m l) (G.lower G.all (G.row B) (G.row A)) N) (i + 1)
    (.cap j m l A S B c, N, i)
/-- the same for all bins of a square; `r` are the bins that stayed so far -/
def readRound : Bins → Bins → Nat → List Caps × Bins × Nat
  | .nil, r, i => ([], r, i)
  | .cons a N t, r, i =>
    let (c, N, i) := readCaps G ls s a N i; (readRound t ((N.map (.cons a · r)).getD r) i).map (c :: ·) id
/-- the certificate from line `i` to about line `n`, and the regions and the line where it goes on -/
partial def readCert (n i : Nat) (s : Array Sq) : Cert × Option (Array Sq × Nat) :=
  if ls.size == i || (ls.getD i ('R', #[])).1 == 'P' then ([], none) else if min n ls.size ≤ i then ([], some (s, i)) else
    let j := ls[i]!.2[0]!; let (b, r, i) := readRound G ls s s[j]!.bins .nil (i + 1)
    (readCert n i (s.set! j (r.sq G))).map ((j, b) :: ·) id
end

/-! ### Proving -/
section
local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
local instance (priority := high) : ToExpr Int := ⟨fun | .ofNat n => .app (mkConst ``Int.ofNat) (mkRawNatLit n) | .negSucc n => .app (mkConst ``Int.negSucc) (mkRawNatLit n), mkConst ``Int⟩
deriving instance ToExpr for Bins
deriving instance ToExpr for Caps
deriving instance ToExpr for Piece
/-- The theorem `n`: the certificate from line `i` on leads from the regions `s`, which are the constant `S`. One piece has so many steps that
Lean needs about 1 GB. -/
partial def prove (G : Grid) (ls : Array (Char × Array Nat)) (args : Array Expr) (n S : Name) (s : Array Sq) (i : Nat) : CoreM Unit := do
  if ls.size < i then throwError "the file ends in the middle of a round"
  let (c, rest) := readCert G ls (i + 150000000 / (G.W * G.w)) i s
  let holds := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let value ← match rest with
    | none => pure (mkAppN (mkConst ``Leads.last) (args ++ #[mkConst S, toExpr c, holds]))
    | some (s, i) =>
      let m := n.str "next"; let S' := m.str "regions"
      addDecl <| .defnDecl { name := S', levelParams := [], type := toTypeExpr (List Bins), value := toExpr (s.toList.map (·.bins)), hints := .abbrev, safety := .safe }
      prove G ls args m S' s i
      pure (mkAppN (mkConst ``Leads.next) (args ++ #[mkConst S, mkConst S', toExpr c, holds, mkConst m]))
  addDecl <| .thmDecl { name := n, levelParams := [], type := mkAppN (mkConst ``Leads) (args.push (mkConst S)), value }
end
/-! Grids and regions are declared, but not compiled: that would take longer than the proof. So the commands read them from the terms of their constants. -/
def number (e : Expr) : Nat := e.rawNatLit?.getD 0
partial def elements {α : Type} (f : Expr → α) : Expr → List α | .app (.app _ a) t => f a :: elements f t | _ => []
partial def readBins : Expr → Bins | .app (.app (.app _ a) N) t => .cons (number a) (number N) (readBins t) | _ => .nil
def readCells (n : Name) : CoreM (List Bins) := return elements readBins (← getConstInfo (n ++ `cells)).value!
def readGrid (n : Name) : CoreM Grid := do
  let e := (← getConstInfo (n ++ `grid)).value!.getAppArgs; let x (i : Nat) := number e[i]!
  return ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, elements number e[11]!⟩
def pairs : List Int → List (Int × Int) | x :: y :: l => (x, y) :: pairs l | _ => []
/-- the lines of a certificate; numbers may be negative -/
def readLines (path : System.FilePath) : IO (Array (Char × Array Int)) := return (← IO.FS.lines path).map fun l =>
  (l.front, (((l.splitOn " ").drop 1).filterMap String.toInt?).toArray)
/-- no regions pass -/
def never : St → Bool := fun _ => false
/-- for each side of a polygon the last lane before its outer normal -/
def Grid.sides (G : Grid) (V : List (Int × Int)) : List Nat :=
  let U := (Array.range (G.W + 1)).map G.vec
  (V.zip (V.tail ++ V.take 1)).map fun (v, w) => let n := (w.2 - v.2, v.1 - w.1)
    ((List.range G.W).find? fun l => 0 ≤ U[l]!.1 * n.2 - U[l]!.2 * n.1 && 0 < n.1 * U[l + 1]!.2 - n.2 * U[l + 1]!.1).getD 0
/-- the end test for the lines of a certificate. If they end with places, these are defined as `n.places`. -/
def ending (n g : Name) (G : Grid) (ls : Array (Char × Array Int)) : CoreM Expr := do
  if ls.back!.1 != 'P' then return mkConst ``never
  let P : List Place := (List.range maxPlaces).map fun c => (ls.filter fun (k, l) => k == 'P' && l[0]! == c).toList.map fun (_, l) =>
    ⟨pairs (l.toList.drop 3), G.ray l[1]!.toNat, G.ray l[2]!.toNat⟩
  let list {α : Type} [ToExpr α] (s : Name) (l : List (List α)) : CoreM Expr := do
    let T := toTypeExpr (List α)
    let decl := .defnDecl
      { name := n ++ s, levelParams := [], type := .forallE `c (mkConst ``Nat) T .default, hints := .abbrev, safety := .safe
        value := mkApp3 (mkConst ``nth) T (toExpr ([] : List α)) (toExpr l) }
    addDecl decl; if s == `places then compileDecl decl
    return mkConst (n ++ s)
  return mkApp3 (mkConst ``Grid.inside) (mkConst (g ++ `grid)) (← list `sides (P.map (·.map (G.sides ·.corners)))) (← list `places P)
def certify (n g c : Name) (ls : Array (Char × Array Int)) : CoreM Unit := do
  let mask := ls[0]!.2[0]!.toNat; let G ← readGrid g
  let args := #[mkConst (g ++ `grid), mkRawNatLit mask, ← ending n g G ls]
  withOptions (Elab.async.set · false) <| prove G (ls.map fun (c, l) => (c, l.map Int.toNat)) args n (c ++ `cells)
    ((← readCells c).toArray.mapIdx fun j b => (if mask.testBit j then b else .nil).sq G) 1
macro "certified " n:ident g:ident c:ident f:str : command =>
  `(run_cmd liftCoreM do certify $(quote n.getId) $(quote g.getId) $(quote c.getId) (← readLines $f))
