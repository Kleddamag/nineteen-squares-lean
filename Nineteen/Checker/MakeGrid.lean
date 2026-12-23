import Nineteen.Checker.Load
/-! `angle_grid Name "p/q ..."` calculates an angle grid from the ends of its bins, the angles `θ` with `tan (θ / 2) = p / q`: `Name.grid`, and the test of
its numbers `Name.ok`. `regions Name Grid P "file"` reads the first regions `Name.cells` of squares in the places `P` and the steps that lead to them,
`Name.cuts`, and tests them: `Name.start`. Nothing here is trusted. -/
open Lean

/-- the integer part of the square root -/
partial def root (n : Nat) (x : Nat := n + 1) : Nat := let y := (x + n / x) / 2; if y < x then root n y else x

namespace Grid
/-- the half-width of bin `b` in direction `l`: from both ends of the bin, and in its own directions also from the middle -/
def halfWidth (G : Grid) (b l : Nat) : Nat :=
  let u := G.ray l
  let far := [b, b + 1].map fun j => let v := G.ray j; (u.1 * v.1 + u.2 * v.2 + ((u.1 * v.2 : Int) - u.2 * v.1).natAbs : Nat) / (entry G.hs j : Rat)
  let own := ([b, b + 1].filter (· % G.K == l)).map fun j => (entry G.xs j * entry G.gx b + entry G.ys j * entry G.gy b : Nat) / (10 ^ 12 : Rat)
  (unitSide / 2 * ((far ++ own).min?.getD 0)).floor.toNat

/-- the grid with these bins -/
def make (ends : List (Nat × Nat)) : Grid :=
  let v := ends.map fun (p, q) =>
    let (x, y, h) := (q * q - p * p, 2 * p * q, q * q + p * p); let g := (x.gcd y).gcd h; (x / g, y / g, h / g)
  let gs := (v.zip v.tail).map fun ((x, y, h), x', y', h') =>
    let (x, y) := (x * h' + x' * h, y * h' + y' * h); let r := root ((x * x + y * y) * 10 ^ 24); (x * 10 ^ 24 / (r + 1), y * 10 ^ 24 / (r + 1))
  let pack (w : Nat) (l : List Nat) := l.foldr (fun x n => n <<< w + x) 0
  let K := ends.length - 1; let t := Nat.log2 halfBox + 1; let M := 2 ^ t * v.foldl (fun m (x, y, _) => max m (x + y)) 0
  let G : Grid := ⟨K, 0, t, M, pack 40 (v.map (·.1)), pack 40 (v.map (·.2.1)), pack 40 (v.map (·.2.2)), pack 40 (gs.map (·.1)), pack 40 (gs.map (·.2)), 0, 0, []⟩
  let G := { G with g := (3 * M + 1).log2 + 1 }
  { G with ux := (packed G.w (fun l => (G.vec l).1) G.W).toNat, uy := (packed G.w (fun l => (G.vec l).2) G.W).toNat
           radii := (List.range K).map fun b => pack G.w ((List.range K).map (G.halfWidth b)) }

local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
deriving instance ToExpr for Grid
def add (n : Name) {α : Type} [ToExpr α] (x : α) : CoreM Unit := withTheReader Core.Context ({ · with maxRecDepth := 100000 }) <|
  addDecl <| .defnDecl { name := n, levelParams := [], type := toTypeExpr α, value := toExpr x, hints := .abbrev, safety := .safe }
def define (n : Name) (ends : String) : CoreM Unit := add (n ++ `grid) <| make <| (ends.split Char.isWhitespace).toList.filterMap fun s =>
  match s.toString.splitOn "/" with | [p, q] => some (p.toNat!, q.toNat!) | _ => .none

/-- In a file of first regions each bin has the number of its steps, `m l x y` for each step, and the lane where nothing is left or -1. This reads the steps
of a bin, its bounds after them, and the next number. -/
def readTips (G : Grid) (w : Array Int) : Nat → Nat → Nat → Caps × Option Nat × Nat
  | 0, i, N => if w[i]! < 0 then (.keep, some N, i + 1) else (.dead w[i]!.toNat, .none, i + 1)
  | k + 1, i, N =>
    let m := w[i]!.toNat; let l := w[i + 1]!.toNat; let P := G.code (w[i + 2]!, w[i + 3]!)
    let (t, r) := G.readTips w k (i + 4) (G.raise (G.window m l) (G.row P) N); (.cap 0 m l P P P t, r)
def readTrim (G : Grid) (w : Array Int) : Bins → Nat → Bins → List Caps × Bins × Nat
  | .nil, i, r => ([], r, i)
  | .cons a N t, i, r => let (s, N', i) := G.readTips w w[i]!.toNat (i + 1) N; (G.readTrim w t i ((N'.map (.cons a · r)).getD r)).map (s :: ·) id
/-- defines `n.cells` and `n.cuts` for squares in the places `P` -/
def startFile (n g : Name) (P : Nat → Place) (path : String) : CoreM Unit := do
  let w := (((← IO.FS.readFile path).splitOn " ").filterMap String.toInt?).toArray; let G ← readGrid g
  let (cuts, cells, _) := (List.range maxPlaces).foldl (init := (#[], #[], 0)) fun (cuts, cells, i) j =>
    let (c, b, i) := G.readTrim w (G.live (P j) G.K) i .nil; (cuts.push c, cells.push b, i)
  add (n ++ `cells) cells.toList; add (n ++ `cuts) cuts.toList
end Grid

macro "angle_grid " n:ident ends:str : command => let id s := mkIdent (n.getId ++ s)
  `(run_cmd Elab.Command.liftCoreM <| Grid.define $(quote n.getId) $ends
    set_option maxRecDepth 100000 in theorem $(id `ok) : $(id `grid).Ok := by test_grid)
macro "regions " n:ident g:ident P:term:max f:str : command => let G := mkIdent (g.getId ++ `grid); let id s := mkIdent (n.getId ++ s)
  `(run_cmd Elab.Command.liftCoreM <| Grid.startFile $(quote n.getId) $(quote g.getId) $P $f
    set_option maxRecDepth 100000 in theorem $(id `start) : Grid.Start $G $(id `cells) $P (nth [] $(id `cuts)) := by test_start)
