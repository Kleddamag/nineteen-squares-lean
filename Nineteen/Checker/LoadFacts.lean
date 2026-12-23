import Nineteen.Meaning.Facts
import Nineteen.Certificates.Grid48
/-! Commands that read certificates from files. In a file a certificate has one of these headings:
* `F n mask`: the fact `Known.f{n}` about the cells of `mask`; the certificate leaves the regions of its tables;
* `G mask`: a group, `g{mask} : Out mask places`;
* `Q mask`: the first stage of a chain, `h{mask}_1 : Out mask h{mask}_1.places → Out mask places`, with the places from the lines `P` at the end.
Then `S c n n ..`: the square of the cell `c` begins with what these facts have in common, others with their cells; then the lines of a certificate as in `Checker/Load.lean`.
A certificate that leaves no regions may have cases: `X c lo hi` begins the one for the angles of the square in the cell `c` from bin `lo` to before `hi`. Without cases it is
one such line for all bins.

`shared Name "file"` proves all blocks of a file, and `Name` is the list of its groups. `stage h{x} Grid from P` is a later stage of a chain, on another angle grid: it reads
`data/hard/x.txt` and, for the first regions, `data/hard/x.start`. It proves `h{x} : Out mask h{x}.places → Out mask P`, or only `Out mask P` if no regions are left.
`angle_grids "file"` is `angle_grid` for each line. Nothing here is trusted: Lean checks the finished terms. -/
open Lean Elab Command
abbrev Lines := Array (Char × Array Int)

/-! ### Proving -/
section
local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
/-- the bins as a table -/
def Bins.table : Bins → Array Nat → Array Nat | .nil, r => r | .cons a N t, r => t.table (r.set! a (N + 1))
/-- the theorem `n.leads`: the certificate `ls` leads from the regions `s`, which are `n.begin`, to what the heading of the block says -/
def certificate (n g : Name) (G : Grid) (s : Array Sq) (ls : Lines) : CoreM Unit := do
  let mask := ls[0]!.2.back!.toNat; let cert := ls.map fun (c, l) => (c, l.map Int.toNat)
  let test ← if ls[0]!.1 == 'F' then
      let (_, some (s, _)) := readCert G (cert.push ('R', #[])) cert.size 1 s | throwError "{n}: the certificate ends too early"
      let t := (List.range maxPlaces).map fun j => if mask.testBit j then (s[j]!.bins.table (.replicate G.K 0)).toList else []
      addDecl <| .defnDecl { name := n ++ `t, levelParams := [], type := toTypeExpr (List (List Nat)), value := toExpr t, hints := .abbrev, safety := .safe }
      pure (mkApp2 (mkConst ``arrives) (mkRawNatLit mask) (mkConst (n ++ `t)))
    else ending n g G ls
  withOptions (Elab.async.set · false) <| prove G cert #[mkConst (g ++ `grid), mkRawNatLit mask, test] (n ++ `leads) (n ++ `begin) s 1
end
/-- the theorem `n` from the block `ls`, on the grid `g`; its first regions `cs.cells` are for the places `P` -/
def block (n g cs : Name) (P : Term) (ls : Lines) : CommandElabM Unit := do
  let G ← liftCoreM <| readGrid g; let cells ← liftCoreM <| readCells cs
  let m := ls[0]!.2.back!.toNat; let S := quote m; let id n s := mkIdent (n ++ s); let grid := id g `grid; let ok := id g `ok; let cs' := id cs `cells; let D := id n `facts
  let F := (Array.range maxPlaces).map fun c => (ls.filter fun (k, l) => k == 'S' && l[0]! == c).flatMap fun (_, l) => (l.extract 1 l.size).map fun f => `Known ++ .mkSimple s!"f{f}"
  elabCommand (← `(noncomputable def $D : List (List (Known $grid $cs')) := [$(← F.mapM fun l => `([$(l.map mkIdent),*])),*]))
  let start ← (Array.range maxPlaces).mapM fun c => do
    let L ← F[c]!.toList.mapM fun f => return nth [] (elements (elements number) (← getConstInfo (f ++ `t)).value!) c; return if m.testBit c then begin G cells c L else .nil
  let part (n : Name) (k lo hi : Nat) (ls : Lines) := do
    elabCommand (← `(noncomputable def $(id n `begin) : List Bins := begins $S $D $(quote k) $(quote lo) $(quote hi)))
    liftCoreM <| certificate n g G (start.mapIdx fun c b => (if c == k then b.only lo hi else b).sq G) ls
  let all := ls.filter (·.1 != 'S')
  if ls[0]!.1 == 'F' then
    part n maxPlaces 0 0 all; elabCommand (← `(noncomputable def $(mkIdent n) : Known $grid $cs' := .of $S $(id n `t) $ok (D := $D) (by decide +kernel) $(id n `leads)))
  else if ls.back!.1 == 'P' then
    part n maxPlaces 0 0 all; elabCommand (← `(theorem $(mkIdent n) : Out $S $(id n `places) → Out $S $P := .next $ok $(id cs `start) (D := $D) (by decide +kernel) $(id n `leads)))
  else
    let xs := (Array.range all.size).filter fun i => all[i]!.1 == 'X'; let mut proofs : Array Term := #[]
    for (i, j) in xs.zip ((xs.extract 1 xs.size).push all.size) do
      let a := all[i]!.2.map Int.toNat; let p := n ++ .mkSimple s!"case{i}"; part p a[0]! a[1]! a[2]! (#[all[0]!] ++ all.extract (i + 1) j)
      proofs := proofs.push (← `(.of $ok (D := $D) (by decide +kernel) $(id p `leads)))
    elabCommand (← `(theorem $(mkIdent n) : Out $S $P := .last (k := $(quote all[1]!.2[0]!.toNat)) $ok $(id cs `start) $(← (proofs.extract 1 proofs.size).foldlM (init := proofs[0]!) fun p q => `(.join $p $q))))
def sharedFile (n g : Name) (path : String) : CommandElabM Unit := do
  let ls ← readLines path; let heads := (Array.range ls.size).filter fun i => ls[i]!.1 ∈ ['F', 'G', 'Q']; let mut groups := #[]
  for (i, j) in heads.zip ((heads.extract 1 heads.size).push ls.size) do
    let (k, l) := ls[i]!; let name := .mkSimple (if k == 'F' then s!"f{l[0]!}" else if k == 'G' then s!"g{l[0]!}" else s!"h{l[0]!}_1")
    block (if k == 'F' then `Known ++ name else name) g g (mkIdent `places) (ls.extract i j)
    if k == 'G' then groups := groups.push (← `(⟨$(quote l[0]!.toNat), $(mkIdent name)⟩))
  elabCommand (← `(noncomputable def $(mkIdent n) : List Excluded := [$groups,*]))

macro "shared " n:ident f:str : command => `(run_cmd sharedFile $(quote n.getId) `Grid48 $f)
macro "stage " n:ident g:ident " from " P:term:max : command => let file := "data/hard/" ++ (n.getId.toString.drop 1).toString
  `(set_option maxRecDepth 100000 in regions $n $g $P $(quote (file ++ ".start"))
    set_option maxRecDepth 100000 in run_cmd do block $(quote n.getId) $(quote g.getId) $(quote n.getId) (← `($P)) (← readLines $(quote (file ++ ".txt"))))
elab "angle_grids " f:str : command => do
  for l in ← IO.FS.lines f.getString do elabCommand (← `(angle_grid $(mkIdent (.mkSimple (l.takeWhile (· != ' ')).toString)) $(quote (l.dropWhile (· != ' ')).toString)))
