import Nineteen.Meaning.Bridge
import Nineteen.Meaning.Cases
import Mathlib.Util.CompileInductive
/-! Certificates that share facts, and chains of certificates. A fact is about at most four cells: whenever they are occupied, their squares lie in the regions of
a table. A certificate for more cells may begin with the common part of all tables that speak of them, instead of with the cells themselves. The aim is
always `Out g P`: no packing has squares in the cells of `g` that lie in the places `P`. -/
open Real Set Grid

/-! ### Regions as tables -/
compile_inductive% Bins
/-- only the bins from `lo` to before `hi` -/
def Bins.only (lo hi : ℕ) (t : Bins) : Bins := Bins.rec .nil (fun a N _ r => bif Nat.ble lo a && Nat.blt a hi then .cons a N r else r) t
/-- the bins in the other order, before `r` -/
def Bins.turn (t : Bins) : Bins → Bins := Bins.rec (fun r => r) (fun a N _ f r => f (.cons a N r)) t
/-- equal, compared number by number -/
def Bins.same (t : Bins) : Bins → Bool := Bins.rec isNil (fun a N _ f t' => t'.casesOn false fun b M t' => Nat.beq a b && (Nat.beq N M && f t')) t
/-- the live bins of a table, which begins with the bin `k`: an entry is the bounds of a bin plus one, or 0 if the bin is dead -/
def toBins (l : List ℕ) : ℕ → Bins := List.rec (fun _ => .nil) (fun M _ f k => bif Nat.beq M 0 then f (Nat.succ k) else .cons k (M - 1) (f (Nat.succ k))) l
/-- what two tables have in common: the bins that are live in both, with the tighter bound in each lane -/
def Grid.common (G : Grid) (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (fun _ => []) (fun M _ f l' => l'.casesOn [] fun N l' => (bif Nat.beq M 0 || Nat.beq N 0 then 0 else G.raise G.all (N - 1) (M - 1) + 1) :: f l') l
/-- the table `l` is right for a square at `x` with its angle in the bin `b`; `Grid.Good` says the same for bins -/
def Grid.Fits (G : Grid) (l : List ℕ) (b : ℕ) (x : ℝ × ℝ) : Prop := nth 0 l b ≠ 0 ∧ ∀ a N, nth 0 l a = N + 1 → a < G.K ∧ G.Allows (a = b) N x

variable {G : Grid} {cells : List Bins} {S b : ℕ} {x : ℝ × ℝ} {l l' : List ℕ} {r : Bins}
theorem Bins.turn_has {a N : ℕ} : ∀ {t r : Bins}, (t.turn r).Has a N ↔ t.Has a N ∨ r.Has a N
  | .nil, r => by simp [turn, Has]
  | .cons b M t, r => by change (t.turn (.cons b M r)).Has a N ↔ _; rw [turn_has]; simp only [Has]; tauto
theorem Bins.same_eq : ∀ {t t' : Bins}, t.same t' = true → t = t'
  | .nil, .nil, _ => rfl
  | .cons a N t, .cons b M t', h => by
    change (Nat.beq a b && (Nat.beq N M && t.same t')) = true at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h; rw [h.1, h.2.1, same_eq h.2.2]
  | .nil, .cons .., h | .cons .., .nil, h => absurd (show false = true from h) (by decide)
theorem Bins.only_has {lo hi a N : ℕ} : ∀ {t : Bins}, (t.only lo hi).Has a N ↔ t.Has a N ∧ lo ≤ a ∧ a < hi
  | .nil => by simp [only, Has]
  | .cons b M t => by
    change (bif Nat.ble lo b && Nat.blt b hi then Bins.cons b M (t.only lo hi) else t.only lo hi).Has a N ↔ _
    rw [show (Nat.ble lo b && Nat.blt b hi) = decide (lo ≤ b ∧ b < hi) by rw [Bool.eq_iff_iff]; simp, Bool.cond_decide]
    split_ifs with h <;> simp only [Has, only_has (t := t)] <;> constructor <;> (try rintro (⟨rfl, rfl⟩ | h')) <;> tauto
theorem toBins_has {a N : ℕ} : ∀ {l : List ℕ} {k : ℕ}, (toBins l k).Has a N ↔ ∃ i, a = k + i ∧ nth 0 l i = N + 1
  | [], _ => by simp [toBins, Bins.Has, nth]
  | 0 :: l, k => by change (toBins l (k + 1)).Has a N ↔ _; rw [← Nat.or_exists_add_one]; simp [toBins_has, nth, Nat.add_right_comm k 1, ← Nat.add_assoc]
  | (M + 1) :: l, k => by
    change (Bins.cons k M (toBins l (k + 1))).Has a N ↔ _
    rw [← Nat.or_exists_add_one]; simp [Bins.Has, toBins_has, nth, Nat.add_right_comm k 1, ← Nat.add_assoc, eq_comm]
theorem nth_common : ∀ {l l' : List ℕ} {a : ℕ}, nth 0 (G.common l l') a =
    if nth 0 l a = 0 ∨ nth 0 l' a = 0 then 0 else G.raise G.all (nth 0 l' a - 1) (nth 0 l a - 1) + 1
  | [], _, _ => by simp [common, nth]
  | _ :: _, [], _ => by simp [common, nth]
  | M :: l, N :: l', 0 => by change (bif Nat.beq M 0 || Nat.beq N 0 then _ else _) = _; by_cases h : M = 0 <;> by_cases h' : N = 0 <;> simp [nth, h, h']
  | _ :: l, _ :: l', a + 1 => nth_common (l := l) (l' := l')
theorem Grid.fits_iff : G.Fits l b x ↔ G.Good (toBins l 0) b x := by simp [Fits, Good, toBins_has, Nat.exists_eq_add_one, Nat.pos_iff_ne_zero]
theorem Grid.Fits.common (hG : G.Ok) (h : G.Fits l b x) (h' : G.Fits l' b x) : G.Fits (G.common l l') b x := by
  refine ⟨by rw [nth_common, ite_eq_right (by simp [h.1, h'.1])]; simp, fun a N e => ?_⟩
  rw [nth_common] at e; split_ifs at e with c; push Not at c
  obtain ⟨M, e1⟩ := Nat.exists_eq_succ_of_ne_zero c.1; obtain ⟨M', e2⟩ := Nat.exists_eq_succ_of_ne_zero c.2
  obtain ⟨n, hn, rn⟩ := (h'.2 a M' e2).2
  obtain rfl : _ = N := by simpa [e1, e2] using e
  exact ⟨(h.2 a M e1).1, hG.raise (h.2 a M e1).2 all_marks hn fun l hl => ⟨(rn l hl).1, fun hc _ => (rn l hl).2 hc⟩⟩

/-! ### Facts -/
/-- a table `t c` for each cell `c` of `S`: it is right for the square of this cell whenever all cells of `S` are occupied -/
structure Known (G : Grid) (cells : List Bins) where
  S : ℕ
  t : List (List ℕ)
  ok : ∀ b p, Sits G cells S b p → ∀ c, On S c → G.Fits (nth [] t c) (b c) (p c)
/-- the regions for the cell `c` from some tables for it -/
def begin (G : Grid) (cells : List Bins) (c : ℕ) : List (List ℕ) → Bins | [] => nth .nil cells c | l :: L => toBins (L.foldl G.common l) 0
/-- **Where a certificate may begin**: `D` has the facts for each cell. If there are cases, the angle of the square in the cell `k` is in a bin from `lo` to before `hi`. -/
def begins (S : ℕ) (D : List (List (Known G cells))) (k lo hi : ℕ) : List Bins := (List.range maxPlaces).map fun c => bif Nat.testBit S c then
  let r := begin G cells c ((nth [] D c).map fun f => nth [] f.t c); bif Nat.beq c k then r.only lo hi else r else .nil
/-- the facts in `D` are about cells of `S` only, and each one about its cell -/
def about (S : ℕ) (D : List (List (Known G cells))) : Bool :=
  (List.range maxPlaces).all fun c => (nth [] D c).all fun f => Nat.testBit f.S c && Nat.beq (Nat.land f.S S) f.S

variable {D : List (List (Known G cells))} {k lo hi : ℕ} {b : ℕ → ℕ} {p : ℕ → ℝ × ℝ} {e : St → Bool}
theorem nth_map {α : Type} {d : α} {f : ℕ → α} {n c : ℕ} (h : c < n) : nth d ((List.range n).map f) c = f c := by
  have (l : List α) : ∀ c, nth d l c = l.getD c d := by induction l <;> rintro (_ | c) <;> simp_all [nth]
  simp [this, h]
/-- **What a certificate says that begins with facts.** -/
theorem Leads.known (hG : G.Ok) (a : about S D = true) (l : Leads G S e (begins S D k lo hi)) (s : Sits G cells S b p) (hk : On S k → lo ≤ b k ∧ b k < hi) :
    ∃ s', e s' = true ∧ ∀ c, On S c → G.Good (s' c).bins (b c) (p c) := by
  have good {c} (hc : On S c) : G.Good (begin G cells c ((nth [] D c).map fun f => nth [] f.t c)) (b c) (p c) := by
    have fits : ∀ l ∈ (nth [] D c).map fun f => nth [] f.t c, G.Fits l (b c) (p c) := List.forall_mem_map.2 fun f hf => by
      have h := List.all_eq_true.1 (List.all_eq_true.1 a c (List.mem_range.2 hc.1)) f hf
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      have sub {j} (hj : On f.S j) : On S j := ⟨hj.1, by have := hj.2; rw [← h.2] at this; exact (Bool.and_eq_true_iff.1 ((Nat.testBit_and f.S S j).symm.trans this)).2⟩
      exact f.ok b p ⟨fun j h => s.bin j (sub h), fun i j hi hj => s.apart i j (sub hi) (sub hj), fun j h => s.first j (sub h)⟩ c ⟨hc.1, h.1⟩
    revert fits; cases (nth [] D c).map fun f => nth [] f.t c with
    | nil => exact fun _ => s.first c hc
    | cons l L => exact fun fits => Grid.fits_iff.1 (List.foldlRecOn (motive := (G.Fits · (b c) (p c))) L _ (fits _ (.head _)) fun l hl l' h => hl.common hG (fits l' (.tail _ h)))
  exact hG.leads s l fun c hc => by
    rw [begins, nth_map hc.1, hc.2, Bool.cond_true]
    by_cases e : c = k
    · subst e; simpa [Good, Bins.only_has, hk hc, and_assoc] using ⟨(good hc).1, fun a N h _ _ => (good hc).2 a N h⟩
    · simpa [e] using good hc
/-- the certificate has no cases: there is no cell with the number `maxPlaces` -/
theorem no_cases : On S maxPlaces → 0 ≤ b maxPlaces ∧ b maxPlaces < 0 := fun h => absurd h.1 (lt_irrefl _)
/-- the end test of a fact: the bins that are left are those of the tables `t`, in one or the other order -/
def arrives (S : ℕ) (t : List (List ℕ)) (s : St) : Bool := (List.range maxPlaces).all fun c => !Nat.testBit S c ||
  ((s c).bins.same (toBins (nth [] t c) 0) || ((s c).bins.turn .nil).same (toBins (nth [] t c) 0))
/-- **A fact from a certificate**, which may begin with other facts -/
def Known.of (S : ℕ) (t : List (List ℕ)) (hG : G.Ok) (a : about S D = true) (l : Leads G S (arrives S t) (begins S D maxPlaces 0 0)) : Known G cells := ⟨S, t, fun _ _ s c hc => by
  obtain ⟨s', h1, h2⟩ := l.known hG a s no_cases
  have h1 := List.all_eq_true.1 h1 c (List.mem_range.2 hc.1)
  simp only [hc.2, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
  rw [Grid.fits_iff]; rcases h1 with h | h <;> rw [← Bins.same_eq h]
  exacts [h2 c hc, by simpa only [Good, Bins.turn_has, Bins.Has, or_false] using h2 c hc]⟩
/-- No disjoint squares sit in the cells of `S`, if the angle of the one in the cell `k` is in a bin from `lo` to before `hi`. -/
def Never (G : Grid) (cells : List Bins) (S k lo hi : ℕ) : Prop := ∀ b p, Sits G cells S b p → ¬ (lo ≤ b k ∧ b k < hi)
theorem Never.of (hG : G.Ok) (a : about S D = true) (l : Leads G S (fun _ => false) (begins S D k lo hi)) : Never G cells S k lo hi :=
  fun _ _ s h => let ⟨_, h, _⟩ := l.known hG a s fun _ => h; Bool.false_ne_true h
theorem Never.join {m : ℕ} (h : Never G cells S k lo m) (h' : Never G cells S k m hi) : Never G cells S k lo hi :=
  fun b p s x => (lt_or_ge (b k) m).elim (fun y => h b p s ⟨x.1, y⟩) fun y => h' b p s ⟨y, x.2⟩

/-! ### Packings -/
/-- No packing has squares in the cells of `g` that lie in the places `P`. -/
def Out (g : ℕ) (P : ℕ → Place) : Prop := ∀ ⦃n⦄ ⦃z : Fin n → ℝ × ℝ⦄ ⦃θ⦄, IsPacking boxSide (fun i => z i + (boxSide / 2, boxSide / 2)) θ →
  ∀ ⦃f⦄, Homes g z f → ¬ Placed P g f z θ
namespace Out
variable {g : ℕ} {P Q : ℕ → Place} {cuts : ℕ → List Caps}
/-- Certificates for all angles of the square in the cell `k` that leave no regions exclude the places `P`. -/
theorem last (hG : G.Ok) (hP : G.Start cells P cuts) (h : Never G cells g k 0 G.K) (hk : On g k := by decide) : Out g P :=
  fun _ _ _ hz _ hf hp => let ⟨b, _, s⟩ := hp.sits hG hP hz hf.2; h b _ s ⟨Nat.zero_le _, s.bin k hk⟩
/-- A certificate leads from the places `P` to the places `Q`, and these are excluded. -/
theorem next {L : ℕ → List (List ℕ)} (hG : G.Ok) (hP : G.Start cells P cuts) (a : about g D = true) (l : Leads G g (G.inside L Q) (begins g D maxPlaces 0 0))
    (H : Out g Q) : Out g P := fun _ _ _ hz _ hf hp =>
  let ⟨_, hb, s⟩ := hp.sits hG hP hz hf.2; let ⟨_, h1, h2⟩ := l.known hG a s no_cases; H hz hf (.of_inside hG h1 hb h2)
/-- Two cases for the square in the cell `c`: its angle is at most that of the direction `m`, or at least that. -/
theorem cases (m : ℕ × ℕ) (c : ℕ) (a : Out g (upto m c P)) (b : Out g (after m c P)) : Out g P := fun _ _ _ hz _ hf hp => (hp.cases m c).elim (a hz hf) (b hz hf)
end Out

/-- a group of cells that no packing fills -/
structure Excluded where
  g : ℕ
  out : Out g places
theorem Excluded.impossible {n : ℕ} (l : List Excluded) : ∀ g ∈ l.map Excluded.g, _root_.cells.Impossible n g := fun g hg _ ⟨_, hz⟩ ⟨_, hf⟩ => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg; exact a.out hz hf (Homes.placed hf _)
