import Nineteen.Checker.Step

/-! From one step to a whole certificate, by one invariant: every square lies in the region of its own angle bin, and that bin is live. -/
/-- the live bins `t` hold bin `a` with the bounds `N` -/
def Bins.Has (a N : ℕ) : Bins → Prop | .nil => False | .cons a' N' t => (a = a' ∧ N = N') ∨ t.Has a N
/-- the cell `c` belongs to the set `S` -/
abbrev On (S c : ℕ) : Prop := c < maxPlaces ∧ S.testBit c
theorem when (b x : Bool) : (Bool.rec false x b : Bool) = (b && x) := by cases b <;> rfl

/-- the bins `r` are right for a square at `x` with its angle in bin `b`: its bin is live, all numbers are in range, and those of `b` hold -/
def Grid.Good (G : Grid) (r : Bins) (b : ℕ) (x : ℝ × ℝ) : Prop := (∃ N, r.Has b N) ∧ ∀ a N, r.Has a N → a < G.K ∧ G.Allows (a = b) N x
/-- Disjoint squares sit in the cells of `S`: angles in the bins `b c`, centres `p c`, both in the first regions `cells`. -/
structure Sits (G : Grid) (cells : List Bins) (S : ℕ) (b : ℕ → ℕ) (p : ℕ → ℝ × ℝ) : Prop where
  bin : ∀ c, On S c → b c < G.K
  apart : ∀ c c', On S c → On S c' → c' ≠ c → G.Apart (b c) (b c') (p c) (p c')
  first : ∀ c, On S c → G.Good (nth .nil cells c) (b c) (p c)

namespace Grid.Ok
variable {G : Grid} (h : G.Ok) {a b : ℕ} {x y : ℝ × ℝ}
include h

/-! ### Partners -/
/-- **How far a square reaches**: its own bin is one of those over which `edge` takes the smallest bound. -/
theorem edge {r : Bins} (hr : G.Good r b y) :
    ∃ o, G.Lanes (G.edge r) o ∧ ∀ l < G.W, o l ≤ 2 * G.M + 1 ∧ o l + dot (G.U l) y ≤ G.M + G.radius b l := by
  suffices key : ∃ o, G.Lanes (G.edge r) o ∧ ∀ l < G.W, o l ≤ 2 * G.M + 1 ∧ ((∃ N, r.Has b N) → o l + dot (G.U l) y ≤ G.M + G.radius b l) from
    let ⟨o, ho, H⟩ := key; ⟨o, ho, fun l hl => ⟨(H l hl).1, (H l hl).2 hr.1⟩⟩
  replace hr := hr.2
  induction r with
  | nil => exact ⟨_, const _, fun l _ => ⟨le_rfl, fun ⟨_, h⟩ => h.elim⟩⟩
  | cons a N t ih =>
    obtain ⟨o, ho, H⟩ := ih fun a N h => hr a N (.inr h)
    obtain ⟨ha, n, hn, rn⟩ := hr a N (.inl ⟨rfl, rfl⟩)
    have room := h.room
    refine ⟨_, ho.lower (hn.add (radii_lanes (h.rows a ha) h.K0)) all_marks fun l hl => ?_, fun l hl => ⟨?_, ?_⟩⟩
    · have := H l hl; have := rn l hl; have := h.radius_le ha l; constructor <;> omega
    · have := (H l hl).1; simp only [ite_true]; omega
    · simp only [ite_true]; push_cast
      rintro ⟨N', ⟨rfl, -⟩ | hN⟩
      · linarith [(rn l hl).2 rfl, min_le_right (o l : ℝ) (n l + G.radius b l)]
      · linarith [(H l hl).2 ⟨N', hN⟩, min_le_left (o l : ℝ) (n l + G.radius a l)]
theorem in_zone {q : Sq} {o : ℕ → ℕ} (ho : G.Lanes q.edge o) (hr : ∀ l < G.W, o l ≤ 2 * G.M + 1) (ha : a < G.K) {P : ℕ} (hP : G.zone q a P = true)
    {l : ℕ} (hl : l < G.W) : G.M < o l + G.radius a l + dot (G.U l) (G.pt P) := by
  obtain ⟨p, hp, rp⟩ := h.row P
  have := ((ho.add (radii_lanes (h.rows a ha) h.K0)).beyond hp all_marks fun l hl => by
    have := hr l hl; have := rp l hl; have := h.radius_le ha l; have := h.room; constructor <;> omega).1 hP l hl trivial
  have : (p l : ℝ) < o l + G.radius a l := by exact_mod_cast this
  linarith [(rp l hl).2]

/-- **What a partner forbids** lies on the far side of `x`, in the direction in which the squares are apart. -/
theorem foe {r : Bins} (ha : a < G.K) (hr : G.Good r b y) (hd : G.Apart a b x y) : G.Foe (G.sq r) a x := by
  obtain ⟨o, ho, H⟩ := h.edge hr
  obtain ⟨l, hl, hd⟩ := hd
  exact ⟨G.U l, fun P hP => by linarith [h.in_zone ho (fun l hl => (H l hl).1) ha hP hl, (H l hl).2]⟩
theorem foe_none (ha : a < G.K) : G.Foe none a x := ⟨0, fun P hP => by
  have z {l} := h.in_zone (o := fun _ => 0) (l := l) (by simp [Lanes, none]) (fun _ _ => Nat.zero_le _) ha hP
  have h0 := z h.W0; have h1 := z (l := G.lane 0 (2 * G.K)) (Nat.mod_lt _ h.W0); rw [h.U_opp] at h1
  have r (l) : (G.radius a l : ℝ) ≤ G.M := by exact_mod_cast h.radius_le ha l
  simp only [dot, Prod.fst_neg, Prod.snd_neg] at h0 h1; push_cast at h0 h1; linarith [r 0, r (G.lane 0 (2 * G.K))]⟩

/-! ### Bins of one square -/
/-- One bin goes on with bounds that hold, or it is empty and not the square's own. -/
theorem caps {s : St} {k d} (hs : ∀ j, G.Foe (s j) b x) (t : Caps) : ∀ N, G.Allows (a = b) N x → G.caps s a k d t N = true →
    (∃ N', G.Allows (a = b) N' x ∧ k N' = true) ∨ a ≠ b ∧ d = true := by
  induction t with
  | keep => exact fun N hN h => .inl ⟨N, hN, h⟩
  | dead l =>
    intro N hN h'; simp only [Grid.caps, when, Bool.and_eq_true] at h'
    exact .inr ⟨h.empty hN h'.1, h'.2⟩
  | cap j m l A S B t ih =>
    intro N hN h'; simp only [Grid.caps, when, Bool.and_eq_true] at h' ih
    exact ih _ (h.cap (fun e => e ▸ hs j) hN h'.1 h'.2.1) h'.2.2

/-- **One square.** Whatever `k` asks of the remaining bins, they are right again. -/
theorem bins {s : St} {k} (hs : ∀ j, G.Foe (s j) b x) (cs : List Caps) : ∀ o r, (∃ N, o.Has b N ∨ r.Has b N) →
    (∀ a N, o.Has a N ∨ r.Has a N → a < G.K ∧ G.Allows (a = b) N x) → G.bins s k cs o r = true → ∃ r', k r' = true ∧ G.Good r' b x := by
  induction cs with
  | nil =>
    rintro (_ | ⟨a, N, o⟩) r ⟨N', h1⟩ h2 h'
    · exact ⟨r, h', ⟨N', h1.resolve_left id⟩, fun a N h => h2 a N (.inr h)⟩
    · simp [Grid.bins] at h'
  | cons c cs ih =>
    rintro (_ | ⟨a, N, o⟩) r ⟨N₀, h1⟩ h2 h'
    · simp [Grid.bins] at h'
    change G.caps s a _ _ c N = true at h'
    have h3 := h2 a N (.inl (.inl ⟨rfl, rfl⟩))
    rcases h.caps hs c N h3.2 h' with ⟨N', hN, h'⟩ | ⟨hne, h'⟩
    · refine ih _ _ ?_ (fun a' N'' => ?_) h'
      · rcases h1 with (⟨rfl, -⟩ | h1) | h1
        exacts [⟨N', .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨N₀, .inl h1⟩, ⟨N₀, .inr (.inr h1)⟩]
      · rintro (h | ⟨rfl, rfl⟩ | h)
        exacts [h2 _ _ (.inl (.inr h)), ⟨h3.1, hN⟩, h2 _ _ (.inr h)]
    · exact ih _ _ ⟨N₀, h1.imp_left fun h => h.resolve_left fun e => hne e.1.symm⟩ (fun a' N'' h => h2 a' N'' (h.imp_left .inr)) h'

/-! ### The certificate -/
variable {cells start : List Bins} {S : ℕ} {b : ℕ → ℕ} {p : ℕ → ℝ × ℝ} (hs : Sits G cells S b p)
include hs

/-- **A certificate** leads from a state with right regions for all squares to another one, which passes the end test. -/
theorem run {e : St → Bool} (t : Cert) : ∀ s : St, (∀ j, (On S j → s j = G.sq (s j).bins ∧ G.Good (s j).bins (b j) (p j)) ∧ (¬ On S j → s j = none)) →
    G.run e t s = true → ∃ s', e s' = true ∧ ∀ j, On S j → G.Good (s' j).bins (b j) (p j) := by
  have other {i j : ℕ} (h : j ≠ i) (s : St) (q : Sq) : Grid.set s i q j = s j := by simp [Grid.set, h]
  have same (i : ℕ) (s : St) (q : Sq) : Grid.set s i q i = q := by simp [Grid.set]
  induction t with
  | nil => exact fun s hs h => ⟨s, h, fun j hj => ((hs j).1 hj).2⟩
  | cons c t ih =>
    obtain ⟨i, cs⟩ := c
    intro s H h'
    simp only [Grid.run, when, Bool.and_eq_true] at h' ih
    have ho : On S i := by by_contra ho; have := h'.1; rw [(H i).2 ho] at this; exact absurd this (by decide)
    have hr := ((H i).1 ho).2
    have foes (j) : G.Foe (Grid.set s i none j) (b i) (p i) := by
      by_cases e : j = i
      · rw [e, same]; exact h.foe_none (hs.bin _ ho)
      · rw [other e]; by_cases hj : On S j
        · rw [((H j).1 hj).1]; exact h.foe (hs.bin _ ho) ((H j).1 hj).2 (hs.apart _ _ ho hj e)
        · rw [(H j).2 hj]; exact h.foe_none (hs.bin _ ho)
    obtain ⟨r', h3, h4⟩ := h.bins foes cs _ .nil (hr.1.imp fun _ => .inl) (fun a N h => hr.2 a N (h.resolve_right id)) h'.2
    cases r' with
    | nil => exact h4.1.elim fun _ h => h.elim
    | cons a N r =>
      refine ih _ (fun j => ?_) h3
      by_cases e : j = i
      · subst e; rw [same]; exact ⟨fun _ => ⟨rfl, h4⟩, fun h => absurd ho h⟩
      · rw [other e]; exact H j

/-- the same for a certificate in pieces, from the regions `start` -/
theorem leads {e : St → Bool} (H : Leads G S e start) : (∀ c, On S c → G.Good (nth .nil start c) (b c) (p c)) →
    ∃ s, e s = true ∧ ∀ c, On S c → G.Good (s c).bins (b c) (p c) := by
  have go {e : St → Bool} {start c} (h1 : G.run e c (G.start start S) = true) (hr : ∀ c, On S c → G.Good (nth .nil start c) (b c) (p c)) :=
    h.run hs c _ (fun j => ⟨fun hj => by simpa [Grid.start, hj, sq] using hr j hj,
      fun hj => by simp only [On, ← Nat.blt_eq, ← Bool.and_eq_true] at hj; simp [Grid.start, hj]⟩) h1
  induction H with
  | last c h1 => exact go h1
  | next t c h1 _ ih =>
    intro hr; obtain ⟨s, h2, h3⟩ := go h1 hr
    refine ih fun j hj => ?_
    simp only [reaches, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    exact (h2 j (List.mem_range.2 hj.1)).resolve_left (by simp [hj.2]) ▸ h3 j hj
end Grid.Ok
