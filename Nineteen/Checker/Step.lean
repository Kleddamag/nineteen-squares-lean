import Nineteen.Checker.Normals
import Nineteen.Checker.Lanes

/-! The meaning of the numbers in a region, and why every step of the checker is right. -/
open Real Set Finset

/-- `w` lies between `u` and `v`. If `a, s` lie on the positive side of `u`, `s, b` on that of `v`, and `a, b` on the negative side of `w`, then the
triangle `a s b` holds 0: it is a sum of the corners with positive factors. So no direction `f` has all three on its positive side. -/
theorem triangle {u v w a s b f : ℝ × ℝ} (h1 : 0 < cross u v) (h2 : 0 < cross u w) (h3 : 0 < cross w v) (ua : 0 < dot u a) (us : 0 < dot u s)
    (vs : 0 < dot v s) (vb : 0 < dot v b) (wa : dot w a < 0) (wb : dot w b < 0) : ¬ (0 < dot f a ∧ 0 < dot f s ∧ 0 < dot f b) := by
  rintro ⟨fa, fs, fb⟩
  have va : dot v a < 0 := neg_of_mul_neg_right (a := cross u w) (by simp only [cross, dot] at *; nlinarith [mul_pos h3 ua, mul_neg_of_pos_of_neg h1 wa]) h2.le
  have ub : dot u b < 0 := neg_of_mul_neg_right (a := cross w v) (by simp only [cross, dot] at *; nlinarith [mul_pos h2 vb, mul_neg_of_pos_of_neg h1 wb]) h3.le
  have e (x y c d : ℝ × ℝ) : cross x y * cross c d = dot x c * dot y d - dot x d * dot y c := by simp only [cross, dot]; ring
  have p1 : 0 < cross s b := pos_of_mul_pos_right (e u v s b ▸ by nlinarith [mul_pos us vb, mul_pos vs (neg_pos.2 ub)]) h1.le
  have p2 : 0 < cross b a := pos_of_mul_pos_right (e w v b a ▸ by nlinarith [mul_pos_of_neg_of_neg wb va, mul_pos (neg_pos.2 wa) vb]) h3.le
  have p3 : 0 < cross a s := pos_of_mul_pos_right (e u v a s ▸ by nlinarith [mul_pos ua vs, mul_pos us (neg_pos.2 va)]) h1.le
  have : cross s b * dot f a + cross b a * dot f s + cross a s * dot f b = 0 := by simp only [cross, dot]; ring
  linarith [mul_pos p1 fa, mul_pos p2 fs, mul_pos p3 fb]

theorem dot_sub (u p q : ℝ × ℝ) : dot u (p - q) = dot u p - dot u q := by simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

/-! ### The directions -/
/-- an integer vector as a real one, and the same for the ends of the bins -/
def re (u : ℤ × ℤ) : ℝ × ℝ := (u.1, u.2)
def dr (u : ℕ × ℕ) : ℝ × ℝ := (u.1, u.2)
/-- grows with the angle of `u`, as long as `0 < u.1 + u.2` -/
noncomputable def tilt (u : ℝ × ℝ) : ℝ := u.2 / (u.1 + u.2)
theorem tilt_le {u v : ℝ × ℝ} (hu : 0 < u.1 + u.2) (hv : 0 < v.1 + v.2) : tilt u ≤ tilt v ↔ 0 ≤ cross u v := by
  rw [tilt, tilt, div_le_div_iff₀ hu hv, cross]; constructor <;> intro h <;> linarith
theorem tilt_lt {u v : ℝ × ℝ} (hu : 0 < u.1 + u.2) (hv : 0 < v.1 + v.2) : tilt u < tilt v ↔ 0 < cross u v := by
  rw [tilt, tilt, div_lt_div_iff₀ hu hv, cross]; constructor <;> intro h <;> linarith

namespace Grid
/-- the direction of lane `l` -/
def U (G : Grid) (l : ℕ) : ℝ × ℝ := re (G.vec l)
/-- the point that is stored as `P` -/
def pt (G : Grid) (P : ℕ) : ℝ × ℝ := ((P % 2 ^ (G.t + 1) : ℕ) - 2 ^ G.t, (P / 2 ^ (G.t + 1) % 2 ^ (G.t + 1) : ℕ) - 2 ^ G.t)

theorem packed_eq (w : ℕ) (n : ℕ → ℤ) (k : ℕ) : packed w n k = ∑ i ∈ range k, n i * 2 ^ (w * i) := by
  induction k with | zero => rfl | succ k ih => rw [sum_range_succ, ← ih]; rfl
theorem every_of {f : ℕ → Bool} : ∀ {n : ℕ}, every f n = true → ∀ a < n, f a = true
  | n + 1, h, a, ha => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    exacts [every_of h2 a h, h1]
theorem quart_add (k j v) : quart (k + j) v = quart k (quart j v) := by
  induction k with
  | zero => simp [quart]
  | succ k ih => rw [Nat.succ_add]; simp [quart, ih]

namespace Ok
variable {G : Grid} (h : G.Ok)
include h
theorem K0 : 0 < G.K := by have := h.K; omega
theorem W0 : 0 < G.W := Nat.mul_pos four_pos h.K0
theorem vec_add (k l : ℕ) : G.vec (l + k * G.K) = quart k (G.vec l) := by
  simp only [vec]; rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ h.K0, ← quart_add]; congr 1; omega
/-- `K` lanes further is a quarter turn -/
theorem U_add (l : ℕ) : G.U (l + G.K) = (-(G.U l).2, (G.U l).1) := by
  have := h.vec_add 1 l; rw [one_mul] at this; rw [U, this]; simp [quart, U, re]
theorem U_mod (l : ℕ) : G.U (l % G.W) = G.U l :=
  Function.Periodic.map_mod_nat (fun l => by rw [show l + G.W = l + G.K + G.K + G.K + G.K by have : G.W = 4 * G.K := rfl; omega]; simp [h.U_add]) l
theorem U_opp (l : ℕ) : G.U (G.lane l (2 * G.K)) = -G.U l := (h.U_mod _).trans (by change G.U (l + 2 * G.K) = _; rw [two_mul, ← add_assoc, h.U_add, h.U_add]; rfl)

theorem ray_pos {j : ℕ} (hj : j ≤ G.K) : 0 < (dr (G.ray j)).1 + (dr (G.ray j)).2 := by
  have : 0 < entry G.xs j + entry G.ys j := by
    by_contra! h'
    rcases hj.lt_or_eq with hj | rfl
    · have := h.next j hj; simp [show entry G.xs j = 0 by omega, show entry G.ys j = 0 by omega] at this
    · have := congrArg Prod.snd h.last; simp only [ray] at this; omega
  simp only [dr, ray]; exact_mod_cast this
theorem mono {i j : ℕ} (hij : i < j) (hj : j ≤ G.K) : tilt (dr (G.ray i)) < tilt (dr (G.ray j)) := by
  have next (a) (ha : a < G.K) : tilt (dr (G.ray a)) < tilt (dr (G.ray (a + 1))) := by
    rw [tilt_lt (h.ray_pos ha.le) (h.ray_pos ha)]
    have : (entry G.ys a * entry G.xs (a + 1) : ℝ) < entry G.xs a * entry G.ys (a + 1) := by exact_mod_cast h.next a ha
    simp only [cross, dr, ray]; linarith
  induction j, hij using Nat.le_induction with
  | base => exact next i hj
  | succ j _ ih => exact (ih (by omega)).trans (next j hj)
theorem cross_ray {i j : ℕ} (hij : i < j) (hj : j ≤ G.K) : 0 < cross (dr (G.ray i)) (dr (G.ray j)) :=
  (tilt_lt (h.ray_pos (by omega)) (h.ray_pos hj)).1 (h.mono hij hj)
/-- the lanes go around in order -/
theorem cross_pos {i j : ℕ} (hij : i < j) (hj : j < i + 2 * G.K) : 0 < cross (G.U i) (G.U j) := by
  have low {l} (hl : l < G.K) : G.U l = (-(dr (G.ray l)).2, (dr (G.ray l)).1) := by simp [U, vec, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, quart, re, dr]
  have x0 {l} (hl : l < G.K) : 0 < (dr (G.ray l)).1 := by have := h.cross_ray hl le_rfl; rw [h.last] at this; simpa [cross, dr] using this
  have y0 (l) : 0 ≤ (dr (G.ray l)).2 := by simp [dr]
  rcases Nat.lt_or_ge i G.K with hi | hi <;> rcases Nat.lt_or_ge j G.K with hj' | hj' <;> [skip; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj'; omega; skip]
  · have := h.cross_ray hij hj'.le; rw [low hi, low hj']; simp only [cross] at *; linarith
  · rw [h.U_add]
    rcases Nat.lt_or_ge j G.K with hj' | hj'
    · rw [low hi, low hj']; simp only [cross]; nlinarith [mul_pos (x0 hi) (x0 hj'), mul_nonneg (y0 i) (y0 j)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj'
      have := h.cross_ray (show j < i by omega) hi.le; rw [h.U_add, low hi, low (by omega)]; simp only [cross] at *; linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj'
    have := h.K0; have := cross_pos (i := i) (j := j) (by omega) (by omega); rw [h.U_add, h.U_add]; simp only [cross] at *; linarith
termination_by i

theorem radius_at {b l : ℕ} (hb : b < G.K) (hl : l ≤ G.K) : G.radiusOk b l = true := by
  have := every_of (h.radii (b % 5) (Nat.mod_lt _ (by omega))) (b / 5) (by omega)
  rw [show 5 * (b / 5) + b % 5 = b from Nat.div_add_mod .., Bool.or_eq_true] at this
  exact every_of (this.resolve_left fun h => hb.not_ge (Nat.le_of_ble_eq_true h)) l (by omega)
omit h in
theorem radius_mod (a l : ℕ) : G.radius a (l % G.K) = G.radius a l := by unfold radius; rw [show (l % G.K).mod G.K = l.mod G.K from Nat.mod_mod ..]
theorem radius_le {a : ℕ} (ha : a < G.K) (l : ℕ) : G.radius a l ≤ G.M :=
  radius_mod a l ▸ Nat.le_of_ble_eq_true ((Bool.and_eq_true ..).mp (h.radius_at ha (Nat.mod_lt l h.K0).le)).1

/-- the numbers of a point -/
theorem row (P : ℕ) : ∃ r, G.Lanes (G.row P) r ∧ ∀ l < G.W, r l ≤ 2 * G.M ∧ (r l : ℝ) = G.M - dot (G.U l) (G.pt P) := by
  let X : ℕ := P % 2 ^ (G.t + 1); let Y : ℕ := P / 2 ^ (G.t + 1) % 2 ^ (G.t + 1)
  let z (l : ℕ) : ℤ := G.M - ((G.vec l).1 * (X - 2 ^ G.t) + (G.vec l).2 * (Y - 2 ^ G.t))
  have hz (l) (hl : l < G.W) : 0 ≤ z l ∧ z l ≤ 2 * G.M := by
    have b (P : ℕ) (u : ℤ) : |u * ((P % 2 ^ (G.t + 1) : ℕ) - 2 ^ G.t)| ≤ 2 ^ G.t * |u| := by
      have : P % 2 ^ (G.t + 1) < 2 ^ G.t * 2 := Nat.mod_lt _ (by positivity)
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.2 (by zify at this ⊢; constructor <;> omega)) (abs_nonneg _)
    have h1 := abs_le.1 (b P (G.vec l).1); have h2 := abs_le.1 (b (P / 2 ^ (G.t + 1)) (G.vec l).2)
    have h3 : ((2 ^ G.t * ((G.vec l).1.natAbs + (G.vec l).2.natAbs) : ℕ) : ℤ) ≤ G.M := by exact_mod_cast h.size l hl
    push_cast [Int.natCast_natAbs] at h3
    simp only [z, X, Y]; constructor <;> linarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ l < G.W, (r l : ℤ) = z l := ⟨fun l => (z l).toNat, fun l hl => Int.toNat_of_nonneg (hz l hl).1⟩
  refine ⟨r, Nat.sub_eq_of_eq_add ?_, fun l hl => ⟨by have := hz l hl; have := hr l hl; omega, ?_⟩⟩
  · have := const (G := G) G.M
    unfold Lanes at this
    zify at this ⊢; rw [sum_congr rfl fun l hl => by rw [hr l (mem_range.1 hl)]]
    change (rep G.W G.w * G.M + 2 ^ G.t * (G.ux + G.uy) : ℤ) = _ + ((X : ℤ) * G.ux + Y * G.uy)
    rw [this, h.ux, h.uy, packed_eq, packed_eq, ← sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by simp only [z]; ring
  · rw [← Int.cast_natCast, hr l hl]; simp only [z, X, Y, dot, U, re, pt, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
end Ok

/-! ### Regions -/
/-- The numbers in `N` are in range; and if `c`, then the point `x` lies in the region: `u l · x ≤ M - n l` in every lane. -/
def Allows (G : Grid) (c : Prop) (N : ℕ) (x : ℝ × ℝ) : Prop := ∃ n, G.Lanes N n ∧ ∀ l < G.W, n l ≤ 2 * G.M + 1 ∧ (c → n l + dot (G.U l) x ≤ G.M)
/-- `u · x` is smaller than `u · P` for all points `P` that the square `q` forbids to bin `a`, with the same direction `u` -/
def Foe (G : Grid) (q : Sq) (a : ℕ) (x : ℝ × ℝ) : Prop := ∃ u, ∀ P, G.zone q a P = true → dot u x < dot u (G.pt P)
/-- What disjoint squares satisfy: in some direction the distance is at least the sum of the half-widths. -/
def Apart (G : Grid) (a b : ℕ) (x y : ℝ × ℝ) : Prop := ∃ l < G.W, (G.radius a l + G.radius b l : ℝ) ≤ dot (G.U l) y - dot (G.U l) x

namespace Ok
variable {G : Grid} (h : G.Ok) {c : Prop} {N R e a m l : ℕ} {x : ℝ × ℝ} {E : ℕ → Prop} [DecidablePred E]
include h

theorem M2 : 2 * G.M + 1 < 2 ^ G.g := by have := h.room; omega
/-- new numbers that hold for `x` in the lanes of `e` -/
theorem raise (hN : G.Allows c N x) (he : G.Marks e E) {r : ℕ → ℕ} (hR : G.Lanes R r)
    (hr : ∀ l < G.W, r l ≤ 2 * G.M + 1 ∧ (c → E l → r l + dot (G.U l) x ≤ G.M)) : G.Allows c (G.raise e R N) x := by
  obtain ⟨n, hn, rn⟩ := hN
  have := h.M2
  refine ⟨_, hn.raise hR he fun l hl => ⟨by have := (hr l hl).1; omega, by have := (rn l hl).1; omega⟩, fun l hl => ⟨?_, fun hc => ?_⟩⟩
  · have := (hr l hl).1; have := (rn l hl).1; split_ifs <;> omega
  · split_ifs with hE <;> [rcases max_choice (r l) (n l) with e | e <;> rw [e]; skip]
    exacts [(hr l hl).2 hc hE, (rn l hl).2 hc, (rn l hl).2 hc]
/-- a point beyond the bounds in the lanes of `e` -/
theorem past (hN : G.Allows c N x) (he : G.Marks e E) {P : ℕ} (hb : G.beyond e N (G.row P) = true) (hc : c) {l : ℕ} (hl : l < G.W) (hE : E l) :
    0 < dot (G.U l) (G.pt P - x) := by
  obtain ⟨n, hn, rn⟩ := hN
  obtain ⟨r, hr, rr⟩ := h.row P
  have := h.M2
  have h1 := (hn.beyond hr he fun l hl => ⟨by have := (rr l hl).1; omega, by have := (rn l hl).1; omega⟩).1 hb l hl hE
  have h1 : (r l : ℝ) < n l := by exact_mod_cast h1
  rw [dot_sub]; linarith [(rn l hl).2 hc, (rr l hl).2]

/-- the lanes between `m` and `lane m l`, and that their directions lie between those two -/
theorem turn (ht : G.turn m l = true) : m < G.W ∧ G.lane m l < G.W ∧ 0 < cross (G.U m) (G.U (G.lane m l)) ∧ ∃ E : ℕ → Prop, ∃ _ : DecidablePred E,
    G.Marks (G.window m l) E ∧ ∀ i, E i → 0 < cross (G.U m) (G.U i) ∧ 0 < cross (G.U i) (G.U (G.lane m l)) := by
  simp only [Grid.turn, Bool.and_eq_true] at ht
  have h1 : m < G.W := Nat.le_of_ble_eq_true ht.1.1; have h2 : 1 ≤ l := Nat.le_of_ble_eq_true ht.1.2; have h3 : l < 2 * G.K := Nat.le_of_ble_eq_true ht.2
  have hW : G.W = 4 * G.K := rfl
  have e : G.U (G.lane m l) = G.U (m + l) := h.U_mod _
  refine ⟨h1, Nat.mod_lt _ h.W0, by rw [e]; exact h.cross_pos (by omega) (by omega), _, inferInstance, window_marks h1 h2 (by omega), fun i hi => ?_⟩
  rw [e]
  rcases hi with hi | hi
  · exact ⟨h.cross_pos hi.1 (by omega), h.cross_pos hi.2 (by omega)⟩
  · rw [show G.U i = G.U (i + G.W) by rw [← h.U_mod, ← Nat.add_mod_right, h.U_mod]]
    exact ⟨h.cross_pos (by omega) (by omega), h.cross_pos hi (by omega)⟩

/-- **A cap is right.** The corners lie beyond the bounds in the lanes `m` and `lane m l`. If `x` were beyond the new bound in a lane between
them, then the triangle would hold `x`, and no line through `x` would have all of it on one side; but `Foe` gives such a line. -/
theorem cap {q : Sq} {A S B : ℕ} (hq : c → G.Foe q a x) (hN : G.Allows c N x) (ht : G.turn m l = true) (hb : G.tri q a N m (G.lane m l) A S B = true) :
    G.Allows c (G.raise (G.window m l) (G.lower G.all (G.row B) (G.row A)) N) x := by
  obtain ⟨hm, hm', h3, E, _, hE, hE'⟩ := h.turn ht
  obtain ⟨r, hr, rr⟩ := h.row A; obtain ⟨r', hr', rr'⟩ := h.row B
  have := h.M2
  refine h.raise hN hE (hr.lower hr' all_marks fun l hl => ⟨by have := (rr l hl).1; omega, by have := (rr' l hl).1; omega⟩) fun i hi => ⟨?_, fun hc hi' => ?_⟩
  · have := (rr i hi).1; simp only [ite_true]; omega
  by_contra! hlt
  simp only [ite_true, Nat.cast_min] at hlt
  simp only [Grid.tri, Bool.and_eq_true, Bool.or_eq_true] at hb
  have past {k P} (hk : k < G.W) (hb : G.beyond (G.mark k) N (G.row P) = true) := h.past hN (mark_marks hk) hb hc hk rfl
  obtain ⟨hz, ⟨⟨bA, bS⟩, bS'⟩, bB⟩ := hb
  replace bA := past hm bA; replace bS := past hm bS; replace bS' := past hm' bS'; replace bB := past hm' bB
  obtain ⟨u, hu⟩ : ∃ u, 0 < dot u (G.pt A - x) ∧ 0 < dot u (G.pt S - x) ∧ 0 < dot u (G.pt B - x) := by
    rcases hz with ⟨e, e'⟩ | ⟨⟨zA, zS⟩, zB⟩
    · rw [← Nat.eq_of_beq_eq_true e', ← Nat.eq_of_beq_eq_true e]; exact ⟨_, bA, bA, bA⟩
    · obtain ⟨u, hu⟩ := hq hc; simp only [dot_sub, sub_pos]; exact ⟨u, hu A zA, hu S zS, hu B zB⟩
  obtain ⟨c1, c2⟩ := hE' i hi'
  refine triangle h3 c1 c2 bA bS bS' bB ?_ ?_ hu <;> rw [dot_sub]
  exacts [by linarith [(rr i hi).2, min_le_left (r i : ℝ) (r' i)], by linarith [(rr' i hi).2, min_le_right (r i : ℝ) (r' i)]]

/-- **An empty region holds nothing.** -/
theorem empty (hN : G.Allows c N x) (he : G.empty N l = true) : ¬ c := fun hc => by
  obtain ⟨n, hn, rn⟩ := hN
  obtain ⟨hl, he⟩ := (Bool.and_eq_true ..).mp he
  have hl : l < G.W := Nat.le_of_ble_eq_true hl; have hl' : G.lane l (2 * G.K) < G.W := Nat.mod_lt _ h.W0
  have r (i) (hi : i < G.W) : n i < 2 ^ G.w := by have := (rn i hi).1; have := h.M2; have : 2 ^ G.w = 2 * 2 ^ G.g := pow_succ' ..; omega
  have he : 2 * G.M + 1 ≤ G.num N l + G.num N (G.lane l (2 * G.K)) := Nat.le_of_ble_eq_true he
  rw [hn.num r hl, hn.num r hl'] at he
  have h1 := (rn _ hl).2 hc; have h2 := (rn _ hl').2 hc; rw [h.U_opp] at h2
  have : (2 * G.M + 1 : ℝ) ≤ n l + n (G.lane l (2 * G.K)) := by exact_mod_cast he
  simp only [dot, Prod.fst_neg, Prod.snd_neg] at h1 h2; linarith
end Ok
end Grid
