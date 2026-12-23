import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import Nineteen.Checker.Grid

/-! Numbers as lanes of `w` bits: what the operations of the checker do in every lane. The numbers in the lanes stay below `2 ^ g`,
so a comparison can use the top bit. -/
open Finset
namespace Grid
variable {G : Grid} {N N' A B e : ℕ} {f f' : ℕ → ℕ} {E E' : ℕ → Prop} [DecidablePred E] [DecidablePred E']

/-- `N` holds the numbers `f l` in its lanes -/
def Lanes (G : Grid) (N : ℕ) (f : ℕ → ℕ) : Prop := N = ∑ l ∈ range G.W, f l * 2 ^ (G.w * l)
/-- `e` stands for the set `E` of lanes -/
def Marks (G : Grid) (e : ℕ) (E : ℕ → Prop) [DecidablePred E] : Prop := G.Lanes e fun l => if E l then 2 ^ G.g else 0

theorem Lanes.congr (h : G.Lanes N f) (e : ∀ l < G.W, f l = f' l) : G.Lanes N f' :=
  h.trans (sum_congr rfl fun l hl => by rw [e l (mem_range.1 hl)])
theorem Lanes.add (h : G.Lanes N f) (h' : G.Lanes N' f') : G.Lanes (N + N') fun l => f l + f' l := by
  simp only [Lanes, add_mul, sum_add_distrib] at *; rw [← h, ← h']
theorem Lanes.sub (h : G.Lanes N f) (h' : G.Lanes N' f') (le : ∀ l < G.W, f' l ≤ f l) : G.Lanes (N - N') fun l => f l - f' l := by
  have : G.Lanes N fun l => (f l - f' l) + f' l := h.congr fun l hl => (Nat.sub_add_cancel (le l hl)).symm
  simp only [Lanes, add_mul, sum_add_distrib] at *; omega
theorem Marks.congr (h : G.Marks e E) (h' : ∀ l < G.W, E l ↔ E' l) : G.Marks e E' := Lanes.congr h fun l hl => by simp only [h' l hl]

theorem rep_eq (n : ℕ) {b : ℕ} (hb : 0 < b) : rep n b = ∑ r ∈ range n, 2 ^ (b * r) := by
  simp only [pow_mul]; rw [Nat.geomSum_eq (Nat.le_self_pow hb.ne' 2), ← pow_mul]; rfl
theorem const (c : ℕ) : G.Lanes (rep G.W G.w * c) fun _ => c := by
  rw [Lanes, rep_eq _ (show 0 < G.w from Nat.succ_pos _), sum_mul]; exact sum_congr rfl fun _ _ => mul_comm ..

theorem sum_lt (w : ℕ) {n : ℕ} (h : ∀ l < n, f l < 2 ^ w) : ∑ l ∈ range n, f l * 2 ^ (w * l) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_right (2 ^ (w * n)) (h n (Nat.lt_succ_self n))
    rw [sum_range_succ, Nat.mul_succ, pow_add, mul_comm (2 ^ (w * n))]; linarith [ih fun l hl => h l (Nat.lt_succ_of_lt hl)]
/-- a number is the sum of its lanes, which can be read off -/
theorem digits (N n : ℕ) : N % 2 ^ (G.w * n) = ∑ l ∈ range n, G.num N l * 2 ^ (G.w * l) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ← ih, Nat.mul_succ, pow_add, Nat.mod_mul, mul_comm (2 ^ (G.w * n))]; rfl
theorem Lanes.num (h : G.Lanes N f) (hf : ∀ l < G.W, f l < 2 ^ G.w) {l : ℕ} (hl : l < G.W) : G.num N l = f l := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hl
  have e : N = 2 ^ (G.w * l) * (2 ^ G.w * ∑ i ∈ range k, f (l + (i + 1)) * 2 ^ (G.w * i) + f l) + ∑ i ∈ range l, f i * 2 ^ (G.w * i) := by
    rw [h, hk, add_assoc, sum_range_add, sum_range_succ', mul_sum, add_zero, add_comm, mul_add, mul_sum, mul_comm (f l)]
    congr 2; exact sum_congr rfl fun i _ => by ring
  change N / 2 ^ (G.w * l) % 2 ^ G.w = _
  rw [e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (sum_lt _ fun i hi => hf i (by omega)), add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf l hl)]
theorem Lanes.land (h : G.Lanes N f) (h' : G.Lanes N' f') (hf : ∀ l < G.W, f l < 2 ^ G.w) (hf' : ∀ l < G.W, f' l < 2 ^ G.w) :
    G.Lanes (N &&& N') fun l => f l &&& f' l := by
  have hN : N < 2 ^ (G.w * G.W) := h ▸ sum_lt _ hf
  refine Lanes.congr ((Nat.mod_eq_of_lt (Nat.and_le_left.trans_lt hN)).symm.trans (digits ..)) fun l hl => ?_
  rw [← h.num hf hl, ← h'.num hf' hl]
  exact (congrArg (· % 2 ^ G.w) (Nat.and_div_two_pow ..)).trans (Nat.and_mod_two_pow ..)

/-! ### The operations -/
theorem Lanes.ge (hA : G.Lanes A f) (hB : G.Lanes B f') (he : G.Marks e E) (r : ∀ l < G.W, f l < 2 ^ G.g ∧ f' l ≤ 2 ^ G.g) :
    G.Lanes (A + G.all - B) (fun l => f l + 2 ^ G.g - f' l) ∧ G.Marks (G.ge e A B) fun l => E l ∧ f' l ≤ f l := by
  have hw : 2 ^ G.w = 2 * 2 ^ G.g := pow_succ' ..; have pos := Nat.pow_pos (n := G.g) two_pos
  have hd := (hA.add (const (2 ^ G.g))).sub hB fun l hl => by have := r l hl; omega
  refine ⟨hd, (hd.land he (fun l hl => by have := r l hl; omega) fun l _ => by split_ifs <;> omega).congr fun l hl => ?_⟩
  have := r l hl
  by_cases hE : E l <;> by_cases h : f' l ≤ f l <;> simp only [hE, h, Nat.and_two_pow, ite_true, ite_false, and_true, and_false, Nat.and_zero]
  · rw [show f l + 2 ^ G.g - f' l = 2 ^ G.g + (f l - f' l) by omega, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; simp
  · rw [Nat.testBit_lt_two_pow (by omega)]; simp
theorem Lanes.more (hA : G.Lanes A f) (hB : G.Lanes B f') (he : G.Marks e E) (r : ∀ l < G.W, f l < 2 ^ G.g ∧ f' l ≤ 2 ^ G.g) :
    G.Lanes (G.more e A B) fun l => if E l then f l - f' l else 0 := by
  obtain ⟨hd, ht⟩ := hA.ge hB he r
  have hw : 2 ^ G.w = 2 * 2 ^ G.g := pow_succ' ..; have pos := Nat.pow_pos (n := G.g) two_pos
  have h1 : G.Lanes (G.ge e A B / 2 ^ G.g) fun l => if E l ∧ f' l ≤ f l then 1 else 0 := by
    refine Nat.div_eq_of_eq_mul_right pos (ht.trans ?_)
    rw [mul_sum]; exact sum_congr rfl fun l _ => by beta_reduce; split_ifs <;> ring
  refine (hd.land (ht.sub h1 fun l _ => by split_ifs <;> omega) (fun l hl => by have := r l hl; omega) fun l _ => ?_).congr fun l hl => ?_
  · beta_reduce; split_ifs <;> omega
  have := r l hl
  by_cases hE : E l <;> by_cases h : f' l ≤ f l <;> simp only [hE, h, ite_true, ite_false, and_true, and_false, Nat.sub_self, Nat.and_zero]
  · rw [Nat.and_two_pow_sub_one_eq_mod, show f l + 2 ^ G.g - f' l = f l - f' l + 2 ^ G.g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · omega
theorem Lanes.beyond (hN : G.Lanes N f') (hA : G.Lanes A f) (he : G.Marks e E) (r : ∀ l < G.W, f l < 2 ^ G.g ∧ f' l ≤ 2 ^ G.g) :
    G.beyond e N A = true ↔ ∀ l < G.W, E l → f l < f' l := by
  have h := (hA.ge hN he r).2
  rw [Grid.beyond, Nat.beq_eq, h, sum_eq_zero_iff]
  refine forall_congr' fun l => ?_
  rw [mem_range]; refine imp_congr_right fun _ => ?_
  by_cases h : E l <;> simp [h]
theorem Lanes.raise (hN : G.Lanes N f') (hA : G.Lanes A f) (he : G.Marks e E) (r : ∀ l < G.W, f l < 2 ^ G.g ∧ f' l ≤ 2 ^ G.g) :
    G.Lanes (G.raise e A N) fun l => if E l then max (f l) (f' l) else f' l :=
  (hN.add (hA.more hN he r)).congr fun l _ => by split_ifs <;> omega
theorem Lanes.lower (hN : G.Lanes N f) (hA : G.Lanes A f') (he : G.Marks e E) (r : ∀ l < G.W, f l < 2 ^ G.g ∧ f' l ≤ 2 ^ G.g) :
    G.Lanes (G.lower e A N) fun l => if E l then min (f l) (f' l) else f l :=
  (hN.sub (hN.more hA he r) fun l _ => by split_ifs <;> omega).congr fun l _ => by split_ifs <;> omega

/-! ### The sets of lanes -/
theorem below_marks {n : ℕ} (h : n ≤ G.W) : G.Marks (G.below n) (· < n) := by
  rw [Marks, Lanes, show G.below n = rep n G.w * 2 ^ G.g from rfl, rep_eq _ (show 0 < G.w from Nat.succ_pos _), sum_mul,
    ← sum_subset (range_subset_range.2 h) fun l _ hl => by simp [mem_range.not.1 hl]]
  exact sum_congr rfl fun l hl => by rw [ite_eq_left (mem_range.1 hl), mul_comm]
theorem all_marks : G.Marks G.all fun _ => True := (below_marks le_rfl).congr fun l hl => by simp [hl]
theorem mark_marks {m : ℕ} (h : m < G.W) : G.Marks (G.mark m) (· = m) := by
  simp [Marks, Lanes, Grid.mark, ite_mul, h, pow_add, mul_comm]
theorem window_marks {m l : ℕ} (h : m < G.W) (h1 : 1 ≤ l) (h2 : l < G.W) :
    G.Marks (G.window m l) fun i => m < i ∧ i < m + l ∨ i + G.W < m + l := by
  have pos := Nat.zero_le (2 ^ G.g)
  unfold Grid.window
  cases e : Nat.ble (m + l) G.W
  · have := mt Nat.ble_eq_true_of_le (by rw [e]; exact Bool.false_ne_true)
    refine (Lanes.add (Lanes.sub all_marks (below_marks (n := m + 1) h) fun l _ => ?_) (below_marks (n := m + l - G.W) (by omega))).congr fun i hi => ?_ <;>
      beta_reduce <;> split_ifs <;> omega
  · have := Nat.le_of_ble_eq_true e
    refine (Lanes.sub (below_marks this) (below_marks (n := m + 1) h) fun l _ => ?_).congr fun i hi => ?_ <;> beta_reduce <;> split_ifs <;> omega

/-- a pattern of `K` lanes, four times -/
theorem four_lanes {n : ℕ} (hn : n = ∑ l ∈ range G.K, f l * 2 ^ (G.w * l)) (hK : 0 < G.K) : G.Lanes (G.four n) fun l => f (l % G.K) := by
  have go (r : ℕ) : ∑ l ∈ range (r * G.K), f (l % G.K) * 2 ^ (G.w * l) = (∑ i ∈ range r, 2 ^ (G.w * G.K * i)) * n := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ r, add_mul, hn, mul_sum _ _ (2 ^ (G.w * G.K * r))]
      congr 1; refine sum_congr rfl fun l hl => ?_
      rw [mul_comm r G.K, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hl)]; ring
  rw [Lanes, show G.W = 4 * G.K from rfl, go, ← rep_eq _ (Nat.mul_pos (show 0 < G.w from Nat.succ_pos _) hK)]; rfl
theorem radii_lanes {a : ℕ} (h : nth 0 G.radii a < 2 ^ (G.w * G.K)) (hK : 0 < G.K) : G.Lanes (G.radiiOf a) (G.radius a) :=
  four_lanes ((Nat.mod_eq_of_lt h).symm.trans (digits ..)) hK
end Grid
