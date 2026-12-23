import Nineteen.Geometry.Ball
import Nineteen.Checker.Sound
/-! The last places of a chain in ball arithmetic, for the squares around the best packing. -/
open Real Set Ball

/-- the largest `a x + b y` in a piece -/
def Piece.most (p : Piece) (a b : Int) : Int := (p.corners.map fun v => a * v.1 + b * v.2).foldr max (-10 ^ 7)
/-- bounds for the length of a direction -/
def len (u : Nat × Nat) : ℚ × ℚ := let r := Nat.sqrt (10 ^ 16 * (u.1 ^ 2 + u.2 ^ 2)); (r / 10 ^ 8, (r + 1) / 10 ^ 8)
/-- A piece in ball arithmetic, for a box whose side is between `s` and `s'`: the centre, measured from the lower left corner, and the direction. Beyond
about 63 degrees the direction is a quarter turn less, because the last step wants almost upright squares near 0 degrees. -/
def Piece.ball (s s' : ℚ) (p : Piece) : (Ball × Ball) × (Ball × Ball) :=
  let most (a b : Int) : ℚ := p.most a b / 500000
  let d := (ends (p.hi.1 / (len p.hi).2) (p.lo.1 / (len p.lo).1), ends (p.lo.2 / (len p.lo).2) (p.hi.2 / (len p.hi).1))
  ((ends (-most (-1) 0) (most 1 0) + ends (s / 2) (s' / 2), ends (-most 0 (-1)) (most 0 1) + ends (s / 2) (s' / 2)),
    if 2 * p.lo.1 < p.lo.2 then _root_.turn 3 d else d)

/-- For two vectors `(p, q)` and `(r, s)` in the first quadrant, the second one of length 1 and with the larger angle: its `x` is at most `p`, its `y`
at least `q`, both divided by the length of the first one. -/
theorem later {p q r s a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (e : r ^ 2 + s ^ 2 = 1) (h : q * r ≤ p * s) (ha : 0 < a) :
    (a ^ 2 ≤ p ^ 2 + q ^ 2 → r ≤ p / a) ∧ (p ^ 2 + q ^ 2 ≤ a ^ 2 → q / a ≤ s) := by
  have k := pow_le_pow_left₀ (mul_nonneg hq hr) h 2
  rw [le_div_iff₀ ha, div_le_iff₀ ha]
  constructor <;> intro l
  · exact le_of_sq_le_sq (by linear_combination r ^ 2 * l + k + p ^ 2 * e) hp
  · exact le_of_sq_le_sq (by linear_combination s ^ 2 * l + k - q ^ 2 * e) (mul_nonneg hs ha.le)
theorem len_le {u : ℕ × ℕ} (hu : 0 < u.1 + u.2) :
    (0 : ℝ) < (len u).1 ∧ (0 : ℝ) < (len u).2 ∧ ((len u).1 : ℝ) ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 ∧ (u.1 ^ 2 + u.2 ^ 2 : ℝ) ≤ (len u).2 ^ 2 := by
  have h : (0 : ℝ) < Nat.sqrt (10 ^ 16 * (u.1 ^ 2 + u.2 ^ 2)) := by
    exact_mod_cast Nat.sqrt_pos.2 (Nat.mul_pos (by norm_num) (by by_contra! h; simp at h; omega))
  have l : (Nat.sqrt (10 ^ 16 * (u.1 ^ 2 + u.2 ^ 2)) : ℝ) ^ 2 ≤ 10 ^ 16 * (u.1 ^ 2 + u.2 ^ 2) := by exact_mod_cast Nat.sqrt_le' _
  have r : (10 ^ 16 * (u.1 ^ 2 + u.2 ^ 2) : ℝ) ≤ (Nat.sqrt (10 ^ 16 * (u.1 ^ 2 + u.2 ^ 2)) + 1) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' _).le
  simp only [len]; generalize Nat.sqrt _ = r at *; push_cast; rw [div_pow, div_pow]
  exact ⟨by positivity, by positivity, by linarith, by linarith⟩
theorem Piece.has_ball {p : Piece} (hp : 0 < p.lo.1 + p.lo.2 ∧ 0 < p.hi.1 + p.hi.2) {s s' : ℚ} {S : ℝ} (hS : S ∈ Icc (s : ℝ) s') {x : ℝ × ℝ} {θ : ℝ}
    (hx : Hull p.corners (scale x)) (hθ : OnArc p.lo p.hi θ) :
    ∃ φ, (∀ z, square z θ = square z φ) ∧ In (x + (S / 2, S / 2)) (p.ball s s').1 ∧ In (dir φ) (p.ball s s').2 := by
  obtain ⟨φ, e, h, t1, t2⟩ := hθ
  obtain ⟨c0, s0, p0⟩ := quadrant h
  have most (a b : ℤ) : (a * x.1 + b * x.2 : ℝ) ≤ p.most a b / 500000 := by
    have := hx a b (p.most a b) fun v hv => by exact_mod_cast List.le_max_of_le' _ (List.mem_map_of_mem (f := fun v : ℤ × ℤ => a * v.1 + b * v.2) hv) le_rfl
    simp only [scale] at this; linarith
  have half : S / 2 ∈ ends (s / 2) (s' / 2) := mem_ends (by push_cast; constructor <;> linarith [hS.1, hS.2])
  have H : In (dir φ) (ends (p.hi.1 / (len p.hi).2) (p.lo.1 / (len p.lo).1), ends (p.lo.2 / (len p.lo).2) (p.hi.2 / (len p.hi).1)) := by
    obtain ⟨a, a', a1, a2⟩ := len_le hp.1; obtain ⟨b, b', b1, b2⟩ := len_le hp.2
    have k1 := (tilt_le (by simp only [dr]; exact_mod_cast hp.1) p0).1 t1; have k2 := (tilt_le p0 (by simp only [dr]; exact_mod_cast hp.2)).1 t2
    simp only [cross, dr, dir] at k1 k2
    have o := cos_sq_add_sin_sq φ; have o' := (add_comm ..).trans o
    refine ⟨mem_ends ⟨?_, ?_⟩, mem_ends ⟨?_, ?_⟩⟩ <;> push_cast
    · exact (later (Nat.cast_nonneg _) (Nat.cast_nonneg _) s0 c0 o' (by linarith) b').2 ((add_comm ..).trans_le b2)
    · exact (later (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 s0 o (by linarith) a).1 a1
    · exact (later (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 s0 o (by linarith) a').2 a2
    · exact (later (Nat.cast_nonneg _) (Nat.cast_nonneg _) s0 c0 o' (by linarith) b).1 (b1.trans_eq (add_comm ..))
  have hx : In (x + (S / 2, S / 2)) (p.ball s s').1 := by
    have l := most (-1) 0; have r := most 1 0; have d := most 0 (-1); have t := most 0 1
    refine ⟨mem_add (mem_ends ⟨?_, ?_⟩) half, mem_add (mem_ends ⟨?_, ?_⟩) half⟩ <;> push_cast at * <;> linarith
  by_cases c : 2 * p.lo.1 < p.lo.2
  · refine ⟨φ - π / 2, fun z => (e z).trans (congrFun (square_periodic.sub_eq φ) z).symm, hx, ?_⟩
    rw [show dir (φ - π / 2) = _root_.turn 3 (dir φ) by simp [dir, _root_.turn, cos_sub_pi_div_two, sin_sub_pi_div_two],
      show (p.ball s s').2 = _ from ite_eq_left c]; exact H.turn 3
  · exact ⟨φ, e, hx, (show (p.ball s s').2 = _ from ite_eq_right c) ▸ H⟩

/-- **From places to a table**, for the squares in the places `cell i`: their angles are chosen again, but the squares are the same. -/
theorem Placed.table {Q : ℕ → Place} {g n m : ℕ} {f : ℕ → Fin n} {z : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} {S : ℝ} (H : Placed Q g f z θ)
    (hz : IsPacking S (fun i => z i + (S / 2, S / 2)) θ) (hf : ∀ c < maxPlaces, g.testBit c → ∀ c' < maxPlaces, g.testBit c' → f c = f c' → c = c')
    {cell : Fin m → ℕ} (hc : ∀ i, cell i < maxPlaces ∧ g.testBit (cell i)) (inj : cell.Injective)
    (h : ∀ i, ∀ p ∈ Q (cell i), 0 < p.lo.1 + p.lo.2 ∧ 0 < p.hi.1 + p.hi.2) {s s' : ℚ} (hS : S ∈ Icc (s : ℝ) s') :
    ∃ φ, IsPacking S (fun i => z (f (cell i)) + (S / 2, S / 2)) φ ∧
      ∀ i, ∃ e ∈ (Q (cell i)).map (Piece.ball s s'), In (z (f (cell i)) + (S / 2, S / 2)) e.1 ∧ In (dir (φ i)) e.2 := by
  choose p hp hx hθ using fun i => H _ (hc i).1 (hc i).2
  choose φ h1 h2 using fun i => (p i).has_ball (h i _ (hp i)) hS (hx i) (hθ i)
  refine ⟨φ, ⟨fun i => h1 i _ ▸ hz.1 _, fun i j hij => ?_⟩, fun i => ⟨_, List.mem_map_of_mem (hp i), h2 i⟩⟩
  rw [← h1 i, ← h1 j]; exact hz.2 _ _ fun e => hij (inj (hf _ (hc i).1 (hc i).2 _ (hc j).1 (hc j).2 e))
