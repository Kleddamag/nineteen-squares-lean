import Nineteen.LastStep.Contacts

/-! Fifteen squares of the best packing of nineteen already need its side `3 + 4 √2 / 3`, without any case distinction.

`A` stands in the upper left corner, `B` beside it and `B'` below it, `F` in the upper right and `F'` in the lower left corner. They press the turned squares
`C`, `C'`, `E`, `E'`; `D` lies behind `C` and `E`, and `D'` behind `C'` and `E'`. If the side is too small, the lowest corner of `D` lies below the height 2, and the right
corner of `D'` less than 2 from the right wall (`pinch`). But neither lies inside the 2 × 2 square in the lower right corner, where `P Q U V` stand (`corner`).
So the one lies left of this square and the other above it, and `D` and `D'` overlap.

The contacts `A B C D` and `F E D` are those of the chains P and Q in section 6.2 of Strydom's proof (github.com/migaelstrydom/s19-square-packing, v1.1). -/
open Real Ball
open Set (Icc)

namespace Fifteen
/-! ### Numbers -/

/-- A square turned by `c, s` ends 3 / 2 behind two points of a line with the distance `L`, seen from each along one of its normals, and its far corner is at most
`L` from this line. Its centre is `x` from the first point along the line and `y` from the line. -/
def Squeezed (L x y c s : ℝ) : Prop :=
  c ^ 2 + s ^ 2 = 1 ∧ 0 < c ∧ 0 < s ∧ 3 / 2 ≤ s * x + c * y ∧ 3 / 2 ≤ c * (L - x) + s * y ∧ y + (c + s) / 2 ≤ L
/-- Then `4 w / (1 + w ^ 2) ≤ L` for `w = c + s`, and this is smallest for `w = √2`. -/
theorem pinch {L x y c s : ℝ} (h : Squeezed L x y c s) : 4 * √2 / 3 ≤ L := by
  obtain ⟨e, hc, hs, h1, h2, h⟩ := h
  have r := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have cs := mul_pos hc hs
  have w1 : 1 ≤ c + s := by nlinarith only [e, cs, hc, hs]
  have w2 : c + s ≤ √2 := le_sqrt_of_sq_le (by linarith only [e, sq_nonneg (c - s)])
  have key : 2 * (c + s) ≤ L * (1 + c * s) := by linear_combination c * h1 + s * h2 + h + y * e
  have t := mul_nonneg (sub_nonneg.2 w2) (by nlinarith only [w1, w2] : 0 ≤ √2 * (c + s) - 1)
  exact le_of_mul_le_mul_right (by linear_combination key + 2 / 3 * t + 2 / 3 * (c + s) * r - 2 * √2 / 3 * e) (by linarith only [cs] : 0 < 1 + c * s)

/-- the direction of a square that is almost upright -/
def Flat (c s : ℝ) : Prop := c ^ 2 + s ^ 2 = 1 ∧ 0 < c ∧ |s| ≤ 0.18 ∧ 0 ≤ 1 - c ∧ 1 - c ≤ 0.092 * |s|
theorem Flat.neg {c s : ℝ} (h : Flat c s) : Flat c (-s) := by simpa [Flat] using h

/-- A square presses a turned one with its corner at least as if it stood upright, if it is a bit away from there in both directions. -/
theorem pressed {a b c s u v X : ℝ} (h : Flat a b) (hc : 0.4 ≤ c) (hs : 0.4 ≤ s) (o : c ^ 2 + s ^ 2 = 1) (hu : 0.25 * |b| - 1 / 2 ≤ u)
    (hv : 0.25 * |b| - 1 / 2 ≤ v) (H : width (a, b) (c, s) ≤ X) : 1 / 2 ≤ X + (c * u + s * v) := by
  obtain ⟨-, -, -, -, d⟩ := h
  have k := mul_nonneg (abs_nonneg b) (by nlinarith only [hc, hs, o] : 0 ≤ 1.408 * c - 0.592 * s)
  have k' := mul_nonneg (abs_nonneg b) (by nlinarith only [hc, hs, o] : 0 ≤ 1.408 * s - 0.592 * c)
  have x := mul_nonneg (by linarith : 0 ≤ c) (sub_nonneg.2 hu); have y := mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.2 hv)
  have z := mul_nonneg (by linarith : 0 ≤ c + s) (sub_nonneg.2 d)
  simp only [width, dot, cross] at H
  rcases abs_choice b with e | e <;> rw [e] at k k' x y z <;> linarith [le_abs_self (a * c + b * s), le_abs_self (a * s - b * c)]

/-- Between a wall and a point there are two squares, the first at the distance `x` from the wall, the second `B` behind it and the point `A` behind the second.
The point lies `u` and `v` above their centres, beyond the side of the second. -/
theorem column {c₁ s₁ c₂ s₂ x A B u v : ℝ} (h₁ : Flat c₁ s₁) (h₂ : Flat c₂ s₂) (hx : (c₁ + |s₁|) / 2 ≤ x) (hu : 0 ≤ u ∧ u ≤ 1 / 2)
    (hv : 0 ≤ v ∧ v ≤ 1 / 2 - 0.06 * |s₂|) (hA : 1 / 2 ≤ c₂ * A - s₂ * v)
    (H : width (c₁, s₁) (c₂, s₂) ≤ c₁ * B + s₁ * (v - u) ∨ width (c₁, s₁) (c₂, s₂) ≤ c₂ * B + s₂ * (v - u)) : 2 ≤ x + B + A := by
  obtain ⟨o₁, c₁0, m₁, d₁, e₁⟩ := h₁
  obtain ⟨o₂, c₂0, m₂, d₂, e₂⟩ := h₂
  have p₁ := abs_nonneg s₁; have p₂ := abs_nonneg s₂; have p := mul_pos c₁0 c₂0
  simp only [width, dot, cross] at H
  have g := le_abs_self (c₁ * c₂ + s₁ * s₂); have t := sub_nonneg.2 (le_abs_self (c₁ * s₂ - s₁ * c₂))
  have t' := neg_le_iff_add_nonneg.1 (neg_abs_le (c₁ * s₂ - s₁ * c₂))
  generalize |c₁ * s₂ - s₁ * c₂| = w at *
  by_contra! N
  rcases H with H | H
  · have E : c₁ * |s₁| + (w + (c₁ * s₂ - s₁ * c₂)) / 2 + s₁ * s₂ + 2 * s₁ * u < 0 := by
      by_contra! E
      linarith only [mul_nonneg c₂0.le E, mul_nonneg t (by linarith : 0 ≤ c₂ - 2 * v), mul_nonneg hv.1 t', mul_pos p (sub_pos.2 N),
        mul_nonneg p.le (sub_nonneg.2 hx), mul_nonneg c₁0.le (sub_nonneg.2 hA), mul_nonneg c₂0.le (sub_nonneg.2 H),
        mul_nonneg c₂0.le (sub_nonneg.2 g), mul_nonneg c₂0.le (sq_nonneg (1 - c₁)), mul_nonneg c₁0.le (sq_nonneg (1 - c₂))]
    rcases abs_cases s₁ with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] at p₁ m₁ e₁ E
    · linarith only [E, t', mul_nonneg p₁ hu.1, mul_nonneg p₁ (by linarith only [(abs_le.1 m₂).1, e₁, m₁] : 0 ≤ c₁ + s₂)]
    · linarith only [mul_pos c₁0 (neg_pos.2 E), mul_nonneg p₁ t, mul_nonneg (by linarith only [e₁, m₁] : 0 ≤ c₁ + s₁) t',
        mul_nonneg c₁0.le (mul_nonneg p₁ (sub_nonneg.2 hu.2)), mul_nonneg p₁ (by nlinarith only [e₁, e₂, m₁, m₂, p₁, p₂, c₁0, d₁] : 0 ≤ -s₁ * c₂ - c₁ * (1 - c₁))]
  · have E : c₂ * |s₁| + w + s₁ * s₂ + 2 * s₂ * u + 2 * (1 - c₂) - 2 * c₂ * (1 - c₁) < 0 := by
      linarith only [mul_pos c₂0 (sub_pos.2 N), mul_nonneg c₂0.le (sub_nonneg.2 hx), hA, H, g]
    have z := mul_nonneg c₂0.le (by nlinarith only [o₁, d₁, e₁, m₁, sq_abs s₁, p₁] : 0 ≤ 1.02 * s₁ ^ 2 - 2 * (1 - c₁))
    have y := mul_nonneg c₂0.le (sub_nonneg.2 e₁); have y' := mul_nonneg p₂ (sub_nonneg.2 e₁); have q := mul_nonneg p₁ p₂
    have n := mul_nonneg p₁ (by linarith : 0 ≤ c₂ - 0.98); have n' := mul_nonneg p₁ (sub_nonneg.2 m₂)
    have a := mul_nonneg p₂ hu.1; have a' := mul_nonneg p₂ (sub_nonneg.2 hu.2)
    rcases abs_cases s₁ with ⟨k, -⟩ | ⟨k, -⟩ <;> rcases abs_cases s₂ with ⟨l, -⟩ | ⟨l, -⟩ <;> rw [k] at E y y' q n n' p₁ m₁ <;>
      rw [l] at y' q n' a a' <;> try linarith only [E, t, t', y, y', q, n, n', a, a', p₁, d₂]
    linarith only [E, a', y', z, mul_nonneg p₁ t, mul_nonneg (sub_nonneg.2 m₁) t', t', mul_nonneg q d₁, o₂, sq_nonneg (1 - c₂),
      sq_nonneg (s₂ - 0.15 * s₁), mul_nonneg p₁ n, sq_nonneg s₁]

/-! ### Pairs of squares -/

theorem width_neg (a b c d : ℝ) : width (a, -b) (c, -d) = width (a, b) (c, d) := by
  simp only [width, dot, cross]; rw [← abs_neg (_ - _)]; ring_nf

/-- Where a square may be: its centre and its direction. -/
abbrev Piece := (Ball × Ball) × (Ball × Ball)
def hi (I : Ball) : ℚ := I.m + I.r
def lo (I : Ball) : ℚ := I.m - I.r

theorem le_hi {x : ℝ} {I : Ball} (h : x ∈ I) {q : ℚ} (t : hi I ≤ q) : x ≤ q := (bounds h (I.m - I.r) q ⟨le_rfl, t⟩).2
theorem lo_le {x : ℝ} {I : Ball} (h : x ∈ I) {q : ℚ} (t : q ≤ lo I) : q ≤ x := (bounds h q (I.m + I.r) ⟨t, le_rfl⟩).1
theorem le_of_hi {x y : ℝ} {I J : Ball} (hx : x ∈ I) (hy : y ∈ J) (h : hi I ≤ lo J) : x ≤ y := (le_hi hx h).trans (lo_le hy le_rfl)
theorem abs_ge {x : ℝ} {I : Ball} (h : x ∈ I) : |(I.m : ℝ)| - I.r ≤ |x| := by
  linarith [abs_sub_abs_le_abs_sub (I.m : ℝ) x, abs_sub_comm (I.m : ℝ) x, show |x - I.m| ≤ I.r from h]

/-- an almost upright square -/
abbrev Up (e : Piece) : Prop := e.2.1.r < e.2.1.m ∧ |e.2.2.m| + e.2.2.r ≤ 0.18
theorem Up.flat {θ : ℝ} {e : Piece} (h : Up e) (hd : In (dir θ) e.2) : Flat (cos θ) (sin θ) := by
  have c : 0 < cos θ := pos hd.1 h.1
  have m : |sin θ| ≤ 0.18 := (mem_abs hd.2).trans (by have := (Rat.cast_le (K := ℝ)).2 h.2; push_cast at this; exact this)
  have o := cos_sq_add_sin_sq θ
  exact ⟨o, c, m, sub_nonneg.2 (cos_le_one θ), by nlinarith only [sq_abs (sin θ), o, c, m, abs_nonneg (sin θ), cos_le_one θ]⟩

/-- the least distance of the centres of two squares, if a side of one of them separates them -/
def wide (e f : Piece) : ℚ := let d := dot e.2 f.2; let x := cross e.2 f.2; (1 + (|d.m| - d.r) + (|x.m| - x.r)) / 2
/-- Only the side `k` of `f`, or of `e` too if `both`, can separate a square in `f` from one in `e`: beyond all others the centres would be too close. -/
abbrev Apart (k : Fin 4) (both : Bool) (e f : Piece) : Prop := ∀ l, (l = k ∨ hi (dot (turn l f.2) (f.1 - e.1)) < wide e f) ∧
  (l = k ∧ both = true ∨ hi (dot (turn l e.2) (f.1 - e.1)) < wide e f)

theorem apart {x y : ℝ × ℝ} {α β : ℝ} {e f : Piece} {k b} (h : Disjoint (interior (square x α)) (interior (square y β)))
    (hx : In x e.1 ∧ In (dir α) e.2) (hy : In y f.1 ∧ In (dir β) f.2) (H : Apart k b e f) :
    width (dir α) (dir β) ≤ dot (turn k (dir β)) (y - x) ∨ b = true ∧ width (dir α) (dir β) ≤ dot (turn k (dir α)) (y - x) := by
  have w : (wide e f : ℝ) ≤ width (dir α) (dir β) := by
    rw [width, wide]; push_cast; linarith [abs_ge (hx.2.dot hy.2), abs_ge (hx.2.cross hy.2)]
  have far {g : ℝ × ℝ} {G} (hg : In g G) {l} (o : hi (dot (turn l G) (f.1 - e.1)) < wide e f) : ¬ width (dir α) (dir β) ≤ dot (turn l g) (y - x) :=
    not_le.2 (((le_hi ((hg.turn l).dot (hy.1.sub hx.1)) le_rfl).trans_lt ((Rat.cast_lt (K := ℝ)).2 o)).trans_le w)
  obtain ⟨l, q | q⟩ := separation h
  · exact (H l).2.elim (fun o => .inr ⟨o.2, o.1 ▸ q⟩) fun o => absurd q (far hx.2 o)
  · exact (H l).1.elim (fun o => .inl (o ▸ q)) fun o => absurd q (far hy.2 o)

/-! ### Points -/

/-- The sides that have to be looked at: from just below `3 + 4 √2 / 3` to just above. -/
def side : Ball := ends 4.8856 4.88562
abbrev one : Ball := (1 : ℚ)

/-- A point in `Q` that lies before the side `k` of `e` lies in the square `e`, and beyond no other side of `f` than `k`. -/
abbrev Beyond (k : Fin 4) (Q : Ball × Ball) (e f : Piece) : Prop := Clear (fun _ : Fin 1 => e) Q 0 (k + 2) ∧ Clear (fun _ : Fin 1 => f) Q 0 k
/-- `f` comes behind `e`, seen from a point in `K`: the way of 1 from there along the normal of `f` ends in `e`. -/
abbrev Behind (k : Fin 4) (K : Ball × Ball) (e f : Piece) : Prop := Beyond k (go K (turn k f.2) one (0 : ℚ)) e f

/-- the point at the distance `o` from the wall behind `p`, seen in the direction `k`, and level with `p` -/
def front {R : Type*} [Sub R] (s o : R) (p : R × R) : Fin 4 → R × R | 0 => (o, p.2) | 1 => (p.1, o) | 2 => (s - o, p.2) | 3 => (p.1, s - o)
theorem _root_.In.front {S : ℝ} {p : ℝ × ℝ} {P : Ball × Ball} (hS : S ∈ side) (h : In p P) : ∀ k, In (front S 1 p k) (front side one P k)
  | 0 => ⟨mem_one, h.2⟩ | 1 => ⟨h.1, mem_one⟩ | 2 => ⟨mem_sub hS mem_one, h.2⟩ | 3 => ⟨h.1, mem_sub hS mem_one⟩
/-- the distance from this wall -/
def far (S : ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ | 0 => p.1 | 1 => p.2 | 2 => S - p.1 | 3 => S - p.2
theorem far_wall {S : ℝ} {z : ℝ × ℝ} {θ : ℝ} (h : square z θ ⊆ Icc 0 S ×ˢ Icc 0 S) (hc : 0 < cos θ) (k) : (cos θ + |sin θ|) / 2 ≤ far S z k := by
  have w := wall h
  rw [abs_of_pos hc] at w
  fin_cases k <;> simp only [far] <;> linarith [w.1.1, w.1.2, w.2.1, w.2.2]
/-- `f` comes second behind the wall, after `e`, seen in the direction `k`, and a bit further if it is turned. -/
abbrev Second (r : ℚ) (k : Fin 4) (e f : Piece) : Prop :=
  let Q := front side one (f.1 + (ends (-r) r, ends (-r) r)) k; let l := (turn (-k) (e.1 - Q)).2
  (e.2.1.r < e.2.1.m ∧ Up f ∧ |l.m| + l.r ≤ lo e.2.1 / 2) ∧ Beyond k Q e f

abbrev A : Fin 15 := 0  abbrev B : Fin 15 := 1  abbrev C : Fin 15 := 2  abbrev D : Fin 15 := 3  abbrev E : Fin 15 := 4
abbrev F : Fin 15 := 5  abbrev P : Fin 15 := 6  abbrev Q : Fin 15 := 7  abbrev U : Fin 15 := 8  abbrev V : Fin 15 := 9
abbrev B' : Fin 15 := 10  abbrev C' : Fin 15 := 11  abbrev D' : Fin 15 := 12  abbrev E' : Fin 15 := 13  abbrev F' : Fin 15 := 14

/-- `f` is turned and lies on a corner of `e`. -/
abbrev Presses (k : Fin 4) (e f : Piece) : Prop := (Up e ∧ Apart k false e f) ∧ 0.4 ≤ lo f.2.1 ∧ 0.4 ≤ lo f.2.2

section
variable {S : ℝ} {z : Fin 15 → ℝ × ℝ} {θ : Fin 15 → ℝ} {W : Rough 15} (hp : IsPacking S z θ) (hW : Fits W z θ) (hS : S ∈ side)
include hp hW

theorem beyond {i j k q Q} (ne : i ≠ j) (hq : In q Q) (hi : dot (turn (k + 2) (dir (θ i))) (z i - q) ≤ 1 / 2) (h : Beyond k Q (W i) (W j)) :
    1 / 2 ≤ dot (turn k (dir (θ j))) (z j - q) := by
  refine out hW (fun hj => ?_) hq h.2
  have l (l) : dot (turn l (dir (θ i))) (z i - q) ≤ 1 / 2 :=
    (h.1 l).elim (fun e => e ▸ hi) fun c => by simpa using le_hi (((hW i).2.turn l).dot ((hW i).1.sub hq)) c.le
  have h0 := l 0; have h1 := l 1; have h2 := l 2; have h3 := l 3
  simp only [dot, turn, dir, Prod.fst_sub, Prod.snd_sub] at h0 h1 h2 h3
  have mem : q ∈ square (z i) (θ i) := ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  exact Set.disjoint_left.1 ((hp.2 i j ne).closure_left isOpen_interior) (subset_closure_interior _ _ mem) hj

include hS in
theorem second {i j r k} (h : Second r k (W i) (W j)) (ne : i ≠ j := by decide) (r0 : 0 ≤ r := by decide +kernel) : 3 / 2 + r * |sin (θ j)| ≤ far S (z j) k := by
  obtain ⟨⟨c, u, l⟩, h⟩ := h
  have r0 : (0 : ℝ) ≤ r := Rat.cast_nonneg.2 r0
  have c := pos (hW i).2.1 c; have c' := (u.flat (hW j).2).2.1
  have key (m : ℝ) (hm : |m| ≤ r) : 1 / 2 ≤ dot (turn k (dir (θ j))) (z j - front S 1 (z j + (m, m)) k) := by
    have hm : m ∈ ends (-r) r := mem_ends (by push_cast; exact abs_le.1 hm)
    have hq := In.front hS (⟨mem_add (hW j).1.1 hm, mem_add (hW j).1.2 hm⟩ : In (z j + (m, m)) ((W j).1 + (ends (-r) r, ends (-r) r))) k
    refine beyond hp hW ne hq ?_ h
    have l := (Rat.cast_le (K := ℝ)).2 l
    push_cast at l
    have v := ((mem_abs (((hW i).1.sub hq).turn (-k)).2).trans l).trans (div_le_div_of_nonneg_right (lo_le (hW i).2.1 le_rfl) two_pos.le)
    have v := (neg_le_abs _).trans ((abs_mul (sin (θ i)) _).trans_le (mul_le_mul_of_nonneg_left v (abs_nonneg _)))
    have w := mul_le_mul_of_nonneg_left (far_wall (hp.1 i) c k) c.le
    have n : (-1 : Fin 4) = 3 ∧ (-2 : Fin 4) = 2 ∧ (-3 : Fin 4) = 1 := by decide
    fin_cases k <;> simp [far, front, dot, turn, dir, n] at v w ⊢ <;> nlinarith only [v, w, sq_nonneg (1 - cos (θ i))]
  have t : 1 / 2 + r * |sin (θ j)| ≤ cos (θ j) * (far S (z j) k - 1) := by
    have a := key r (abs_of_nonneg r0).le; have b := key (-r) ((abs_neg _).trans (abs_of_nonneg r0)).le
    fin_cases k <;> simp [far, front, dot, turn, dir] at a b ⊢ <;> rcases abs_choice (sin (θ j)) with s | s <;> rw [s] <;> linarith
  by_contra! N
  nlinarith only [t, mul_pos c' (sub_pos.2 N), mul_nonneg (sub_nonneg.2 (cos_le_one (θ j))) (by positivity : 0 ≤ 1 / 2 + r * |sin (θ j)|)]

/-- *Chain:* `i` is almost upright and as far from the walls as the upright square with the corner `p`, or a bit further if it is turned; `j` lies on it, and `l`
behind `j`. Then the centre of `l` is at least 3 / 2 behind `p`, along its own normal. -/
theorem chain {i j l k p P} (hP : In p P) (h : Presses k (W i) (W j)) (h' : Behind k P (W j) (W l)) (ne : i ≠ j := by decide) (ne' : j ≠ l := by decide)
    (hu : 0.25 * |sin (θ i)| - 1 / 2 ≤ dot (turn k (1, 0)) (z i - p) := by simp [dot, turn]; linarith)
    (hv : 0.25 * |sin (θ i)| - 1 / 2 ≤ dot (turn k (0, 1)) (z i - p) := by simp [dot, turn]; linarith) :
    3 / 2 ≤ dot (turn k (dir (θ l))) (z l - p) := by
  obtain ⟨⟨u, a⟩, c, s⟩ := h
  have a := pressed (u.flat (hW i).2) (by simpa [dir] using lo_le (hW j).2.1 c) (by simpa [dir] using lo_le (hW j).2.2 s) (cos_sq_add_sin_sq _) hu hv
    ((apart (hp.2 i j ne) (hW i) (hW j) a).resolve_right (by simp))
  have c := cos_sub (θ j) (θ l) ▸ cos_le_one (θ j - θ l)
  have h := beyond hp hW ne' (hP.go ((hW l).2.turn k) mem_one (mem_rat 0)) (by fin_cases k <;> simp [dot, turn, dir, go] at a ⊢ <;> linarith) h'
  fin_cases k <;> simp [dot, turn, dir, go] at h ⊢ <;> linarith [cos_sq_add_sin_sq (θ l)]

/-- A point in `K`, seen from the squares `U`, `V`, `Q`: it is left of and above their centres, and only beyond the left or the upper side of `V`. -/
abbrev Corner (K : Ball × Ball) (u v q : Piece) : Prop := (∀ l : Fin 4, l = 0 ∨ l = 3 ∨ hi (dot (turn l v.2) (v.1 - K)) < 1 / 2) ∧
  (hi K.1 ≤ lo v.1.1 ∧ hi K.1 ≤ lo q.1.1) ∧ hi v.1.2 ≤ lo K.2 ∧ hi u.1.2 ≤ lo K.2

/-- `P Q U V` fill the lower right corner. -/
abbrev Block (p q u v : Piece) : Prop := (Second 0.06 1 p u ∧ Second 0.06 2 p q) ∧ (Second 0.06 2 u v ∧ Apart 2 true u v) ∧ Second 0.06 1 q v ∧ Apart 1 true q v

include hS in
/-- *Corner:* a point outside of `V` is not inside the 2 × 2 square in the lower right corner, where `P Q U V` stand. -/
theorem corner (h : Block (W P) (W Q) (W U) (W V)) {d} {a b : ℚ} (c : Corner (go (W d).1 (W d).2 a b) (W U) (W V) (W Q)) (ne : d ≠ V := by decide)
    (ha : |(a : ℝ)| ≤ 1 / 2 := by norm_num) (hb : |(b : ℝ)| ≤ 1 / 2 := by norm_num) : 2 ≤ (go (z d) (dir (θ d)) a b).2 ∨ (go (z d) (dir (θ d)) a b).1 ≤ S - 2 := by
  have hK := (hW d).1.go (hW d).2 (mem_rat a) (mem_rat b)
  have hV := Set.disjoint_left.1 ((hp.2 d V ne).closure_left isOpen_interior) (subset_closure_interior _ _ (go_mem ha hb))
  generalize go (z d) (dir (θ d)) a b = p at *
  obtain ⟨⟨pu, pq⟩, ⟨uv, aU⟩, qv, aQ⟩ := h
  obtain ⟨cV, ⟨x1, x2⟩, y1, y2⟩ := c
  have fU := pu.1.2.1.flat (hW U).2; have fQ := pq.1.2.1.flat (hW Q).2; have fV := uv.1.2.1.flat (hW V).2
  have yU := second hp hW hS pu; have xQ := second hp hW hS pq; have xV := second hp hW hS uv; have yV := second hp hW hS qv
  push_cast at yU xQ xV yV
  have aU := apart (hp.2 U V (by decide)) (hW U) (hW V) aU; have aQ := apart (hp.2 Q V (by decide)) (hW Q) (hW V) aQ
  have wU := far_wall (hp.1 U) fU.2.1 2; have wQ := far_wall (hp.1 Q) fQ.2.1 1
  have x1 := le_of_hi hK.1 (hW V).1.1 x1; have x2 := le_of_hi hK.1 (hW Q).1.1 x2
  have y1 := le_of_hi (hW V).1.2 hK.2 y1; have y2 := le_of_hi (hW U).1.2 hK.2 y2
  by_contra! H
  refine hV (inside fun l => ?_)
  by_contra! o
  have hv := abs_nonneg (sin (θ V)); have hu := abs_nonneg (sin (θ U)); have hq := abs_nonneg (sin (θ Q))
  simp only [far] at *
  obtain rfl | rfl | h := cV l
  · -- `p` lies left of `V`
    have := column (A := (z V).1 - p.1) (B := (z U).1 - (z V).1) (u := p.2 - (z U).2) (v := p.2 - (z V).2) fU fV wU
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by simp only [dot, turn, dir, Prod.fst_sub, Prod.snd_sub] at o; linarith)
      (aU.symm.imp (fun h => h.2.trans (le_of_eq (by simp [dot, turn, dir]; ring))) fun h => h.trans (le_of_eq (by simp [dot, turn, dir]; ring)))
    linarith
  · -- `p` lies above `V`
    have := column (A := p.2 - (z V).2) (B := (z V).2 - (z Q).2) (u := (z Q).1 - p.1) (v := (z V).1 - p.1) fQ.neg fV.neg (by simpa using wQ)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by rw [abs_neg]; linarith⟩ (by simp only [dot, turn, dir, Prod.fst_sub, Prod.snd_sub] at o; linarith)
      (by rw [width_neg]; exact aQ.symm.imp (fun h => h.2.trans (le_of_eq (by simp [dot, turn, dir]; ring))) fun h => h.trans (le_of_eq (by simp [dot, turn, dir]; ring)))
    linarith
  · exact absurd ((le_hi (((hW V).2.turn l).dot ((hW V).1.sub hK)) le_rfl).trans_lt ((Rat.cast_lt (K := ℝ)).2 h)) (by push_cast; exact not_lt.2 o)
end

/-! ### The end -/

abbrev Pairs (T : Fin 15 → List Piece) (i j : Fin 15) (R : Piece → Piece → Prop) : Prop := ∀ e ∈ T i, ∀ f ∈ T j, R e f

/-- What has to be seen in a table with the possible places of the squares. -/
def Good (T : Fin 15 → List Piece) : Prop :=
  let two : Ball := (2 : ℚ); let I := side - one
  (Pairs T A B (Second 0.25 0) ∧ Pairs T B C (Presses 3) ∧ Pairs T C D (Behind 3 (two, I)) ∧ Pairs T F E (Presses 2) ∧ Pairs T E D (Behind 2 (I, I))) ∧
  (Pairs T A B' (Second 0.25 3) ∧ Pairs T B' C' (Presses 3) ∧ Pairs T C' D' (Behind 3 (one, side - two)) ∧ Pairs T F' E' (Presses 0) ∧ Pairs T E' D' (Behind 0 (one, one))) ∧
  Pairs T D' D (fun e f => Apart 0 true e f ∧ (e.2.1.r < e.2.1.m ∧ e.2.2.r < e.2.2.m) ∧ f.2.1.r < f.2.1.m ∧ f.2.2.r < f.2.2.m) ∧
  ∀ p ∈ T P, ∀ q ∈ T Q, ∀ u ∈ T U, ∀ v ∈ T V, Block p q u v ∧
    (∀ d ∈ T D, Corner (go d.1 d.2 (-1 / 2 : ℚ) (-1 / 2 : ℚ)) u v q) ∧ ∀ d ∈ T D', Corner (go d.1 d.2 (1 / 2 : ℚ) (-1 / 2 : ℚ)) u v q
set_option synthInstance.maxSize 1000 in
instance (T) : Decidable (Good T) := by unfold Good; infer_instance

/-- `D` is squeezed between `C`, `E` and the height 2, or `D'` between `C'`, `E'` and the distance 2 from the right wall. -/
theorem squeezed {T : Fin 15 → List Piece} (h : Good T) {S : ℝ} (hS : S ∈ side) {z : Fin 15 → ℝ × ℝ} {θ : Fin 15 → ℝ} (hp : IsPacking S z θ)
    (hT : ∀ i, ∃ e ∈ T i, In (z i) e.1 ∧ In (dir (θ i)) e.2) :
    Squeezed (S - 3) ((z D).1 - 2) (S - 1 - (z D).2) (cos (θ D)) (sin (θ D)) ∨
    Squeezed (S - 3) (S - 2 - (z D').2) ((z D').1 - 1) (sin (θ D')) (cos (θ D')) := by
  choose W hT hW using hT
  obtain ⟨⟨ab, bc, cd, fe, ed⟩, ⟨ab', bc', cd', fe', ed'⟩, dd, co⟩ := h
  have use {i j R} (h : Pairs T i j R) : R (W i) (W j) := h _ (hT i) _ (hT j)
  obtain ⟨bl, co, co'⟩ := co _ (hT P) _ (hT Q) _ (hT U) _ (hT V); have iS := mem_sub hS mem_one
  have wall {i j k} (h : Pairs T i j (Presses k)) (l) : 1 / 2 + 0.25 * |sin (θ i)| ≤ far S (z i) l := by
    have f := (use h).1.1.flat (hW i).2; linarith [far_wall (hp.1 i) f.2.1 l, f.2.2.2.2, abs_nonneg (sin (θ i))]
  have b := second hp hW hS (use ab); have b' := second hp hW hS (use ab')
  have w := wall bc 3; have w' := wall bc' 0; have v := wall fe 2; have v' := wall fe 3; have u := wall fe' 0; have u' := wall fe' 1
  simp only [far] at b b' w w' v v' u u'
  push_cast at b b'
  have cd : 3 / 2 ≤ dot (turn 3 (dir (θ D))) (z D - (2, S - 1)) := chain hp hW (.mk (mem_num 2) iS) (use bc) (use cd)
  have ed : 3 / 2 ≤ dot (turn 2 (dir (θ D))) (z D - (S - 1, S - 1)) := chain hp hW (.mk iS iS) (use fe) (use ed)
  have cd' : 3 / 2 ≤ dot (turn 3 (dir (θ D'))) (z D' - (1, S - 2)) := chain hp hW (.mk mem_one (mem_sub hS (mem_num 2))) (use bc') (use cd')
  have ed' : 3 / 2 ≤ dot (turn 0 (dir (θ D'))) (z D' - (1, 1)) := chain hp hW (.mk mem_one mem_one) (use fe') (use ed')
  obtain ⟨a, ⟨c0', s0'⟩, c0, s0⟩ := use dd
  have c0 : 0 < cos (θ D) := pos (hW D).2.1 c0; have s0 : 0 < sin (θ D) := pos (hW D).2.2 s0
  have c0' : 0 < cos (θ D') := pos (hW D').2.1 c0'; have s0' : 0 < sin (θ D') := pos (hW D').2.2 s0'
  have a := apart (hp.2 D' D (by decide)) (hW D') (hW D) a
  have q := cos_sq_add_sin_sq (θ D); have q' := cos_sq_add_sin_sq (θ D')
  have x := corner hp hW hS bl (co _ (hT D)); have x' := corner hp hW hS bl (co' _ (hT D'))
  simp only [width, dot, cross, turn, dir, go, Prod.fst_sub, Prod.snd_sub] at a cd ed cd' ed' x x'
  push_cast at x x'
  by_contra! N
  have y : (z D).2 - (cos (θ D) + sin (θ D)) / 2 < 2 := lt_of_not_ge fun y => N.1 ⟨q, c0, s0, by linarith only [cd], by linarith only [ed], by linarith only [y]⟩
  have y' : S - 2 < (z D').1 + (cos (θ D') + sin (θ D')) / 2 :=
    lt_of_not_ge fun y => N.2 ⟨sin_sq_add_cos_sq _, s0', c0', by linarith only [cd'], by linarith only [ed'], by linarith only [y]⟩
  replace x := x.resolve_left (by linarith only [y]); replace x' := x'.resolve_right (by linarith only [y'])
  -- now the lowest corner of `D` lies left of and below the right corner of `D'`, so no side of `D` or `D'` separates them
  have X := sub_pos.2 (x.trans_lt y'); have Y := sub_pos.2 (y.trans_le x')
  have g := le_abs_self (cos (θ D') * cos (θ D) + sin (θ D') * sin (θ D)); have g' := neg_abs_le (cos (θ D') * sin (θ D) - sin (θ D') * cos (θ D))
  rcases a with a | ⟨-, a⟩ <;> linarith only [a, g, g', q, q', mul_pos c0 X, mul_pos s0 Y, mul_pos c0' X, mul_pos s0' Y]

/-- **Fifteen squares are enough:** a packing with fifteen squares in the places of such a table has the side `3 + 4 √2 / 3` at least. -/
theorem last {T : Fin 15 → List Piece} (h : Good T) {S : ℝ} (hS : S ∈ side) {z : Fin 15 → ℝ × ℝ} {θ : Fin 15 → ℝ} (hp : IsPacking S z θ)
    (hT : ∀ i, ∃ e ∈ T i, In (z i) e.1 ∧ In (dir (θ i)) e.2) : 3 + 4 * √2 / 3 ≤ S := by
  rcases squeezed h hS hp hT with h | h <;> linarith [pinch h]
end Fifteen
