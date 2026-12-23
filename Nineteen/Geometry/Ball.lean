import Nineteen.Geometry.Separation

/-! Ball arithmetic: real numbers, points and directions enclosed by rational midpoints and radii, with which the kernel
can compute. -/
open Real
open Set (Icc)

/-- The real numbers `x` with `|x - m| ≤ r`. -/
structure Ball where
  m : ℚ
  r : ℚ

namespace Ball
instance : Membership ℝ Ball := ⟨fun I x => dist x I.m ≤ I.r⟩
instance : Coe ℚ Ball := ⟨fun q => ⟨q, 0⟩⟩
instance : Neg Ball := ⟨fun I => ⟨-I.m, I.r⟩⟩
instance : Add Ball := ⟨fun I J => ⟨I.m + J.m, I.r + J.r⟩⟩
instance : Sub Ball := ⟨fun I J => ⟨I.m - J.m, I.r + J.r⟩⟩
instance : Mul Ball := ⟨fun I J => ⟨I.m * J.m, |I.m| * J.r + I.r * (|J.m| + J.r)⟩⟩
def ends (a b : ℚ) : Ball := ⟨(a + b) / 2, (b - a) / 2⟩

variable {I J : Ball} {x y : ℝ}

theorem mem_ends {a b : ℚ} (h : x ∈ Icc (a : ℝ) b) : x ∈ ends a b := by
  change |x - ((a + b) / 2 : ℚ)| ≤ ((b - a) / 2 : ℚ)
  push_cast; rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem mem_rat (q : ℚ) : (q : ℝ) ∈ (q : Ball) := by change |_ - _| ≤ ((0 : ℚ) : ℝ); simp
theorem mem_one : (1 : ℝ) ∈ ((1 : ℚ) : Ball) := by simpa using mem_rat 1
theorem mem_num (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℝ) ∈ ((OfNat.ofNat n : ℚ) : Ball) := by
  simpa using mem_rat (OfNat.ofNat n)
theorem mem_neg (hx : x ∈ I) : -x ∈ -I := by exact_mod_cast ((dist_neg_neg x I.m).trans_le hx :)
theorem mem_add (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ I + J := by exact_mod_cast (dist_add_add_le_of_le hx hy :)
theorem mem_sub (hx : x ∈ I) (hy : y ∈ J) : x - y ∈ I - J := by exact_mod_cast (dist_sub_sub_le_of_le hx hy :)

theorem mem_mul (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ I * J := by
  have hx : |x - I.m| ≤ I.r := hx
  have hy : |y - J.m| ≤ J.r := hy
  have h : |y| ≤ |(J.m : ℝ)| + J.r := by linarith [abs_sub_abs_le_abs_sub y J.m]
  have hr := (abs_nonneg _).trans hx
  have : |I.m * (y - J.m) + (x - I.m) * y| ≤ |(I.m : ℝ)| * J.r + I.r * (|(J.m : ℝ)| + J.r) :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
  rw [show I.m * (y - J.m) + (x - I.m) * y = x * y - I.m * J.m by ring] at this
  exact_mod_cast this

/-- Reading off a sign. -/
theorem pos (hx : x ∈ I) (h : I.r < I.m := by decide +kernel) : 0 < x := by
  have h : (I.r : ℝ) < I.m := by exact_mod_cast h
  linarith [(abs_le.1 (show |x - I.m| ≤ I.r from hx)).1]

/-- Reading off bounds. -/
theorem bounds (hx : x ∈ I) (a b : ℚ) (h : a ≤ I.m - I.r ∧ I.m + I.r ≤ b := by decide +kernel) :
    x ∈ Icc (a : ℝ) b := by
  have h1 : (a : ℝ) ≤ I.m - I.r := by exact_mod_cast h.1
  have h2 : (I.m + I.r : ℝ) ≤ b := by exact_mod_cast h.2
  have h3 := abs_le.1 (show |x - I.m| ≤ I.r from hx)
  constructor <;> linarith [h3.1, h3.2]
end Ball
open Ball

/-! ### Points -/

/-- From `p` a distance `a` along `u` and `b` along the normal on its left. -/
def go {R : Type*} [Add R] [Sub R] [Mul R] (p u : R × R) (a b : R) : R × R :=
  (p.1 + a * u.1 - b * u.2, p.2 + a * u.2 + b * u.1)

def In (p : ℝ × ℝ) (P : Ball × Ball) : Prop := p.1 ∈ P.1 ∧ p.2 ∈ P.2
section
variable {p q : ℝ × ℝ} {P Q : Ball × Ball}

theorem In.mk {x y : ℝ} {X Y : Ball} (hx : x ∈ X) (hy : y ∈ Y) : In (x, y) (X, Y) := ⟨hx, hy⟩
theorem In.sub (hp : In p P) (hq : In q Q) : In (p - q) (P - Q) := ⟨mem_sub hp.1 hq.1, mem_sub hp.2 hq.2⟩
theorem In.dot (hp : In p P) (hq : In q Q) : dot p q ∈ dot P Q := mem_add (mem_mul hp.1 hq.1) (mem_mul hp.2 hq.2)
theorem In.cross (hp : In p P) (hq : In q Q) : cross p q ∈ cross P Q :=
  mem_sub (mem_mul hp.1 hq.2) (mem_mul hp.2 hq.1)
theorem In.turn (h : In p P) : ∀ k, In (turn k p) (turn k P)
  | 0 => h
  | 1 => ⟨mem_neg h.2, h.1⟩
  | 2 => ⟨mem_neg h.1, mem_neg h.2⟩
  | 3 => ⟨h.2, mem_neg h.1⟩
theorem In.go (hp : In p P) (hq : In q Q) {a b A B} (ha : a ∈ A) (hb : b ∈ B) : In (go p q a b) (go P Q A B) :=
  ⟨mem_sub (mem_add hp.1 (mem_mul ha hq.1)) (mem_mul hb hq.2),
    mem_add (mem_add hp.2 (mem_mul ha hq.2)) (mem_mul hb hq.1)⟩
end

/-- A table with an enclosure of the centre and one of the direction of every square. -/
abbrev Rough (n : ℕ) := Fin n → (Ball × Ball) × (Ball × Ball)
def Fits {n : ℕ} (T : Rough n) (z : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  ∀ i, In (z i) (T i).1 ∧ In (dir (θ i)) (T i).2

/-- The points of `P` lie beyond none of the sides of square `j`, except perhaps the one opposite to its normal `k`. -/
def Clear {n : ℕ} (T : Rough n) (P : Ball × Ball) (j : Fin n) (k : Fin 4) : Prop :=
  ∀ l, l = k ∨ let I := dot (turn l (T j).2) ((T j).1 - P); I.m + I.r < 1 / 2
instance {n : ℕ} (T : Rough n) (P j k) : Decidable (Clear T P j k) := inferInstanceAs (Decidable (∀ _, _))
