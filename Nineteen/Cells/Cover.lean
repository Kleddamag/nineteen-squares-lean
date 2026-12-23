import Nineteen.Geometry.Separation
import Mathlib.Data.Nat.Bitwise

/-! From impossible groups of cells to the packings that are left. The box is covered by `N` cells, and none of them holds
two of the `n` centres, so at most `N - n` cells are empty. A group is a set of cells, written as a number whose bit `c`
stands for the cell `c`. The finite test `covers` says that for any `N - n` cells some image of a group under the eight
symmetries of the box avoids them all; so one of the eight images of the packing has squares in all cells of that group. -/
open Real Set

/-! ### Moving a packing -/

/-- The eight symmetries of the box: the mirrors `(x, y) ↦ (y, x)` and `(x, y) ↦ (-x, y)` by turns, `k < 8` times. -/
def move : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | k + 1, p => if k % 2 = 0 then ((move k p).2, (move k p).1) else (-(move k p).1, (move k p).2)

namespace IsPacking
variable {n : ℕ} {S S' : ℝ} {z z' : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}

/-- If `φ` moves the box into the new box and each square to a new one, the new squares are a packing. -/
theorem map (h : IsPacking S (fun i => z i + (S / 2, S / 2)) θ) (φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (s : ℝ) (hb : Icc 0 S ×ˢ Icc 0 S ⊆ φ ⁻¹' Icc 0 S' ×ˢ Icc 0 S')
    (hs : ∀ i θ, φ ⁻¹' square (z' i + (S' / 2, S' / 2)) (s * θ) = square (z i + (S / 2, S / 2)) θ) :
    IsPacking S' (fun i => z' i + (S' / 2, S' / 2)) fun i => s * θ i := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [← φ.surjective.preimage_subset_preimage_iff, hs]; exact (h.1 i).trans hb
  · rw [← disjoint_preimage_iff φ.surjective, φ.preimage_interior, φ.preimage_interior, hs, hs]; exact h.2 i j hij

/-- A packing stays one in the middle of a larger box. -/
theorem widen (h : IsPacking S (fun i => z i + (S / 2, S / 2)) θ) (hS : S ≤ S') : IsPacking S' (fun i => z i + (S' / 2, S' / 2)) θ := by
  have := h.map (S' := S') (z' := z) (.addRight ((S' - S) / 2, (S' - S) / 2)) 1 (fun p hp => ?_) fun i θ => ?_
  · simpa using this
  · simp [-Icc_prod_Icc] at hp ⊢
    constructor <;> constructor <;> linarith
  · ext p; simp [square]; ring_nf

theorem moved (h : IsPacking S (fun i => z i + (S / 2, S / 2)) θ) : ∀ k, IsPacking S (fun i => move k (z i) + (S / 2, S / 2)) fun i => (-1) ^ k * θ i
  | 0 => by simpa [move] using h
  | k + 1 => by
    simp only [pow_succ', mul_assoc]; unfold move; split_ifs
    · refine (moved h k).map (.prodComm ℝ ℝ) (-1) (fun p hp => hp.symm) fun i θ => ?_
      ext p; simp [square]; rw [and_comm]; ring_nf
    · refine (moved h k).map ((Homeomorph.subLeft S).prodCongr (.refl ℝ)) (-1) (fun p hp => ?_) fun i θ => ?_
      · simp [-Icc_prod_Icc] at hp ⊢
        constructor <;> constructor <;> linarith
      · ext p; simp [square]; rw [← abs_neg]; ring_nf
end IsPacking

/-- `z` are the centres of a packing in the box of side `S`, measured from the middle of the box. -/
def Centres {n : ℕ} (S : ℝ) (z : Fin n → ℝ × ℝ) : Prop := ∃ θ, IsPacking S (fun i => z i + (S / 2, S / 2)) θ

namespace Centres
variable {n : ℕ} {S S' : ℝ} {z : Fin n → ℝ × ℝ}

theorem widen (h : Centres S z) (hS : S ≤ S') : Centres S' z := let ⟨_, h⟩ := h; ⟨_, h.widen hS⟩
theorem moved (h : Centres S z) (k : ℕ) : Centres S fun i => move k (z i) := let ⟨_, h⟩ := h; ⟨_, h.moved k⟩
theorem le (h : Centres S z) (i) : |(z i).1| ≤ (S - 1) / 2 ∧ |(z i).2| ≤ (S - 1) / 2 := by
  obtain ⟨θ, h, -⟩ := h
  have h1 : 1 ≤ |cos (θ i)| + |sin (θ i)| := by
    nlinarith [abs_nonneg (cos (θ i)), abs_nonneg (sin (θ i)), sq_abs (cos (θ i)), sq_abs (sin (θ i)), cos_sq_add_sin_sq (θ i)]
  have hw := wall (h i)
  simp only [mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add] at hw
  constructor <;> rw [abs_le] <;> constructor <;> linarith
end Centres

/-! ### The finite test -/

namespace Cover
variable {α β : Type}

/-- The members of `l` with the property `f`, as the bits of a number. -/
def bits (f : α → Bool) (l : List α) : ℕ := l.rec 0 fun a _ n => Nat.bit (f a) n

/-- Any `k` of the numbers `t c` have a common bit, which is in `a` too. -/
def common (t : β → ℕ) (cs : List β) : ℕ → ℕ → Bool :=
  cs.rec (fun _ a => Nat.blt 0 a) fun c _ ih k a => k.rec (Nat.blt 0 a) fun k _ => ih k (a &&& t c) && ih (k + 1) a

theorem bits_land (f g : α → Bool) (l : List α) : bits f l &&& bits g l = bits (fun a => f a && g a) l := by
  induction l with
  | nil => exact Nat.and_self 0
  | cons a l ih => exact (Nat.land_bit ..).trans (congrArg _ ih)

theorem bits_pos {f : α → Bool} {l : List α} : Nat.blt 0 (bits f l) ↔ ∃ a ∈ l, f a := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.mem_cons, exists_eq_or_imp, ← ih]; cases e : f a <;> simp [bits, e, Nat.bit]

/-- `A c` are the members of `l` that suit `c`. If the test passes, some member suits any `k` of the `c`. -/
theorem common_spec [DecidableEq β] {A : β → α → Bool} {l : List α} {cs : List β} : ∀ {k f}, common (fun c => bits (A c) l) cs k (bits f l) →
    ∀ E : Finset β, (∀ c ∈ E, c ∈ cs) → E.card ≤ k → ∃ a ∈ l, f a ∧ ∀ c ∈ E, A c a := by
  induction cs with
  | nil => intro k f h E hE _; have ⟨a, ha, h⟩ := bits_pos.1 h; exact ⟨a, ha, h, by simp_all⟩
  | cons c cs ih =>
    rintro (- | k) f h E hE hk
    · have ⟨a, ha, h⟩ := bits_pos.1 h; exact ⟨a, ha, h, by simp_all⟩
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    by_cases hc : c ∈ E
    · obtain ⟨a, ha, h⟩ := ih (bits_land .. ▸ h1) (E.erase c) (by simp; grind) (by grind)
      exact ⟨a, ha, by grind⟩
    · exact ih h2 E (by grind) hk
end Cover

/-! ### The cells -/

/-- `N` cells that cover the centres in the box, and what the mirrors do to them. -/
structure Cells (N : ℕ) where
  /-- the side of the box -/
  side : ℝ
  /-- the point `p`, measured from the middle of the box, lies in the cell `c` -/
  At : ℕ → ℝ × ℝ → Prop
  swap : Fin N → Fin N
  flip : Fin N → Fin N
  cover {p : ℝ × ℝ} : |p.1| ≤ (side - 1) / 2 ∧ |p.2| ≤ (side - 1) / 2 → ∃ c : Fin N, At c p
  at_swap {c : Fin N} {p} : At c p → At (swap c) (p.2, p.1)
  at_flip {c : Fin N} {p} : At c p → At (flip c) (-p.1, p.2)
  swap_swap : swap.Involutive
  flip_flip : flip.Involutive

namespace Cells
variable {N n : ℕ} (C : Cells N)

/-- What the symmetries do to a cell. -/
def walk : ℕ → Fin N → Fin N
  | 0, c => c
  | k + 1, c => if k % 2 = 0 then C.swap (walk k c) else C.flip (walk k c)

theorem at_walk {c : Fin N} {p : ℝ × ℝ} (h : C.At c p) : ∀ k, C.At (C.walk k c) (move k p)
  | 0 => h
  | k + 1 => by unfold walk move; split_ifs; exacts [C.at_swap (at_walk h k), C.at_flip (at_walk h k)]

theorem walk_surjective : ∀ k, (C.walk k).Surjective
  | 0 => Function.surjective_id
  | k + 1 => by
    change (fun c => if k % 2 = 0 then C.swap (C.walk k c) else C.flip (C.walk k c)).Surjective; split_ifs
    exacts [C.swap_swap.surjective.comp (walk_surjective k), C.flip_flip.surjective.comp (walk_surjective k)]

/-- For any `m` cells some image of a group avoids them all. The pair `(g, k)` stands for an image of the group `g`: the cells
that the symmetry `k` moves into `g`. -/
def covers (m : ℕ) (gs : List ℕ) : Bool :=
  let l := gs ×ˢ List.range 8
  Cover.common (fun c => Cover.bits (fun (g, k) => !g.testBit (C.walk k c)) l) (List.finRange N) m (Cover.bits (fun _ => true) l)

/-- `z` has a square `f c` in each cell `c` of `g`, always a different one. -/
def Has (g : ℕ) (z : Fin n → ℝ × ℝ) : Prop := ∃ f : ℕ → Fin n, (∀ c < N, g.testBit c → C.At c (z (f c))) ∧
  ∀ c < N, g.testBit c → ∀ c' < N, g.testBit c' → f c = f c' → c = c'
/-- The cell `c` never holds two of `n` squares. -/
def Single (n c : ℕ) : Prop := ∀ z : Fin n → ℝ × ℝ, Centres C.side z → ∀ i j, C.At c (z i) → C.At c (z j) → i = j
/-- No packing of `n` squares has squares in all cells of the group `g`. -/
def Impossible (n g : ℕ) : Prop := ∀ z : Fin n → ℝ × ℝ, Centres C.side z → ¬ C.Has g z

/-- **The search is complete.** A symmetry moves every packing to one with squares in all cells of a special group. -/
theorem search [NeZero n] {groups special : List ℕ} (single : ∀ c, ∃ k, C.Single n (C.walk k c))
    (impossible : ∀ g ∈ groups, C.Impossible n g) (test : C.covers (N - n) (special ++ groups)) {S : ℝ} (hS : S ≤ C.side)
    {z : Fin n → ℝ × ℝ} (h : Centres S z) : ∃ k < 8, ∃ g ∈ special, C.Has g fun i => move k (z i) := by
  replace h := h.widen hS
  -- a cell for each square, and no cell twice
  choose a ha using fun i => C.cover (h.le i)
  have inj : a.Injective := fun i j e =>
    have ⟨k, hk⟩ := single (a i)
    hk _ (h.moved k) i j (C.at_walk (ha i) k) (e ▸ C.at_walk (ha j) k)
  -- an image of a group that avoids the empty cells
  obtain ⟨⟨g, k⟩, hg, -, empty⟩ := Cover.common_spec test (Finset.univ.image a)ᶜ (by simp)
    (by rw [Finset.card_compl, Finset.card_image_of_injective _ inj]; simp)
  simp only [List.mem_product, List.mem_append, List.mem_range] at hg
  -- so the image of the packing has squares in all cells of the group
  have : ∀ c < N, g.testBit c → ∃ i, (C.walk k (a i) : ℕ) = c := fun c hc hb => by
    obtain ⟨d, e⟩ := C.walk_surjective k ⟨c, hc⟩
    by_contra! H
    simpa [e, hb] using empty d (by simpa using fun i hi => H i (by rw [hi, e]))
  choose! f hf using this
  have has : C.Has g fun i => move k (z i) := ⟨f, fun c hc hb => by simpa only [hf c hc hb] using C.at_walk (ha (f c)) k,
    fun c hc hb c' hc' hb' e => by rw [← hf c hc hb, e, hf c' hc' hb']⟩
  exact hg.1.elim (fun hs => ⟨k, hg.2, g, hs, has⟩) fun hi => absurd has (impossible g hi _ (h.moved k))
end Cells
