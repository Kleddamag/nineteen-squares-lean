import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Order.Real
import Mathlib.Analysis.Real.Sqrt

/-! What is claimed: `minSide 19` is the side of Wainwright's packing. Nothing here needs a proof to be believed. -/
open Real Set

/-- The closed unit square with centre `z`, turned by the angle `θ`. -/
def square (z : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - z.1) * cos θ + (p.2 - z.2) * sin θ| ≤ 1 / 2 ∧
       |(p.2 - z.2) * cos θ - (p.1 - z.1) * sin θ| ≤ 1 / 2}

/-- Unit squares with centres `z` and angles `θ` lie in `[0, S] × [0, S]`, their interiors are pairwise disjoint. -/
def IsPacking {n : ℕ} (S : ℝ) (z : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  (∀ i, square (z i) (θ i) ⊆ Icc 0 S ×ˢ Icc 0 S) ∧
    ∀ i j, i ≠ j → Disjoint (interior (square (z i) (θ i))) (interior (square (z j) (θ j)))

/-- `n` unit squares with pairwise disjoint interiors fit into the square `[0, S] × [0, S]`. -/
def Packs (n : ℕ) (S : ℝ) : Prop := ∃ (z : Fin n → ℝ × ℝ) (θ : Fin n → ℝ), IsPacking S z θ

/-- The side of the smallest square that holds `n` unit squares. -/
noncomputable def minSide (n : ℕ) : ℝ := sInf {S | Packs n S}

/-- The theorem to be proved: nineteen unit squares fit at the side `3 + 4 √2 / 3 = 4.88561808…` of Wainwright's packing and at no smaller one. -/
def Goal : Prop := IsLeast {S | Packs 19 S} (3 + 4 * √2 / 3)

theorem Goal.minSide_eq (h : Goal) : minSide 19 = 3 + 4 * √2 / 3 := h.csInf_eq
