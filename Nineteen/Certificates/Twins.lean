import Nineteen.Meaning.Bridge
import Nineteen.Certificates.Grid48
/-! No two squares in one cell. The symmetries move every cell to one of the cells 0, 4, 8, 12, 16; each of them stands in two places here. -/
def kinds : List Nat := [0, 4, 8, 12, 16]
def twins (c : Nat) : Place := (kinds[c / 2]?).elim [] places
regions Twins Grid48 twins "data/Twins.start"
certified twins0 Grid48 Twins "data/twins/3.txt"
certified twins4 Grid48 Twins "data/twins/12.txt"
certified twins8 Grid48 Twins "data/twins/48.txt"
certified twins12 Grid48 Twins "data/twins/192.txt"
certified twins16 Grid48 Twins "data/twins/768.txt"
/-- A certificate excludes that both places of the cell `c` are occupied. -/
theorem single_of (k : ℕ) {n c : ℕ} (hk : kinds[k]? = some c) (h : Leads Grid48.grid (2 ^ (2 * k) ||| 2 ^ (2 * k + 1)) never Twins.cells) : cells.Single n c := by
  rintro z ⟨θ, hz⟩ i j hi hj
  have bit (d) : (2 ^ (2 * k) ||| 2 ^ (2 * k + 1)).testBit d = true → d = 2 * k ∨ d = 2 * k + 1 := by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq]; omega
  by_contra hij
  refine h.never Grid48.ok Twins.start hz (f := fun d => if d = 2 * k then i else j) (fun d _ hd d' _ hd' eq => ?_) fun d _ hd => ?_
  · rcases bit d hd with rfl | rfl <;> rcases bit d' hd' with rfl | rfl <;> simp [hij, Ne.symm hij] at eq ⊢
  · rw [twins, show d / 2 = k by have := bit d hd; omega, hk]
    exact ⟨_, List.mem_singleton_self _, show cells.At c _ by dsimp only; split_ifs <;> assumption, OnArc.all _⟩
theorem single {n : ℕ} : ∀ c ∈ kinds, cells.Single n c := by
  simp only [kinds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨single_of 0 rfl twins0, single_of 1 rfl twins4, single_of 2 rfl twins8, single_of 3 rfl twins12, single_of 4 rfl twins16⟩
