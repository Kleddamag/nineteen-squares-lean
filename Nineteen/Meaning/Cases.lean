import Nineteen.Checker.Sound
/-! Two cases: the angle of the square in the place `c` is at most that of the direction `m`, or at least that. -/
/-- the part of a place with angles up to the direction `m`, and the part from there on -/
def Place.upto (m : Nat × Nat) (P : Place) : Place :=
  P.flatMap fun p => bif before p.hi m then [p] else bif before m p.lo then [] else [{ p with hi := m }]
def Place.after (m : Nat × Nat) (P : Place) : Place :=
  P.flatMap fun p => bif before p.hi m then [] else bif before m p.lo then [p] else [{ p with lo := m }]
/-- the places `P`, but only a part of the one with the number `c` -/
def upto (m : Nat × Nat) (c : Nat) (P : Nat → Place) : Nat → Place := fun j => bif Nat.beq j c then (P j).upto m else P j
def after (m : Nat × Nat) (c : Nat) (P : Nat → Place) : Nat → Place := fun j => bif Nat.beq j c then (P j).after m else P j

theorem Place.Has.cases {P : Place} {x : ℝ × ℝ} {θ : ℝ} (m : ℕ × ℕ) : P.Has x θ → (P.upto m).Has x θ ∨ (P.after m).Has x θ := fun ⟨p, hp, hx, hθ⟩ => by
  have key {f : Piece → Place} {q : Piece} (hq : q ∈ f p) (hx : Hull q.corners (scale x)) (hθ : OnArc q.lo q.hi θ) : Place.Has (P.flatMap f) x θ :=
    ⟨q, List.mem_flatMap.2 ⟨p, hp, hq⟩, hx, hθ⟩
  cases h : before p.hi m
  · cases h' : before m p.lo
    · obtain ⟨φ, e, h0, a, b⟩ := hθ
      exact (le_total (tilt (dir φ)) (tilt (dr m))).imp (fun t => key (q := { p with hi := m }) (by simp [h, h']) hx ⟨φ, e, h0, a, t⟩)
        fun t => key (q := { p with lo := m }) (by simp [h, h']) hx ⟨φ, e, h0, t, b⟩
    · exact .inr (key (q := p) (by simp [h, h']) hx hθ)
  · exact .inl (key (q := p) (by simp [h]) hx hθ)
theorem Placed.cases {P : ℕ → Place} {g n : ℕ} {f : ℕ → Fin n} {z : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (m : ℕ × ℕ) (c : ℕ) (H : Placed P g f z θ) :
    Placed (upto m c P) g f z θ ∨ Placed (after m c P) g f z θ := by
  by_cases hc : On g c
  · refine ((H c hc.1 hc.2).cases m).imp (fun h j hj hb => ?_) fun h j hj hb => ?_ <;> by_cases e : j = c
    all_goals first | (subst e; simpa [upto, after] using h) | simpa [upto, after, e] using H j hj hb
  · exact .inl fun j hj hb => by simpa [upto, show j ≠ c by rintro rfl; exact hc ⟨hj, hb⟩] using H j hj hb
