module

public import QuittingPayoffTable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Exact arithmetic lemmas in the proof of the five-player obstruction. -/

namespace Cardozo

/-- The table inequality used after bounding participation of player 3. -/
theorem coalition_bound_rat (a : State) (ha : a ≠ live) :
    7 ≤ 60 * prizeQ a 2 - 2 * prizeQ a 3 - 5 * prizeQ a 4 + 87 * bits a 3 := by
  have hl : a = live ↔ a 0 = false ∧ a 1 = false ∧ a 2 = false ∧
      a 3 = false ∧ a 4 = false := by
    constructor
    · intro h
      simp [h, live]
    · intro h
      funext j
      fin_cases j <;> tauto
  have hs : (∀ j : Player, j ≠ 0 → a j = false) ↔
      a 1 = false ∧ a 2 = false ∧ a 3 = false ∧ a 4 = false := by
    constructor
    · intro h
      exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
    · intro h j hj
      fin_cases j <;> simp_all
  simp only [prizeQ, bits, ite_eq_right ha, hs]
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;> norm_num [h0, h1, h2, h3, h4]
  all_goals exact ha (hl.mpr ⟨h0, h1, h2, h3, h4⟩)

#print axioms coalition_bound_rat

end Cardozo
