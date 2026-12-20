module

public import DeterministicQualitativePayoffs
public import MatchingGameBound

/-! The auxiliary players' actual subgame incentive tests enforce approximate
uniformity of the modular draw. No condition on the probability of reaching
the gadget history is used. -/

@[expose] public section

open StochasticGame
open scoped Classical ENNReal

namespace Cardozo

noncomputable section

variable (m : ℕ) [NeZero m] (count : State → Player → ℕ)

local notation "G" => dqGame m count
local notation "E" => dqExitHistory m count

set_option allowUnsafeReducibility true in
attribute [local reducible] dqGame dqAction dqExitHistory dqGadget dqLive dqTerminal dqLiveHistory

private theorem dq_match_value (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) :
    (G).expectedPathLiminfFrom (E n s hs) π (.inr false) =
      ∑ j, dq_gadgetP m count π n s hs j * dq_gadgetQ m count π n s hs j := by
  rw [dq_gadget_path]
  have hl (a b : Fin m) : dqPrize m count (.inr false) (dqTerminal s a b) =
      if a=b then (1:ℝ) else 0 := by
    by_cases hab : a=b <;> simp [dqPrize,dqGood,hab]
  simp_rw [hl]
  exact matching_sum _ _

private theorem dq_mismatch_value (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) :
    (G).expectedPathLiminfFrom (E n s hs) π (.inr true) =
      1 - ∑ j, dq_gadgetP m count π n s hs j * dq_gadgetQ m count π n s hs j := by
  rw [dq_gadget_path]
  let p := dq_gadgetP m count π n s hs
  let q := dq_gadgetQ m count π n s hs
  have he (a b : Fin m) :
      p a*q b*dqPrize m count (.inr true) (dqTerminal s a b) =
      p a*q b - p a*q b*(if a=b then (1:ℝ) else 0) := by
    by_cases hab : a=b <;> simp [dqPrize,dqGood,hab]
  change (∑ a, ∑ b, p a*q b*dqPrize m count (.inr true) (dqTerminal s a b)) = _
  simp_rw [he, Finset.sum_sub_distrib]
  rw [matching_sum]
  have hsum : (∑ a, ∑ b, p a*q b) = 1 := by
    simp_rw [← Finset.mul_sum, show ∑ b, q b = 1 from dq_gadgetQ_sum m count π n s hs, mul_one]
    exact dq_gadgetP_sum m count π n s hs
  rw [hsum]

private theorem dq_pure_A (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live)
    (x : Fin m) :
    (G).expectedPathLiminfFrom (E n s hs) ((G).revise π (.inr false) (dqEnforcerPure m count false x))
      (.inr false) = dq_gadgetQ m count π n s hs x := by
  rw [dq_match_value]
  have hp (j : Fin m) : dq_gadgetP m count ((G).revise π (.inr false)
      (dqEnforcerPure m count false x)) n s hs j = if j=x then 1 else 0 := by
    unfold dq_gadgetP
    rw [Game.revise_same]
    simp [dqEnforcerPure]
    change ((PMF.pure x : PMF (Fin m)) j).toReal = _
    by_cases hj : j = x
    · subst j; rw [PMF.pure_apply_self, ENNReal.toReal_one, ite_eq_left rfl]
    · rw [PMF.pure_apply_of_ne _ _ hj, ENNReal.toReal_zero, ite_eq_right hj]
  have hq (j : Fin m) : dq_gadgetQ m count ((G).revise π (.inr false)
      (dqEnforcerPure m count false x)) n s hs j = dq_gadgetQ m count π n s hs j := by
    unfold dq_gadgetQ
    rw [Game.revise_other _ _ _ (by decide : (Sum.inr true : DQPlayer) ≠ Sum.inr false)]
  simp_rw [hp,hq]
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem dq_pure_B (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live)
    (x : Fin m) :
    (G).expectedPathLiminfFrom (E n s hs) ((G).revise π (.inr true) (dqEnforcerPure m count true x))
      (.inr true) = 1 - dq_gadgetP m count π n s hs x := by
  rw [dq_mismatch_value]
  have hq (j : Fin m) : dq_gadgetQ m count ((G).revise π (.inr true)
      (dqEnforcerPure m count true x)) n s hs j = if j=x then 1 else 0 := by
    unfold dq_gadgetQ
    rw [Game.revise_same]
    simp [dqEnforcerPure]
    change ((PMF.pure x : PMF (Fin m)) j).toReal = _
    by_cases hj : j = x
    · subst j; rw [PMF.pure_apply_self, ENNReal.toReal_one, ite_eq_left rfl]
    · rw [PMF.pure_apply_of_ne _ _ hj, ENNReal.toReal_zero, ite_eq_right hj]
  have hp (j : Fin m) : dq_gadgetP m count ((G).revise π (.inr true)
      (dqEnforcerPure m count true x)) n s hs j = dq_gadgetP m count π n s hs j := by
    unfold dq_gadgetP
    rw [Game.revise_other _ _ _ (by decide : (Sum.inr false : DQPlayer) ≠ Sum.inr true)]
  simp_rw [hq,hp]
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The two terminal incentives at an arbitrary feasible gadget history
provide the two pure-deviation inequalities of the matching game. -/
theorem dq_match_inequalities (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live)
    (ε : ℝ)
    (hreg : ∀ (i : DQPlayer) (τ : (G).Strategy i),
      (G).expectedPathLiminfFrom (E n s hs) ((G).revise π i τ) i ≤
        (G).expectedPathLiminfFrom (E n s hs) π i + ε) :
    (∀ j, dq_gadgetQ m count π n s hs j ≤
      (∑ l, dq_gadgetP m count π n s hs l*dq_gadgetQ m count π n s hs l)+ε) ∧
    (∀ j, (∑ l, dq_gadgetP m count π n s hs l*dq_gadgetQ m count π n s hs l) ≤
      dq_gadgetP m count π n s hs j+ε) := by
  constructor
  · intro j
    have hh := hreg (.inr false) (dqEnforcerPure m count false j)
    rwa [dq_pure_A, dq_match_value] at hh
  · intro j
    have hh := hreg (.inr true) (dqEnforcerPure m count true j)
    rw [dq_pure_B, dq_mismatch_value] at hh
    linarith only [hh]

/-- All original players' expected gadget payoffs approximate their exact
uniform threshold probabilities at a common rate. -/
theorem dq_gadget_error (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hreg : ∀ (i : DQPlayer) (τ : (G).Strategy i),
      (G).expectedPathLiminfFrom (E n s hs) ((G).revise π i τ) i ≤
        (G).expectedPathLiminfFrom (E n s hs) π i + ε)
    (i : Player) (hcount : count s i ≤ m) :
    |(G).expectedPathLiminfFrom (E n s hs) π (.inl i) -
      (count s i : ℝ)/(m : ℝ)| ≤ 2*(m : ℝ)*ε := by
  obtain ⟨hA,hB⟩ := dq_match_inequalities m count π n s hs ε hreg
  rw [dq_gadget_path]
  have hl (a b : Fin m) : dqPrize m count (.inl i) (dqTerminal s a b) =
      if (a+b : Fin m).val < count s i then (1:ℝ) else 0 := by
    by_cases hab : (a+b : Fin m).val < count s i <;> simp [dqPrize,dqGood,hab]
  simp_rw [hl]
  exact matching_modular_event_bound (Nat.pos_of_ne_zero (NeZero.ne m)) _ _ ε hε
    (dq_gadgetP_nonneg m count π n s hs) (dq_gadgetP_sum m count π n s hs)
    (dq_gadgetQ_sum m count π n s hs) hA hB (count s i) hcount

#print axioms dq_gadget_error

end
end Cardozo
