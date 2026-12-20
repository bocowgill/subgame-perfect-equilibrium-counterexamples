module

public import CardozoTerminalQuitting

@[expose] public section

/-! A modified perpetual prize for Cardozo's fixed five-player table. The
increase for player 0 and decrease for player 3 preserve the obstruction.
The proof only needs to rule out positive perpetual survival by player 3's
opponents; all other deviations are unchanged or made more profitable. -/

open Filter StochasticGame
open scoped BigOperators Classical Topology

namespace Cardozo

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] game

def modifiedPrize (a : State) (i : Player) : ℝ :=
  if a = live then (if i = 0 then 101/100 else if i = 3 then -2 else -1) else prize a i

theorem modifiedPrize_live_eq (i : Player) :
    modifiedPrize live i = if i = 0 then (upperQ i : ℝ) else (lowerQ i : ℝ) := by
  fin_cases i <;> norm_num [modifiedPrize, upperQ, lowerQ]

theorem modifiedPrize_exit_eq (a : State) (ha : a ≠ live) (i : Player) :
    modifiedPrize a i = prize a i := by
  simp [modifiedPrize, ha]

private def survive (p : QuittingCalendar 5) (n : ℕ) : ℝ :=
  1 - ∑ a : State, quittingMass p n a

private theorem survive_limit (p : QuittingCalendar 5) (n : ℕ) :
    Tendsto (quittingSurvival p n) atTop (𝓝 (survive p n)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset State)
    (fun a _ ↦ quittingMass_limit p n a)
  have he (k : ℕ) : quittingSurvival p n k =
      1 - ∑ a : State, quittingPartialMass p n k a := by
    rw [quittingPartialMass_sum]
    ring
  exact (tendsto_congr he).2 (tendsto_const_nhds.sub h)

private theorem survive_nonneg (p : QuittingCalendar 5) (n : ℕ) :
    0 ≤ survive p n := ge_of_tendsto' (survive_limit p n) (quittingSurvival_nonneg p n)

private theorem live_mass_zero (p : QuittingCalendar 5) (n : ℕ) :
    quittingMass p n live = 0 := by
  rw [show live = (fun _ : Player ↦ false) from rfl]
  simp [quittingMass, quittingPartialMass]

private theorem mass_nonneg (p : QuittingCalendar 5) (n : ℕ) (a : State) :
    0 ≤ quittingMass p n a :=
  ge_of_tendsto' (quittingMass_limit p n a) (fun k ↦ quittingPartialMass_nonneg p n k a)

private theorem payoff_shift (p : QuittingCalendar 5) (n : ℕ) (i : Player) :
    quittingTerminalPayoff modifiedPrize p n i =
      quittingTerminalPayoff prize p n i + survive p n * (modifiedPrize live i - prize live i) := by
  have hs : (∑ a : State, quittingMass p n a * modifiedPrize a i) =
      ∑ a : State, quittingMass p n a * prize a i := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a = live
    · simp [ha, live_mass_zero]
    · simp [modifiedPrize, ha]
  unfold quittingTerminalPayoff survive
  change (∑ a : State, quittingMass p n a * modifiedPrize a i) +
    (1 - ∑ a : State, quittingMass p n a) * modifiedPrize live i =
    (∑ a : State, quittingMass p n a * prize a i) +
    (1 - ∑ a : State, quittingMass p n a) * prize live i +
    (1 - ∑ a : State, quittingMass p n a) * (modifiedPrize live i - prize live i)
  rw [hs]
  ring

private def probs (p : QuittingCalendar 5) (n : ℕ) : ProbVector :=
  calendarProb (implementCalendar p) n

private theorem probs_unit (p : QuittingCalendar 5) (n : ℕ) (i : Player) :
    0 ≤ probs p n i ∧ probs p n i ≤ 1 := calendarProb_unit _ _ _

private theorem weight_probs (p : QuittingCalendar 5) (n : ℕ) (a : State) :
    quittingWeight p n a = weight (probs p n) a := by
  unfold probs
  rw [← quittingWeight_eq, stoppingCalendar_implement]

private theorem probs_revise (p : QuittingCalendar 5) (i : Player) (q : ℕ → PMF Bool) (n : ℕ) :
    probs (quittingRevise p i q) n =
      Function.update (probs p n) i ((q n true).toReal) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [probs, calendarProb, implementCalendar, quittingRevise]
  · simp [probs, calendarProb, implementCalendar, quittingRevise, Function.update_of_ne h]

private theorem live_weight_unit (p : QuittingCalendar 5) (n : ℕ) :
    0 ≤ quittingWeight p n live ∧ quittingWeight p n live ≤ 1 := by
  rw [weight_probs]
  exact survival_unit _ (probs_unit p n)

private theorem survival_split (p : QuittingCalendar 5) (n k l : ℕ) :
    quittingSurvival p n (k+l) =
      quittingSurvival p n k * quittingSurvival p (n+k) l := by
  induction l with
  | zero => simp [quittingSurvival]
  | succ l ih =>
    simp only [Nat.add_succ, quittingSurvival, Finset.prod_range_succ] at ih ⊢
    rw [ih, Nat.add_assoc]
    ring

private theorem survival_antitone (p : QuittingCalendar 5) (n : ℕ) :
    Antitone (quittingSurvival p n) := by
  apply antitone_nat_of_succ_le
  intro k
  change quittingSurvival p n (k+1) ≤ quittingSurvival p n k
  rw [show quittingSurvival p n (k+1) = quittingSurvival p n k * quittingWeight p (n+k) live by
    simp [quittingSurvival, Finset.prod_range_succ, show live = (fun _ : Player ↦ false) from rfl]]
  exact mul_le_of_le_one_right (quittingSurvival_nonneg _ _ _) (live_weight_unit _ _).2

private theorem survival_le_one (p : QuittingCalendar 5) (n k : ℕ) :
    quittingSurvival p n k ≤ 1 := by
  simpa [quittingSurvival] using survival_antitone p n (Nat.zero_le k)

private theorem original_payoff (p : QuittingCalendar 5) (n : ℕ) (i : Player) :
    quittingTerminalPayoff prize p n i = calendarValue (implementCalendar p) n i := by
  simpa only [stoppingCalendar_implement] using quittingTerminalPayoff_eq (implementCalendar p) n i

private def quitNow (p : QuittingCalendar 5) (i : Player) : QuittingCalendar 5 :=
  quittingRevise p i (fun _ ↦ PMF.pure true)

private theorem quitNow_survive_zero (p : QuittingCalendar 5) (i : Player) (n : ℕ) :
    survive (quitNow p i) n = 0 := by
  have hw : quittingWeight (quitNow p i) n live = 0 := by
    rw [weight_probs, quitNow, probs_revise]
    change jointSurvival _ = 0
    rw [survival_factor _ i]
    simp
  apply tendsto_nhds_unique (survive_limit (quitNow p i) n)
  apply (tendsto_congr' ?_).2 tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with k hk
  cases k with
  | zero => omega
  | succ k => rw [quittingSurvival_succ_left]; simp [show live = (fun _ : Player ↦ false) from rfl] at hw; simp [hw]

private theorem quitNow_payoff (p : QuittingCalendar 5) (i : Player) (n : ℕ) :
    quittingTerminalPayoff modifiedPrize (quitNow p i) n i = quitValue (probs p n) i := by
  rw [payoff_shift, quitNow_survive_zero, zero_mul, add_zero]
  let σ := implementCalendar p
  let τ : game.Strategy i := fun _ ↦ PMF.pure true
  have hc : stoppingCalendar (game.revise σ i τ) = quitNow p i := by
    rw [stoppingCalendar_revise, show stoppingCalendar σ = p from stoppingCalendar_implement p]
    rfl
  rw [← hc, quittingTerminalPayoff_eq, deviation_recursion]
  simp [τ, probs, σ]

private theorem quit_bound (p : QuittingCalendar 5) (h : QuittingTerminalSPE modifiedPrize p (tolerance/2))
    (n : ℕ) (i : Player) :
    quitValue (probs p n) i ≤ quittingTerminalPayoff modifiedPrize p n i + tolerance/2 := by
  rw [← quitNow_payoff]
  exact h n i (fun _ ↦ PMF.pure true)

private theorem honest_proper (p : QuittingCalendar 5)
    (h : QuittingTerminalSPE modifiedPrize p (tolerance/2)) (n : ℕ) : survive p n = 0 := by
  rcases eq_or_lt_of_le (survive_nonneg p n) with hz | hp
  · exact hz.symm
  · obtain ⟨N,hN⟩ := tails_large_of_pos_limit (quittingSurvival p) (survival_antitone p)
      (survival_split p) (survive_limit p n) hp (by norm_num : (0:ℝ) < 1/100)
    let t := n+N
    have hu : quittingTerminalPayoff modifiedPrize p t 1 ≤ -1+7/100 := by
      rw [payoff_shift, show modifiedPrize live 1 - prize live 1 = 0 by
        rw [live_prize_core 1 (by decide)]; norm_num [modifiedPrize], mul_zero, add_zero,
        original_payoff]
      apply le_of_tendsto (terminalTrunc_converges (implementCalendar p) t 1)
      exact Eventually.of_forall fun k ↦ by
        rw [terminalTrunc_stoppingCalendar, stoppingCalendar_implement, live_prize_core 1 (by decide)]
        have hb : (∑ a : State, quittingPartialMass p t k a * prize a 1) ≤
            6 * (1 - quittingSurvival p t k) := by
          calc
            _ ≤ ∑ a : State, quittingPartialMass p t k a * 6 := Finset.sum_le_sum
              (fun a _ ↦ mul_le_mul_of_nonneg_left (prize_one_le_six a)
                (quittingPartialMass_nonneg p t k a))
            _ = _ := by rw [← Finset.sum_mul, quittingPartialMass_sum]; ring
        linarith only [hb, hN N le_rfl k]
    have hq := quit_bound p h t 1
    rw [quit_one] at hq
    have hpos := (probs_unit p t 0).1
    norm_num [tolerance] at hq
    linarith only [hq,hu,hpos]

private def waitThree (p : QuittingCalendar 5) : QuittingCalendar 5 :=
  quittingRevise p 3 (fun _ ↦ PMF.pure false)

private theorem wait_weight (p : QuittingCalendar 5) (n : ℕ) :
    quittingWeight (waitThree p) n live = opponentsSurvival (probs p n) 3 := by
  rw [weight_probs, waitThree, probs_revise]
  simp [opponentsSurvival, jointSurvival]

private theorem solo_weight (p : QuittingCalendar 5) (n : ℕ) :
    quittingWeight p n (soloState 3) =
      quittingWeight (waitThree p) n live - quittingWeight p n live := by
  rw [wait_weight, weight_probs, weight_probs]
  simp [weight, soloState, live, opponentsSurvival, jointSurvival, Fin.prod_univ_five, Function.update]
  ring

private theorem wait_three_dominates (p : QuittingCalendar 5) (q : ℕ → PMF Bool) (n k : ℕ) :
    quittingSurvival (quittingRevise p 3 q) n k ≤ quittingSurvival (waitThree p) n k := by
  have hm (t : ℕ) : quittingWeight (quittingRevise p 3 q) t live ≤
      quittingWeight (waitThree p) t live := by
    rw [wait_weight, weight_probs, probs_revise]
    change jointSurvival _ ≤ _
    rw [survival_factor _ (3 : Player), Function.update_self]
    have he : opponentsSurvival (Function.update (probs p t) 3 ((q t true).toReal)) 3 =
        opponentsSurvival (probs p t) 3 := by
      simp [opponentsSurvival, Function.update_idem]
    rw [he]
    exact mul_le_of_le_one_left (opposing_nonneg _ (probs_unit p t) _)
      (sub_le_self _ ENNReal.toReal_nonneg)
  induction k generalizing n with
  | zero => simp [quittingSurvival]
  | succ k ih =>
    rw [quittingSurvival_succ_left, quittingSurvival_succ_left]
    exact mul_le_mul (hm n) (ih (n+1)) (quittingSurvival_nonneg _ _ _)
      (quittingWeight_nonneg _ _ _)

private theorem mass_solo_lower (p : QuittingCalendar 5) (n k : ℕ) :
    quittingSurvival (waitThree p) n k - quittingSurvival p n k ≤
      quittingPartialMass p n k (soloState 3) := by
  induction k generalizing n with
  | zero => simp [quittingSurvival, quittingPartialMass]
  | succ k ih =>
    rw [quittingSurvival_succ_left, quittingSurvival_succ_left, quittingPartialMass_succ_left,
      ite_eq_right (solo_ne_live 3)]
    change (quittingWeight (waitThree p) n live) * quittingSurvival (waitThree p) (n+1) k -
      (quittingWeight p n live) * quittingSurvival p (n+1) k ≤ _
    have hdiff : 0 ≤ quittingWeight (waitThree p) n live - quittingWeight p n live := by
      rw [← solo_weight]; exact quittingWeight_nonneg _ _ _
    have hA := mul_le_mul_of_nonneg_left (ih (n+1)) (quittingWeight_nonneg p n live)
    have hB := mul_le_of_le_one_right hdiff (survival_le_one (waitThree p) (n+1) k)
    rw [solo_weight]
    linarith only [hA, hB]

private theorem honest_near_solo (p : QuittingCalendar 5) (n : ℕ) (δ : ℝ)
    (hproper : survive p n = 0) (hw : 1-δ ≤ survive (waitThree p) n) (i : Player) :
    |quittingTerminalPayoff prize p n i - prize (soloState 3) i| ≤ 2000000 * δ := by
  have hmass := le_of_tendsto_of_tendsto ((survive_limit (waitThree p) n).sub (survive_limit p n))
    (quittingMass_limit p n (soloState 3)) (Eventually.of_forall (mass_solo_lower p n))
  rw [hproper, sub_zero] at hmass
  have htotal : ∑ a : State, quittingMass p n a = 1 := by
    unfold survive at hproper
    linarith only [hproper]
  have he : quittingTerminalPayoff prize p n i - prize (soloState 3) i =
      ∑ a : State, quittingMass p n a * (prize a i - prize (soloState 3) i) := by
    unfold quittingTerminalPayoff
    simp only [htotal, sub_self, zero_mul, add_zero, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, htotal, one_mul]
  rw [he]
  calc
    _ ≤ ∑ a : State, |quittingMass p n a * (prize a i - prize (soloState 3) i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : State, if a = soloState 3 then 0 else 2000000 * quittingMass p n a := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a = soloState 3
      · simp [ha]
      · rw [ite_eq_right ha, abs_mul, abs_of_nonneg (mass_nonneg p n a), mul_comm 2000000]
        apply mul_le_mul_of_nonneg_left _ (mass_nonneg p n a)
        exact (abs_sub _ _).trans (by linarith [prize_abs_bound a i, prize_abs_bound (soloState 3) i])
    _ = 2000000 * (1 - quittingMass p n (soloState 3)) := by
      calc
        _ = ∑ a : State, 2000000 * (quittingMass p n a -
            if a = soloState 3 then quittingMass p n a else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          split_ifs <;> ring
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', htotal]
          simp

    _ ≤ _ := by linarith only [hw, hmass]

private theorem player_three_proper (p : QuittingCalendar 5)
    (h : QuittingTerminalSPE modifiedPrize p (tolerance/2)) (n : ℕ) :
    survive (waitThree p) n = 0 := by
  rcases eq_or_lt_of_le (survive_nonneg (waitThree p) n) with hz | hp
  · exact hz.symm
  · let δ : ℝ := 1/1000000000000
    obtain ⟨N,hN⟩ := tails_large_of_pos_limit (quittingSurvival (waitThree p))
      (survival_antitone (waitThree p)) (survival_split (waitThree p))
      (survive_limit (waitThree p) n) hp (by norm_num [δ] : 0 < δ)
    let t := n+N
    have hlate : 1-δ ≤ survive (waitThree p) t :=
      ge_of_tendsto' (survive_limit (waitThree p) t) (hN N le_rfl)
    have hp4 : probs p t 4 ≤ δ := by
      have hh := hN N le_rfl 1
      change 1-δ ≤ quittingSurvival (waitThree p) t 1 at hh
      simp only [quittingSurvival, Finset.prod_range_one, Nat.add_zero] at hh
      change 1-δ ≤ quittingWeight (waitThree p) t live at hh
      rw [wait_weight] at hh
      linarith only [hh, individual_le_opposing_hazard _ (probs_unit p t) (by decide : (4 : Player) ≠ 3)]
    have hproper := honest_proper p h t
    have hq (i : Player) := quit_bound p h t i
    have horig (i : Player) : quittingTerminalPayoff modifiedPrize p t i =
        quittingTerminalPayoff prize p t i := by rw [payoff_shift, hproper, zero_mul, add_zero]
    have hu := probs_unit p t
    have hq2 := hq 2
    rw [quit_two, horig] at hq2
    have hq0 : -probs p t 3 ≤ probs p t 0 +
        (1-probs p t 0)*((probs p t 1+probs p t 4)/4-probs p t 3) := by
      nlinarith only [(hu 0).1, mul_nonneg (sub_nonneg.mpr (hu 0).2)
        (div_nonneg (add_nonneg (hu 1).1 (hu 4).1) (by norm_num : (0:ℝ) ≤ 4)),
        mul_nonneg (hu 0).1 (hu 3).1]
    have hh := (abs_le.mp (honest_near_solo p t δ hproper hlate 2)).2
    rw [solo_three_prize_two] at hh
    have hz := hq 0
    rw [quit_zero, horig] at hz
    have hh0 := (abs_le.mp (honest_near_solo p t δ hproper hlate 0)).2
    rw [solo_three_prize_zero] at hh0
    have hcore := p_le_coreHazard (probs p t) hu 3 (by decide)
    unfold coreHazard at hcore
    have h34 := mul_le_mul (hu 3).2 hp4 (hu 4).1 (by norm_num [δ])
    norm_num [δ, tolerance] at hh hh0 hq2 hz h34
    linarith only [hq2,hq0,hh,hz,hh0,hcore,h34]

theorem modified_terminal_false_of_no_path (hno : NoPathProfile) :
    ∀ p : QuittingCalendar 5, ¬ QuittingTerminalSPE modifiedPrize p (tolerance/2) := by
  intro p h
  apply hno (implementCalendar p)
  apply path_of_quittingTerminalSPE p _ half_tolerance_pos.le
  intro n i q
  have hhon : quittingTerminalPayoff modifiedPrize p n i = quittingTerminalPayoff prize p n i := by
    rw [payoff_shift, honest_proper p h n, zero_mul, add_zero]
  have hr := h n i q
  rw [hhon] at hr
  have hcmp : quittingTerminalPayoff prize (quittingRevise p i q) n i ≤
      quittingTerminalPayoff modifiedPrize (quittingRevise p i q) n i := by
    rw [payoff_shift]
    by_cases hi : i = 3
    · subst i
      have hzero : survive (quittingRevise p 3 q) n = 0 := by
        have he := le_of_tendsto_of_tendsto (survive_limit (quittingRevise p 3 q) n)
          (survive_limit (waitThree p) n) (Eventually.of_forall (wait_three_dominates p q n))
        rw [player_three_proper p h n] at he
        exact le_antisymm he (survive_nonneg _ _)
      rw [hzero, zero_mul, add_zero]
    · apply le_add_of_nonneg_right
      apply mul_nonneg (survive_nonneg _ _)
      by_cases h0 : i = 0
      · subst i
        rw [live_prize_zero]
        norm_num [modifiedPrize]
      · rw [live_prize_core i h0]
        simp [modifiedPrize,h0,hi]
  exact hcmp.trans hr

#print axioms modifiedPrize_live_eq
#print axioms modified_terminal_false_of_no_path

end

end Cardozo
