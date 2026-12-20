module

public import DiscountedPayoffBridge

@[expose] public section

/-! The stopping-time evaluation of ordinary quitting games in we-solve Econ-10(d).
All continuing histories correspond to a count of survived stages, even if
their probability under the proposed profile is zero. -/

open Filter StochasticGame
open scoped BigOperators Classical Topology

namespace Cardozo

noncomputable section

/-- Conditional independent mixed actions on the unique survival history at each date. -/
abbrev QuittingCalendar (m : ℕ) := ℕ → Fin m → PMF Bool

def quittingWeight {m : ℕ} (p : QuittingCalendar m) (t : ℕ) (a : Fin m → Bool) : ℝ :=
  ∏ i, (p t i (a i)).toReal

def quittingSurvival {m : ℕ} (p : QuittingCalendar m) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, quittingWeight p (n+j) (fun _ ↦ false)

def quittingPartialMass {m : ℕ} (p : QuittingCalendar m) (n k : ℕ) (a : Fin m → Bool) : ℝ :=
  if a = (fun _ ↦ false) then 0 else
    ∑ j ∈ Finset.range k, quittingSurvival p n j * quittingWeight p (n+j) a

/-- Probability of the first quitter set, summed over all finite first-exit dates. -/
def quittingMass {m : ℕ} (p : QuittingCalendar m) (n : ℕ) (a : Fin m → Bool) : ℝ :=
  ⨆ k : ℕ, quittingPartialMass p n k a

/-- Expected terminal prize, including the payoff on the event of perpetual continuation. -/
def quittingTerminalPayoff {m : ℕ} (r : (Fin m → Bool) → Fin m → ℝ)
    (p : QuittingCalendar m) (n : ℕ) (i : Fin m) : ℝ :=
  (∑ a, quittingMass p n a * r a i) +
    (1 - ∑ a, quittingMass p n a) * r (fun _ ↦ false) i

def quittingRevise {m : ℕ} (p : QuittingCalendar m) (i : Fin m) (q : ℕ → PMF Bool) :
    QuittingCalendar m := fun n ↦ Function.update (p n) i (q n)

/-- Every survival history is tested against every unilateral behavioral deviation. -/
def QuittingTerminalSPE {m : ℕ} (r : (Fin m → Bool) → Fin m → ℝ)
    (p : QuittingCalendar m) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin m) (q : ℕ → PMF Bool),
    quittingTerminalPayoff r (quittingRevise p i q) n i ≤ quittingTerminalPayoff r p n i + ε

set_option allowUnsafeReducibility true in
attribute [local reducible] game

/-- Read the mixed prescriptions of an FC profile at the feasible surviving histories. -/
def stoppingCalendar (σ : game.Profile) : QuittingCalendar 5 :=
  fun n i ↦ σ i (liveHistory n)

/-- Implement every conditional quitting calendar as a behavioral strategy profile. -/
def implementCalendar (p : QuittingCalendar 5) : game.Profile := fun i h ↦ p h.length i

@[simp] theorem stoppingCalendar_implement (p : QuittingCalendar 5) :
    stoppingCalendar (implementCalendar p) = p := by
  funext n i
  simp [stoppingCalendar, implementCalendar]

theorem stoppingCalendar_revise (σ : game.Profile) (i : Player) (τ : game.Strategy i) :
    stoppingCalendar (game.revise σ i τ) = quittingRevise (stoppingCalendar σ) i
      (fun n ↦ τ (liveHistory n)) := by
  funext n j
  by_cases hj : j = i
  · subst j
    simp [stoppingCalendar, quittingRevise, Game.revise_same]
  · simp [stoppingCalendar, quittingRevise, Game.revise_other, hj]

theorem quittingWeight_eq (σ : game.Profile) (n : ℕ) (a : State) :
    quittingWeight (stoppingCalendar σ) n a = weight (calendarProb σ n) a := by
  rw [← joint_probability_live]
  unfold quittingWeight stoppingCalendar
  rw [Game.jointPMF_apply, ENNReal.toReal_prod]

theorem quittingWeight_sum (p : QuittingCalendar 5) (n : ℕ) :
    (∑ a : State, quittingWeight p n a) = 1 := by
  rw [← stoppingCalendar_implement p]
  simp_rw [quittingWeight_eq]
  exact weight_sum _

theorem quittingWeight_nonneg {m : ℕ} (p : QuittingCalendar m) (n : ℕ)
    (a : Fin m → Bool) : 0 ≤ quittingWeight p n a := by
  exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem quittingSurvival_nonneg {m : ℕ} (p : QuittingCalendar m) (n k : ℕ) :
    0 ≤ quittingSurvival p n k := by
  exact Finset.prod_nonneg fun j _ ↦ quittingWeight_nonneg p (n+j) _

theorem quittingPartialMass_nonneg {m : ℕ} (p : QuittingCalendar m) (n k : ℕ)
    (a : Fin m → Bool) : 0 ≤ quittingPartialMass p n k a := by
  unfold quittingPartialMass
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (quittingSurvival_nonneg _ _ _)
      (quittingWeight_nonneg _ _ _)

theorem quittingPartialMass_sum (p : QuittingCalendar 5) (n k : ℕ) :
    (∑ a : State, quittingPartialMass p n k a) = 1 - quittingSurvival p n k := by
  induction k with
  | zero => simp [quittingPartialMass, quittingSurvival]
  | succ k ih =>
    have hpoint (a : State) : quittingPartialMass p n (k+1) a =
        quittingPartialMass p n k a +
          if a = live then 0 else quittingSurvival p n k * quittingWeight p (n+k) a := by
      change _ = quittingPartialMass p n k a +
        if a = (fun _ ↦ false) then 0 else quittingSurvival p n k * quittingWeight p (n+k) a
      by_cases ha : a = (fun _ ↦ false)
      · simp [quittingPartialMass, ha]
      · simp [quittingPartialMass, ha, Finset.sum_range_succ]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ih]
    have ht : (∑ a : State, if a = live then 0 else quittingSurvival p n k * quittingWeight p (n+k) a) =
        quittingSurvival p n k * (1 - quittingWeight p (n+k) live) := by
      have he (a : State) : (if a = live then 0 else quittingSurvival p n k * quittingWeight p (n+k) a) =
          quittingSurvival p n k * quittingWeight p (n+k) a -
            (if a = live then quittingSurvival p n k * quittingWeight p (n+k) live else 0) := by
        by_cases ha : a = live <;> simp [ha]
      simp_rw [he]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, quittingWeight_sum]
      simp
      ring
    rw [ht]
    conv_rhs => rw [quittingSurvival, Finset.prod_range_succ]
    change _ = 1 - quittingSurvival p n k * quittingWeight p (n+k) live
    ring

theorem quittingMass_limit (p : QuittingCalendar 5) (n : ℕ) (a : State) :
    Tendsto (fun k ↦ quittingPartialMass p n k a) atTop (𝓝 (quittingMass p n a)) := by
  unfold quittingMass
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro k
    unfold quittingPartialMass
    split_ifs
    · exact le_rfl
    · rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (quittingSurvival_nonneg _ _ _)
        (quittingWeight_nonneg _ _ _))
  · refine ⟨1, fun x ⟨k, hk⟩ ↦ hk ▸ ?_⟩
    calc
      quittingPartialMass p n k a ≤ ∑ b : State, quittingPartialMass p n k b :=
        Finset.single_le_sum (fun b _ ↦ quittingPartialMass_nonneg _ _ _ b) (Finset.mem_univ a)
      _ = 1 - quittingSurvival p n k := quittingPartialMass_sum _ _ _
      _ ≤ 1 := sub_le_self _ (quittingSurvival_nonneg _ _ _)

theorem quittingSurvival_succ_left {m : ℕ} (p : QuittingCalendar m) (n k : ℕ) :
    quittingSurvival p n (k+1) = quittingWeight p n (fun _ ↦ false) * quittingSurvival p (n+1) k := by
  unfold quittingSurvival
  rw [Finset.prod_range_succ', mul_comm]
  simp only [Nat.add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [show n + (j+1) = n+1+j by omega]

theorem quittingPartialMass_succ_left (p : QuittingCalendar 5) (n k : ℕ) (a : State) :
    quittingPartialMass p n (k+1) a = (if a = live then 0 else quittingWeight p n a) +
      quittingWeight p n live * quittingPartialMass p (n+1) k a := by
  by_cases ha : a = live
  · subst a
    simp [quittingPartialMass, show live = (fun _ : Player ↦ false) from rfl]
  · have hw : a ≠ (fun _ ↦ false) := ha
    simp only [quittingPartialMass, ite_eq_right ha, ite_eq_right hw]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.add_zero, show quittingSurvival p n 0 = 1 by simp [quittingSurvival], one_mul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [quittingSurvival_succ_left, show n + (j+1) = n+1+j by omega]
    exact mul_assoc _ _ _

theorem terminalTrunc_stoppingCalendar (σ : game.Profile) (i : Player) (k n : ℕ) :
    terminalTrunc σ i k n =
      (∑ a : State, quittingPartialMass (stoppingCalendar σ) n k a * prize a i) +
      quittingSurvival (stoppingCalendar σ) n k * prize live i := by
  induction k generalizing n with
  | zero => simp [terminalTrunc, quittingPartialMass, quittingSurvival]
  | succ k ih =>
    rw [terminalTrunc, oneDate_exit, ih (n+1)]
    simp only [quittingPartialMass_succ_left, quittingSurvival_succ_left, quittingWeight_eq]
    unfold exitWeight jointSurvival
    change _ = (∑ a : State, ((if a = live then 0 else weight (calendarProb σ n) a) +
      weight (calendarProb σ n) live * quittingPartialMass (stoppingCalendar σ) (n+1) k a) * prize a i) +
      weight (calendarProb σ n) live * quittingSurvival (stoppingCalendar σ) (n+1) k * prize live i
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring

/-- The actual terminal limit is precisely the stopping-time payoff, with the
residual first-exit probability assigned to perpetual play. -/
theorem quittingTerminalPayoff_eq (σ : game.Profile) (n : ℕ) (i : Player) :
    quittingTerminalPayoff prize (stoppingCalendar σ) n i = calendarValue σ n i := by
  let p := stoppingCalendar σ
  have hm := tendsto_finsetSum (Finset.univ : Finset State)
    (fun a _ ↦ (quittingMass_limit p n a).mul_const (prize a i))
  have hs := tendsto_finsetSum (Finset.univ : Finset State) (fun a _ ↦ quittingMass_limit p n a)
  have hlim := hm.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul_const (prize live i))
  apply tendsto_nhds_unique _ (terminalTrunc_converges σ n i)
  apply (tendsto_congr (fun k ↦ ?_)).2 hlim
  rw [terminalTrunc_stoppingCalendar σ i k n]
  change _ = _ + (1 - ∑ a : State, quittingPartialMass p n k a) * prize live i
  rw [quittingPartialMass_sum]
  ring

/-- There is only one feasible public survival history of any given length. -/
theorem liveHistory_unique (h : game.History) (hh : h.current = live) : h = liveHistory h.length := by
  refine (Game.History.induction (motive := fun h : game.History ↦ h.current = live →
    h = liveHistory h.length) h ?_ ?_) hh
  · intro s hs
    change s = live at hs
    subst s
    rfl
  · intro h a s hp ih hs
    change s = live at hs
    have hs' : s = nextState h.current a := by
      by_contra hn
      apply hp
      change PMF.pure (nextState h.current a) s = 0
      exact PMF.pure_apply_of_ne _ _ hn
    have hl : h.current = live := by
      by_contra hn
      exact hn (by rw [← next_permanent hn a, ← hs', hs])
    have ha : a = live := by
      rw [hl, next_live] at hs'
      exact hs'.symm.trans hs
    subst s
    subst a
    have he : h.extend live live hp = nextHistory h live := by
      apply Subtype.ext
      simp [nextHistory, hl]
    rw [Game.History.length_extend, he, ih hl]
    rw [liveHistory_length]
    rfl

/-- The stopping-time formulation transfers to the full FC feasibility-based
subgame condition, including arbitrary deviations at null survival histories. -/
theorem path_of_quittingTerminalSPE (p : QuittingCalendar 5) {ε : ℝ}
    (h : QuittingTerminalSPE prize p ε) (hε : 0 ≤ ε) :
    game.SubgameLongRun .pathLiminf (implementCalendar p) ε := by
  intro hist i τ
  change game.expectedPathLiminfFrom hist (game.revise (implementCalendar p) i τ) i ≤
    game.expectedPathLiminfFrom hist (implementCalendar p) i + ε
  by_cases hl : hist.current = live
  · rw [liveHistory_unique hist hl]
    change calendarValue (game.revise (implementCalendar p) i τ) hist.length i ≤
      calendarValue (implementCalendar p) hist.length i + ε
    rw [← quittingTerminalPayoff_eq, ← quittingTerminalPayoff_eq, stoppingCalendar_revise,
      stoppingCalendar_implement]
    exact h hist.length i (fun n ↦ τ (liveHistory n))
  · rw [payoff_permanent _ _ _ hl, payoff_permanent _ _ _ hl]
    linarith

theorem terminal_quitting_spe_false_of_no_path_profile (hno : NoPathProfile) :
    ¬ (∀ m : ℕ, 2 ≤ m → ∀ (r : (Fin m → Bool) → Fin m → ℝ) (ε : ℝ),
      0 < ε → ∃ p : QuittingCalendar m, QuittingTerminalSPE r p ε) := by
  intro hex
  obtain ⟨p, hp⟩ := hex 5 (by decide) prize (tolerance/2) (by linarith [tolerance_pos])
  exact hno _ (path_of_quittingTerminalSPE p hp (by linarith [tolerance_pos]))

#print axioms quittingTerminalPayoff_eq
#print axioms liveHistory_unique
#print axioms path_of_quittingTerminalSPE
#print axioms terminal_quitting_spe_false_of_no_path_profile

end
end Cardozo
