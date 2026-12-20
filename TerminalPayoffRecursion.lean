module

public import TerminalPayoffBridge
public import QuittingProbabilities
public import PeriodicCalendar
public import UniformBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The one-date recursion for the actual FC terminal limit in the fixed
Cardozo game, with the deterministic successor at every feasible history. -/

open StochasticGame DeterministicGame MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Cardozo

set_option allowUnsafeReducibility true in
attribute [local reducible] game

noncomputable section

/-- The successor history after observing the action vector. -/
def nextHistory (h : game.History) (a : game.JointAction h.current) : game.History :=
  h.extend a (nextState h.current a) (by
    change PMF.pure (nextState h.current a) (nextState h.current a) ≠ 0
    simp)

@[simp] theorem nextHistory_current (h : game.History) (a : game.JointAction h.current) :
    (nextHistory h a).current = nextState h.current a := rfl

theorem continuation_eq (h : game.History) (a : game.JointAction h.current)
    (f : game.History → ℝ) :
    (∑ t, (game.transition h.current a t).toReal *
      feasibleContinuation game h f a t) = f (nextHistory h a) := by
  rw [Finset.sum_eq_single (nextState h.current a)]
  · have hs : game.transition h.current a (nextState h.current a) = 1 := by
      change PMF.pure (nextState h.current a) (nextState h.current a) = 1
      simp
    have hp : game.transition h.current a (nextState h.current a) ≠ 0 := by
      rw [hs]
      exact one_ne_zero
    rw [feasibleContinuation, dite_eq_left hp, hs, ENNReal.toReal_one, one_mul]
    rfl
  · intro t _ hne
    change (PMF.pure (nextState h.current a) t).toReal * _ = 0
    rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
  · simp

theorem total_step (σ : game.Profile) (i : Player) (n : ℕ) (h : game.History) :
    UniformBounds.total σ i (n+1) h =
      ∑ a, (game.jointPMF σ h a).toReal *
        (prize h.current i + UniformBounds.total σ i n (nextHistory h a)) := by
  rw [UniformBounds.total_succ, UniformBounds.step]
  simp only [continuation_eq]
  apply Finset.sum_congr
  · ext a
    simp
  · intro a _
    rfl

theorem joint_mass (σ : game.Profile) (h : game.History) :
    ∑ a, (game.jointPMF σ h a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ (game.jointPMF σ h).apply_ne_top a)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using
    congrArg ENNReal.toReal (game.jointPMF σ h).tsum_coe

/-- The finite average after a permanent state does not depend on any actions. -/
theorem total_permanent (σ : game.Profile) (i : Player) (n : ℕ) (h : game.History)
    (hp : h.current ≠ live) :
    UniformBounds.total σ i n h = (n : ℝ) * prize h.current i := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [total_step]
    have he (a : game.JointAction h.current) : (nextHistory h a).current = h.current :=
      next_permanent hp a
    have hh (a : game.JointAction h.current) :
        UniformBounds.total σ i n (nextHistory h a) = (n : ℝ) * prize h.current i := by
      rw [ih (nextHistory h a) (he a ▸ hp), he a]
    simp_rw [hh]
    rw [← Finset.sum_mul, joint_mass, one_mul, Nat.cast_succ]
    ring

theorem average_permanent (σ : game.Profile) (i : Player) (n : ℕ) (h : game.History)
    (hp : h.current ≠ live) (hn : n > 0) :
    game.expectedAverageFrom h σ i n = prize h.current i := by
  rw [UniformBounds.average_total, total_permanent σ i n h hp, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)), one_mul]

theorem payoff_permanent (σ : game.Profile) (i : Player) (h : game.History)
    (hp : h.current ≠ live) :
    game.expectedPathLiminfFrom h σ i = prize h.current i := by
  apply tendsto_nhds_unique (expected_converges h σ i)
  apply (tendsto_congr' ?_).2 tendsto_const_nhds
  exact (eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ average_permanent σ i n h hp (by omega)

/-- The finite average starting before a decision relates to the averages at each actual
successor history. There is no restriction on the probability of the input history. -/
theorem average_step (σ : game.Profile) (i : Player) (h : game.History)
    (n : ℕ) (hn : n > 0) :
    game.expectedAverageFrom h σ i (n+1) =
      ∑ a, (game.jointPMF σ h a).toReal *
        (((n : ℝ)+1)⁻¹ * prize h.current i +
          ((n : ℝ)/((n : ℝ)+1)) * game.expectedAverageFrom (nextHistory h a) σ i n) := by
  rw [UniformBounds.average_total, total_step, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [UniformBounds.average_total, Nat.cast_add, Nat.cast_one]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hnr' : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Exact Bellman recursion for the expected limiting terminal payoff in the actual FC model.
The finite date's current reward vanishes under Cesàro averaging. -/
theorem terminal_step (σ : game.Profile) (i : Player) (h : game.History) :
    game.expectedPathLiminfFrom h σ i =
      ∑ a, (game.jointPMF σ h a).toReal *
        game.expectedPathLiminfFrom (nextHistory h a) σ i := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)/((n : ℝ)+1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hterm (a : game.JointAction h.current) :
      Tendsto (fun n : ℕ ↦ (game.jointPMF σ h a).toReal *
        (((n : ℝ)+1)⁻¹ * prize h.current i +
          ((n : ℝ)/((n : ℝ)+1)) * game.expectedAverageFrom (nextHistory h a) σ i n)) atTop
        (𝓝 ((game.jointPMF σ h a).toReal *
          game.expectedPathLiminfFrom (nextHistory h a) σ i)) := by
    simpa only [zero_mul, zero_add, one_mul] using
      ((h1.mul_const (prize h.current i)).add
        (h2.mul (expected_converges (nextHistory h a) σ i))).const_mul
          (game.jointPMF σ h a).toReal
  have hsum := tendsto_finsetSum Finset.univ (fun a _ ↦ hterm a)
  have hlo := (expected_converges h σ i).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hlo
  exact (tendsto_congr' ((eventually_ge_atTop (1 : ℕ)).mono
    (fun n hn ↦ average_step σ i h n (by omega)))).2 hsum

/-- Every surviving date has a canonical feasible public history. -/
def liveHistory : ℕ → game.History
  | 0 => Game.History.initial live
  | n+1 => nextHistory (liveHistory n) live

@[simp] theorem liveHistory_current (n : ℕ) : (liveHistory n).current = live := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextState (liveHistory n).current (live : State) = live
    rw [ih, next_live]

@[simp] theorem nextHistory_length (h : game.History) (a : game.JointAction h.current) :
    (nextHistory h a).length = h.length + 1 := by
  unfold nextHistory
  simp

@[simp] theorem liveHistory_length (n : ℕ) : (liveHistory n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (nextHistory (liveHistory n) live).length = n + 1
    rw [nextHistory_length, ih]

def calendarProb (σ : game.Profile) (n : ℕ) : ProbVector :=
  fun i ↦ (σ i (liveHistory n) true).toReal

theorem calendarProb_unit (σ : game.Profile) (n : ℕ) (i : Player) :
    0 ≤ calendarProb σ n i ∧ calendarProb σ n i ≤ 1 := by
  constructor
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_le_of_le_ofReal (by norm_num) <| by
      simpa using PMF.coe_le_one (σ i (liveHistory n)) true

def calendarValue (σ : game.Profile) (n : ℕ) (i : Player) : ℝ :=
  game.expectedPathLiminfFrom (liveHistory n) σ i

private theorem pmf_bool (p : PMF Bool) :
    (p false).toReal = 1 - (p true).toReal := by
  have hsum : ∑ b, (p b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ p.apply_ne_top b)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal p.tsum_coe
  simp only [Fintype.sum_bool] at hsum
  linarith

theorem joint_probability_live (σ : game.Profile) (n : ℕ) (a : State) :
    (game.jointPMF σ (liveHistory n) a).toReal = weight (calendarProb σ n) a := by
  unfold weight
  rw [Game.jointPMF_apply, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  let p : PMF Bool := σ i (liveHistory n)
  change (p (a i)).toReal = if a i then (p true).toReal else 1 - (p true).toReal
  cases ha : a i
  · exact pmf_bool p
  · rfl

/-- Honest terminal values satisfy the polynomial one-date accounting from the actual FC law. -/
theorem calendar_recursion (σ : game.Profile) (n : ℕ) (i : Player) :
    calendarValue σ n i = oneDate (calendarProb σ n) i (calendarValue σ (n+1) i) := by
  unfold calendarValue
  rw [terminal_step]
  unfold oneDate
  apply Finset.sum_congr
  · ext a
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
  · intro a _
    rw [joint_probability_live]
    congr 1
    by_cases ha : a = live
    · subst a
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right ha, payoff_permanent]
      · rw [nextHistory_current, liveHistory_current, next_live]
      · simpa only [nextHistory_current, liveHistory_current, next_live] using ha

theorem calendarProb_revise (σ : game.Profile) (i : Player) (τ : game.Strategy i) (n : ℕ) :
    calendarProb (game.revise σ i τ) n =
      Function.update (calendarProb σ n) i ((τ (liveHistory n) true).toReal) := by
  funext j
  by_cases h : j = i
  · subst j
    unfold calendarProb
    rw [Game.revise_same, Function.update_self]
  · unfold calendarProb
    rw [Game.revise_other _ _ _ h, Function.update_of_ne h]

/-- Equality of profiles on every history at or after a specified clock value suffices
for equality of finite continuation totals from there. -/
theorem total_eq_of_future {σ τ : game.Profile} {m : ℕ}
    (he : ∀ j (h : game.History), m ≤ h.length → σ j h = τ j h)
    (i : Player) (N : ℕ) (h : game.History) (hm : m ≤ h.length) :
    UniformBounds.total σ i N h = UniformBounds.total τ i N h := by
  induction N generalizing h with
  | zero => simp
  | succ N ih =>
    rw [total_step, total_step]
    apply Finset.sum_congr rfl
    intro a _
    have hpmf : game.jointPMF σ h = game.jointPMF τ h := by
      ext a
      rw [Game.jointPMF_apply, Game.jointPMF_apply]
      exact Finset.prod_congr rfl fun j _ ↦ congrArg (fun q ↦ q (a j)) (he j h hm)
    rw [hpmf, ih (nextHistory h a) (by simpa only [nextHistory_length] using hm.trans (Nat.le_succ h.length))]

theorem payoff_eq_of_future {σ τ : game.Profile} {m : ℕ}
    (he : ∀ j (h : game.History), m ≤ h.length → σ j h = τ j h)
    (i : Player) (h : game.History) (hm : m ≤ h.length) :
    game.expectedPathLiminfFrom h σ i = game.expectedPathLiminfFrom h τ i := by
  apply tendsto_nhds_unique (expected_converges h σ i)
  apply (tendsto_congr' (Eventually.of_forall ?_)).2 (expected_converges h τ i)
  intro N
  rw [UniformBounds.average_total, UniformBounds.average_total, total_eq_of_future he i N h hm]

/-- Modify a pure choice at one canonical date, retaining every subsequent prescription. -/
def setNow (i : Player) (τ : game.Strategy i) (n : ℕ) (b : Bool) :
    game.Strategy i :=
  fun h ↦ if h = liveHistory n then PMF.pure b else τ h

@[simp] theorem setNow_at (i : Player) (τ : game.Strategy i) (n : ℕ) (b : Bool) :
    setNow i τ n b (liveHistory n) = PMF.pure b := by
  unfold setNow
  exact ite_eq_left rfl

theorem setNow_future (σ : game.Profile) (i : Player) (τ : game.Strategy i)
    (n : ℕ) (b : Bool) :
    calendarValue (game.revise σ i (setNow i τ n b)) (n+1) i =
      calendarValue (game.revise σ i τ) (n+1) i := by
  refine payoff_eq_of_future (m := n+1) ?_ i (liveHistory (n+1)) ?_
  · intro j h hh
    by_cases hj : j = i
    · subst j
      have hne : h ≠ liveHistory n := by
        intro he
        rw [he, liveHistory_length] at hh
        omega
      rw [Game.revise_same, Game.revise_same, setNow, ite_eq_right hne]
    · rw [Game.revise_other _ _ _ hj, Game.revise_other _ _ _ hj]
  · simp

theorem revise_self_profile (σ : game.Profile) (i : Player) :
    game.revise σ i (σ i) = σ := by
  funext j
  by_cases h : j = i
  · subst j
    exact Game.revise_same game σ i (σ i)
  · exact Game.revise_other _ _ _ h

/-- The actual optimal unilateral continuation payoff supremum at a canonical date. -/
def bestValue (σ : game.Profile) (n : ℕ) (i : Player) : ℝ :=
  sSup (Set.range (fun τ : game.Strategy i ↦ calendarValue (game.revise σ i τ) n i))

theorem deviation_bddAbove (σ : game.Profile) (n : ℕ) (i : Player) :
    BddAbove (Set.range (fun τ : game.Strategy i ↦ calendarValue (game.revise σ i τ) n i)) := by
  refine ⟨game.rewardBound, ?_⟩
  rintro u ⟨τ, rfl⟩
  exact le_trans (le_abs_self _) (by
    simpa [Real.norm_eq_abs, calendarValue] using
      game.norm_expectedPathLiminfFrom_le (liveHistory n) (game.revise σ i τ) i)

theorem dev_le_best (σ : game.Profile) (n : ℕ) (i : Player) (τ : game.Strategy i) :
    calendarValue (game.revise σ i τ) n i ≤ bestValue σ n i :=
  le_csSup (deviation_bddAbove σ n i) (Set.mem_range_self τ)

theorem honest_le_best (σ : game.Profile) (n : ℕ) (i : Player) :
    calendarValue σ n i ≤ bestValue σ n i := by
  simpa only [revise_self_profile] using dev_le_best σ n i (σ i)

theorem best_le_honest_add (σ : game.Profile) (ε : ℝ)
    (hr : game.SubgameLongRun .pathLiminf σ ε) (n : ℕ) (i : Player) :
    bestValue σ n i ≤ calendarValue σ n i + ε := by
  apply csSup_le (Set.range_nonempty _)
  rintro u ⟨τ, rfl⟩
  exact hr (liveHistory n) i τ

theorem regret_bounds (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance / 2)) (n : ℕ) (i : Player) :
    0 ≤ bestValue σ n i - calendarValue σ n i ∧
        bestValue σ n i - calendarValue σ n i ≤ tolerance / 2 := by
  constructor
  · exact sub_nonneg.mpr (honest_le_best σ n i)
  · linarith [best_le_honest_add σ (tolerance / 2) hr n i]

theorem calendarValue_bound (σ : game.Profile) (n : ℕ) (i : Player) :
    |calendarValue σ n i| ≤ game.rewardBound := by
  simpa only [calendarValue, Real.norm_eq_abs] using
    game.norm_expectedPathLiminfFrom_le (liveHistory n) σ i

theorem bestValue_bound (σ : game.Profile) (n : ℕ) (i : Player) :
    |bestValue σ n i| ≤ game.rewardBound := by
  rw [abs_le]
  constructor
  · exact (abs_le.mp (calendarValue_bound σ n i)).1.trans (honest_le_best σ n i)
  · apply csSup_le (Set.range_nonempty _)
    rintro u ⟨τ, rfl⟩
    exact (abs_le.mp (calendarValue_bound (game.revise σ i τ) n i)).2

theorem quitValue_update (p : ProbVector) (i : Player) (q : ℝ) :
    quitValue (Function.update p i q) i = quitValue p i := by
  unfold quitValue
  rw [Function.update_idem]

theorem waitValue_update (p : ProbVector) (i : Player) (q x : ℝ) :
    waitValue (Function.update p i q) i x = waitValue p i x := by
  unfold waitValue
  rw [Function.update_idem]

theorem deviation_recursion (σ : game.Profile) (n : ℕ) (i : Player) (τ : game.Strategy i) :
    calendarValue (game.revise σ i τ) n i =
      ((τ (liveHistory n) true).toReal) * quitValue (calendarProb σ n) i +
      (1 - (τ (liveHistory n) true).toReal) *
        waitValue (calendarProb σ n) i (calendarValue (game.revise σ i τ) (n+1) i) := by
  rw [calendar_recursion, calendarProb_revise, oneDate_mix, Function.update_self,
    quitValue_update, waitValue_update]

theorem forced_quit_value (σ : game.Profile) (n : ℕ) (i : Player)
    (τ : game.Strategy i) :
    calendarValue (game.revise σ i (setNow i τ n true)) n i =
      quitValue (calendarProb σ n) i := by
  rw [deviation_recursion, setNow_at]
  simp

theorem forced_wait_value (σ : game.Profile) (n : ℕ) (i : Player)
    (τ : game.Strategy i) :
    calendarValue (game.revise σ i (setNow i τ n false)) n i =
      waitValue (calendarProb σ n) i (calendarValue (game.revise σ i τ) (n+1) i) := by
  rw [deviation_recursion, setNow_at, setNow_future]
  simp [PMF.pure_apply]

/-- Optimal unilateral terminal continuation payoffs obey the exact stopping Bellman
recursion. This includes a response that waits forever, since the supremum is over every
behavioral deviation of the FC game. -/
theorem best_recursion (σ : game.Profile) (n : ℕ) (i : Player) :
    bestValue σ n i =
      max (quitValue (calendarProb σ n) i)
        (waitValue (calendarProb σ n) i (bestValue σ (n+1) i)) := by
  have hO : 0 ≤ opponentsSurvival (calendarProb σ n) i :=
    opposing_nonneg _ (calendarProb_unit σ n) _
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro u ⟨τ, rfl⟩
    change calendarValue (game.revise σ i τ) n i ≤ _
    rw [deviation_recursion]
    let q := (τ (liveHistory n) true).toReal
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    have hq1 : q ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) <| by
        simpa using PMF.coe_le_one (τ (liveHistory n)) true
    have hw : waitValue (calendarProb σ n) i
        (calendarValue (game.revise σ i τ) (n+1) i) ≤
        waitValue (calendarProb σ n) i (bestValue σ (n+1) i) := by
      rw [linear_wait _ _ (calendarValue (game.revise σ i τ) (n+1) i),
        linear_wait _ _ (bestValue σ (n+1) i)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (dev_le_best σ (n+1) i τ) hO) _
    calc
      _ ≤ q * max (quitValue (calendarProb σ n) i)
              (waitValue (calendarProb σ n) i (bestValue σ (n+1) i)) +
          (1-q) * max (quitValue (calendarProb σ n) i)
              (waitValue (calendarProb σ n) i (bestValue σ (n+1) i)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hq0)
          (mul_le_mul_of_nonneg_left (hw.trans (le_max_right _ _)) (sub_nonneg.mpr hq1))
      _ = _ := by ring
  · apply max_le
    · simpa only [forced_quit_value] using dev_le_best σ n i (setNow i (σ i) n true)
    · have hw (τ : game.Strategy i) :
          waitValue (calendarProb σ n) i (calendarValue (game.revise σ i τ) (n+1) i) ≤
            bestValue σ n i := by
        simpa only [forced_wait_value] using dev_le_best σ n i (setNow i τ n false)
      rcases eq_or_lt_of_le hO with ho | ho
      · have hh := hw (σ i)
        rw [linear_wait _ _ (calendarValue (game.revise σ i (σ i)) (n+1) i),
          ← ho, zero_mul, add_zero] at hh
        rw [linear_wait _ _ (bestValue σ (n+1) i), ← ho, zero_mul, add_zero]
        exact hh
      · rw [linear_wait _ _ (bestValue σ (n+1) i)]
        have hb : bestValue σ (n+1) i ≤
            (bestValue σ n i - waitValue (calendarProb σ n) i 0) /
              opponentsSurvival (calendarProb σ n) i := by
          apply csSup_le (Set.range_nonempty _)
          rintro u ⟨τ, rfl⟩
          apply (le_div_iff₀ ho).2
          have h := hw τ
          rw [linear_wait _ _ (calendarValue (game.revise σ i τ) (n+1) i)] at h
          change calendarValue (game.revise σ i τ) (n+1) i *
            opponentsSurvival (calendarProb σ n) i ≤
              bestValue σ n i - waitValue (calendarProb σ n) i 0
          linarith only [h]
        have hb' := (le_div_iff₀ ho).1 hb
        linarith only [hb']

#print axioms calendar_recursion
#print axioms best_recursion
#print axioms regret_bounds
#print axioms bestValue_bound

/-- An actual FC approximate subgame-perfect profile gives the calendar equations
with both honest and optimal-response values and the required quantitative bound. -/
def extractCalendar (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance / 2)) : Calendar where
  p := calendarProb σ
  unit := calendarProb_unit σ
  u := calendarValue σ
  b := bestValue σ
  honest := calendar_recursion σ
  best := best_recursion σ
  nonneg_regret := honest_le_best σ
  small_regret := fun n i ↦ (regret_bounds σ hr n i).2.trans (by linarith [tolerance_pos])

#print axioms extractCalendar

/-- At every starting history the realized date payoff also converges to the
limiting Cesàro payoff of the trajectory. -/
theorem ae_reward_converges (σ : game.Profile) (h : game.History) (i : Player) :
    ∀ᵐ ω ∂game.lawFrom h σ, Tendsto (fun k ↦ game.stageReward i (ω k)) atTop
      (𝓝 ((game.rewardProcess i).pathLiminf ω)) := by
  filter_upwards [ae_all_iff.2 (ae_adjacent σ h)] with ω hs
  obtain ⟨s, he⟩ := convergent_states ω hs
  have hr : Tendsto (fun k ↦ game.stageReward i (ω k)) atTop (𝓝 (prize s i)) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    exact he.mono (fun k hk ↦ by change prize (ω k).1.current i = prize s i; rw [hk])
  have hL : (game.rewardProcess i).pathLiminf ω = prize s i := hr.cesaro.liminf_eq
  rw [hL]
  exact hr

theorem expected_reward_converges (σ : game.Profile) (h : game.History) (i : Player) :
    Tendsto (fun k ↦ ∫ ω, game.stageReward i (ω k) ∂game.lawFrom h σ) atTop
      (𝓝 (game.expectedPathLiminfFrom h σ i)) := by
  let X := game.rewardProcess i
  change Tendsto (fun k ↦ ∫ ω, X.reward k ω ∂game.lawFrom h σ) atTop
    (𝓝 (X.expectedPathLiminf (game.lawFrom h σ)))
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ X.bound)
    (fun k ↦ (X.measurable_reward k).aestronglyMeasurable) (integrable_const _)
    (fun k ↦ ae_of_all _ (X.norm_reward_le k)) (ae_reward_converges σ h i)

theorem total_eq_sum_reward (σ : game.Profile) (h : game.History) (i : Player) (N : ℕ) :
    UniformBounds.total σ i N h =
      ∑ k ∈ Finset.range N, ∫ ω, game.stageReward i (ω k) ∂game.lawFrom h σ := by
  by_cases hN : N = 0
  · subst N
    simp
  · have hh := UniformBounds.average_total σ i N h
    rw [Game.expectedAverageFrom, BoundedPayoffs.Process.expectedAverage_eq] at hh
    have he : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN)
    exact (mul_right_inj' he).mp hh.symm

/-- Exact finite terminal-price recursion, assigning the live prize to a play still alive
after the finite block. -/
def terminalTrunc (σ : game.Profile) (i : Player) : ℕ → ℕ → ℝ
  | 0, _ => prize live i
  | k+1, n => oneDate (calendarProb σ n) i (terminalTrunc σ i k (n+1))

theorem terminalTrunc_eq_total_diff (σ : game.Profile) (i : Player) (N n : ℕ) :
    terminalTrunc σ i N n = UniformBounds.total σ i (N+1) (liveHistory n) -
      UniformBounds.total σ i N (liveHistory n) := by
  induction N generalizing n with
  | zero =>
    rw [terminalTrunc, total_step, UniformBounds.total_zero]
    simp only [UniformBounds.total_zero, add_zero, sub_zero, liveHistory_current]
    rw [← Finset.sum_mul, joint_mass, one_mul]
  | succ N ih =>
    rw [terminalTrunc, total_step, total_step, ← Finset.sum_sub_distrib]
    unfold oneDate
    apply Finset.sum_congr
    · ext a
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
    · intro a _
      rw [joint_probability_live]
      rw [← mul_sub]
      congr 1
      by_cases ha : a = live
      · subst a
        rw [ite_eq_left rfl, ih (n+1)]
        change _ = prize (liveHistory n).current i +
          UniformBounds.total σ i (N+1) (liveHistory (n+1)) -
          (prize (liveHistory n).current i + UniformBounds.total σ i N (liveHistory (n+1)))
        ring
      · rw [ite_eq_right ha]
        have hp : (nextHistory (liveHistory n) a).current ≠ live := by
          simpa only [nextHistory_current, liveHistory_current, next_live] using ha
        rw [total_permanent _ _ _ _ hp, total_permanent _ _ _ _ hp]
        rw [nextHistory_current, liveHistory_current, next_live, Nat.cast_add, Nat.cast_one]
        ring

/-- Truncation with the actual payoff of perpetual continuation recovers the
expected terminal value. It rules out selecting arbitrary fixed points of the
one-date recursion on a nonabsorbing tail. -/
theorem terminalTrunc_converges (σ : game.Profile) (n : ℕ) (i : Player) :
    Tendsto (fun N ↦ terminalTrunc σ i N n) atTop (𝓝 (calendarValue σ n i)) := by
  apply (tendsto_congr (fun N ↦ ?_)).2 (expected_reward_converges σ (liveHistory n) i)
  rw [terminalTrunc_eq_total_diff, total_eq_sum_reward, total_eq_sum_reward,
    Finset.sum_range_succ, add_sub_cancel_left]

/-- An actually admissible unilateral deviation can choose never to quit. -/
def alwaysWait (i : Player) : game.Strategy i := fun _ ↦ PMF.pure false

theorem alwaysWait_prob (σ : game.Profile) (i : Player) (n : ℕ) :
    calendarProb (game.revise σ i (alwaysWait i)) n =
      Function.update (calendarProb σ n) i 0 := by
  rw [calendarProb_revise]
  simp [alwaysWait, PMF.pure_apply]

#print axioms terminalTrunc_converges
#print axioms alwaysWait_prob

namespace Calendar

theorem reach_succ_left (C : Calendar) (n k : ℕ) :
    C.reach n (k+1) = jointSurvival (C.p n) * C.reach (n+1) k := by
  calc
    _ = C.reach n (1+k) := by rw [Nat.add_comm k 1]
    _ = _ := by
      rw [C.reach_split n 1 k]
      simp [reach]

theorem partialMass_succ_left (C : Calendar) (n k : ℕ) (a : State) :
    C.partialMass n (k+1) a =
      exitWeight (C.p n) a + jointSurvival (C.p n) * C.partialMass (n+1) k a := by
  unfold partialMass
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_zero, show C.reach n 0 = 1 from rfl, one_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [C.reach_succ_left]
  have he : n + (j+1) = n+1+j := by omega
  rw [he]
  ring

end Calendar

/-- The finite terminal-price recursion agrees with first-exit masses and the
physical perpetual payoff for all extracted actual profiles. -/
theorem terminalTrunc_exit (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance / 2)) (i : Player) (k n : ℕ) :
    terminalTrunc σ i k n =
      (∑ a : State, (extractCalendar σ hr).partialMass n k a * prize a i) +
        (extractCalendar σ hr).reach n k * prize live i := by
  let C := extractCalendar σ hr
  induction k generalizing n with
  | zero =>
    simp [terminalTrunc, Calendar.partialMass, Calendar.reach]
  | succ k ih =>
    rw [terminalTrunc, oneDate_exit, ih (n+1)]
    change jointSurvival (C.p n) *
      ((∑ a : State, C.partialMass (n+1) k a * prize a i) +
        C.reach (n+1) k * prize live i) + ∑ a : State, exitWeight (C.p n) a * prize a i =
      (∑ a : State, C.partialMass n (k+1) a * prize a i) +
        C.reach n (k+1) * prize live i
    simp only [C.partialMass_succ_left, C.reach_succ_left, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring

/-- Every actual terminal limit is the prize of some physical state. -/
theorem ae_terminal_prize (σ : game.Profile) (h : game.History) (i : Player) :
    ∀ᵐ ω ∂game.lawFrom h σ, ∃ s : State, (game.rewardProcess i).pathLiminf ω = prize s i := by
  filter_upwards [ae_all_iff.2 (ae_adjacent σ h)] with ω hs
  obtain ⟨s, he⟩ := convergent_states ω hs
  have hr : Tendsto (fun k ↦ game.stageReward i (ω k)) atTop (𝓝 (prize s i)) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    exact he.mono (fun k hk ↦ by change prize (ω k).1.current i = prize s i; rw [hk])
  exact ⟨s, hr.cesaro.liminf_eq⟩

/-- Pointwise bounds on the finite payoff table give bounds on every actual honest
or deviating long-run evaluation. -/
theorem terminal_payoff_bounds (σ : game.Profile) (h : game.History) (i : Player)
    (l u : ℝ) (hb : ∀ a : State, l ≤ prize a i ∧ prize a i ≤ u) :
    l ≤ game.expectedPathLiminfFrom h σ i ∧ game.expectedPathLiminfFrom h σ i ≤ u := by
  let X := game.rewardProcess i
  have hI := X.integrable_pathLiminf (game.lawFrom h σ)
  have hl : ∀ᵐ ω ∂game.lawFrom h σ, l ≤ X.pathLiminf ω :=
    (ae_terminal_prize σ h i).mono fun ω ⟨s, hs⟩ ↦ hs ▸ (hb s).1
  have hu : ∀ᵐ ω ∂game.lawFrom h σ, X.pathLiminf ω ≤ u :=
    (ae_terminal_prize σ h i).mono fun ω ⟨s, hs⟩ ↦ hs ▸ (hb s).2
  constructor
  · have H := integral_mono_ae (integrable_const l) hI hl
    simpa only [Game.expectedPathLiminfFrom, BoundedPayoffs.Process.expectedPathLiminf,
      integral_const, probReal_univ, one_smul] using H
  · have H := integral_mono_ae hI (integrable_const u) hu
    simpa only [Game.expectedPathLiminfFrom, BoundedPayoffs.Process.expectedPathLiminf,
      integral_const, probReal_univ, one_smul] using H

def lowerQ (i : Player) : ℚ := ![-999999,-1,-1,-2,-1] i
def upperQ (i : Player) : ℚ := ![101/100,6,201/200,20,6] i

/-- Exact verified bounds, player by player, for the complete table. -/
theorem prize_bounds_rat (a : State) (i : Player) :
    lowerQ i ≤ prizeQ a i ∧ prizeQ a i ≤ upperQ i := by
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
  fin_cases i <;> simp only [prizeQ, lowerQ, upperQ, hl, hs, bits] <;>
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;> norm_num [h0, h1, h2, h3, h4, Fin.ext_iff]

theorem prize_bounds (a : State) (i : Player) :
    (lowerQ i : ℝ) ≤ prize a i ∧ prize a i ≤ (upperQ i : ℝ) := by
  unfold prize
  exact ⟨by exact_mod_cast (prize_bounds_rat a i).1, by exact_mod_cast (prize_bounds_rat a i).2⟩

theorem calendarValue_bounds (σ : game.Profile) (n : ℕ) (i : Player) :
    (lowerQ i : ℝ) ≤ calendarValue σ n i ∧ calendarValue σ n i ≤ (upperQ i : ℝ) :=
  terminal_payoff_bounds σ (liveHistory n) i _ _ fun a ↦ prize_bounds a i

theorem bestValue_bounds (σ : game.Profile) (n : ℕ) (i : Player) :
    (lowerQ i : ℝ) ≤ bestValue σ n i ∧ bestValue σ n i ≤ (upperQ i : ℝ) := by
  constructor
  · exact (calendarValue_bounds σ n i).1.trans (honest_le_best σ n i)
  · apply csSup_le (Set.range_nonempty _)
    rintro u ⟨τ, rfl⟩
    exact (calendarValue_bounds (game.revise σ i τ) n i).2

#print axioms terminalTrunc_exit
#print axioms calendarValue_bounds
#print axioms bestValue_bounds

theorem core_prize_ge_neg_two (a : State) {i : Player} (hi : i ≠ 0) :
    -2 ≤ prize a i := by
  apply le_trans _ (prize_bounds a i).1
  fin_cases i <;> norm_num [lowerQ, Fin.ext_iff] at *

theorem prize_one_le_six (a : State) : prize a 1 ≤ 6 := by
  have h := (prize_bounds a 1).2
  norm_num [upperQ] at h
  exact h

theorem prize_three_le_twenty (a : State) : prize a 3 ≤ 20 := by
  have h := (prize_bounds a 3).2
  norm_num [upperQ] at h
  exact h

def soloState (j : Player) : State := fun i ↦ decide (i = j)

theorem solo_ne_live (j : Player) : soloState j ≠ live := by
  intro he
  have h := congrFun he j
  simp [soloState, live] at h

theorem solo_zero_core_ge_one (i : Player) (hi : i ≠ 0) : 1 ≤ prize (soloState 0) i := by
  have hf : ∀ j : Player, j ≠ 0 → soloState 0 j = false := by
    intro j hj
    simp [soloState, hj]
  have hr : (1 : ℚ) ≤ prizeQ (soloState 0) i := by
    unfold prizeQ
    rw [ite_eq_right (solo_ne_live 0), ite_eq_right hi]
    have h0 : soloState 0 0 = true := by simp [soloState]
    rw [ite_eq_left h0, ite_eq_right (by simp [hf i hi])]
    split_ifs <;> norm_num [hf]
  unfold prize
  exact_mod_cast hr

theorem solo_four_prize_one : prize (soloState 4) 1 = -1 := by
  have hr : prizeQ (soloState 4) 1 = -1 := by
    unfold prizeQ
    rw [ite_eq_right (solo_ne_live 4), ite_eq_right (show (1 : Player) ≠ 0 by decide),
      ite_eq_right (show soloState 4 0 ≠ true by decide), ite_eq_left rfl,
      ite_eq_right (show soloState 4 1 ≠ true by decide),
      show bits (soloState 4) 2 = 0 by decide,
      show bits (soloState 4) 3 = 0 by decide,
      show bits (soloState 4) 4 = 1 by decide]
    norm_num
  unfold prize
  exact_mod_cast hr

theorem solo_one_prize_three : prize (soloState 1) 3 = -1 := by
  have hr : prizeQ (soloState 1) 3 = -1 := by
    unfold prizeQ
    rw [ite_eq_right (solo_ne_live 1), ite_eq_right (show (3 : Player) ≠ 0 by decide),
      ite_eq_right (show soloState 1 0 ≠ true by decide),
      ite_eq_right (show (3 : Player) ≠ 1 by decide), ite_eq_right (show (3 : Player) ≠ 2 by decide),
      ite_eq_left rfl, ite_eq_right (show soloState 1 3 ≠ true by decide),
      show bits (soloState 1) 1 = 1 by decide,
      show bits (soloState 1) 2 = 0 by decide,
      show bits (soloState 1) 4 = 0 by decide]
    norm_num
  unfold prize
  exact_mod_cast hr

theorem solo_two_prize_four : prize (soloState 2) 4 = -1 := by
  have hr : prizeQ (soloState 2) 4 = -1 := by
    unfold prizeQ
    rw [ite_eq_right (solo_ne_live 2), ite_eq_right (show (4 : Player) ≠ 0 by decide),
      ite_eq_right (show soloState 2 0 ≠ true by decide),
      ite_eq_right (show (4 : Player) ≠ 1 by decide), ite_eq_right (show (4 : Player) ≠ 2 by decide),
      ite_eq_right (show (4 : Player) ≠ 3 by decide),
      ite_eq_right (show soloState 2 4 ≠ true by decide),
      show bits (soloState 2) 1 = 0 by decide,
      show bits (soloState 2) 2 = 1 by decide,
      show bits (soloState 2) 3 = 0 by decide]
    norm_num
  unfold prize
  exact_mod_cast hr

theorem solo_three_prize_two : prize (soloState 3) 2 = -1 := by
  have hr : prizeQ (soloState 3) 2 = -1 := by
    unfold prizeQ
    rw [ite_eq_right (solo_ne_live 3), ite_eq_right (show (2 : Player) ≠ 0 by decide),
      ite_eq_right (show soloState 3 0 ≠ true by decide),
      ite_eq_right (show (2 : Player) ≠ 1 by decide), ite_eq_left rfl,
      show bits (soloState 3) 1 = 0 by decide,
      show bits (soloState 3) 4 = 0 by decide,
      show bits (soloState 3) 3 = 1 by decide]
    norm_num
  unfold prize
  exact_mod_cast hr

theorem solo_three_prize_zero : prize (soloState 3) 0 = 1 := by
  have hf : ¬ (∀ j : Player, j ≠ 0 → soloState 3 j = false) := by
    intro h
    simpa [soloState] using h 3 (by decide)
  have hr : prizeQ (soloState 3) 0 = 1 := by
    unfold prizeQ
    rw [ite_eq_right (solo_ne_live 3), ite_eq_left rfl, ite_eq_right hf]
    norm_num [soloState, bits, Fin.ext_iff]
  unfold prize
  exact_mod_cast hr

theorem solo_zero_prize_zero : prize (soloState 0) 0 = 0 := by
  have hf : ∀ j : Player, j ≠ 0 → soloState 0 j = false := by
    intro j hj
    simp [soloState, hj]
  have hr : prizeQ (soloState 0) 0 = 0 := by
    unfold prizeQ
    rw [ite_eq_right (solo_ne_live 0), ite_eq_left rfl, ite_eq_left hf]
  unfold prize
  exact_mod_cast hr

theorem prize_zero_le_core_indicator (a : State) (ha : a ≠ live) :
    prize a 0 ≤ (101/100 : ℝ) * (if ∃ j : Player, j ≠ 0 ∧ a j = true then 1 else 0) := by
  by_cases h : ∃ j : Player, j ≠ 0 ∧ a j = true
  · rw [ite_eq_left h, mul_one]
    have hu := (prize_bounds a 0).2
    norm_num [upperQ] at hu
    exact hu
  · rw [ite_eq_right h, mul_zero]
    have hf : ∀ j : Player, j ≠ 0 → a j = false := by
      intro j hj
      cases hj' : a j
      · rfl
      · exact (h ⟨j, hj, hj'⟩).elim
    unfold prize prizeQ
    rw [ite_eq_right ha, ite_eq_left rfl, ite_eq_left hf]
    norm_num

#print axioms solo_zero_core_ge_one
#print axioms prize_zero_le_core_indicator

theorem prize_abs_bound (a : State) (i : Player) : |prize a i| ≤ 1000000 := by
  rw [abs_le]
  constructor
  · apply le_trans _ (prize_bounds a i).1
    fin_cases i <;> norm_num [lowerQ]
  · apply le_trans (prize_bounds a i).2
    fin_cases i <;> norm_num [upperQ]

theorem live_prize_zero : prize live 0 = 1 := by
  unfold prize prizeQ
  rw [ite_eq_left rfl, ite_eq_left rfl]
  norm_num

theorem live_prize_core (i : Player) (hi : i ≠ 0) : prize live i = -1 := by
  unfold prize prizeQ
  rw [ite_eq_left rfl, ite_eq_right hi]
  norm_num

namespace Calendar

theorem reach_antitone (C : Calendar) (n : ℕ) : Antitone (C.reach n) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [reach]
  exact mul_le_of_le_one_right (C.reach_nonneg n k) (survival_unit _ (C.unit (n+k))).2

theorem opposing_succ_left (C : Calendar) (n k : ℕ) (i : Player) :
    C.opposingReach n i (k+1) =
      opponentsSurvival (C.p n) i * C.opposingReach (n+1) i k := by
  calc
    _ = C.opposingReach n i (1+k) := by rw [Nat.add_comm k 1]
    _ = _ := by
      rw [C.opposingReach_split n 1 k i]
      simp [opposingReach]

end Calendar

/-- If the survival limit is positive, all sufficiently late tails have
survival uniformly close to one, for every future finite horizon. -/
theorem tails_large_of_pos_limit (R : ℕ → ℕ → ℝ)
    (ha : ∀ n, Antitone (R n))
    (hs : ∀ n k l, R n (k+l) = R n k * R (n+k) l)
    {n : ℕ} {L δ : ℝ} (hlim : Tendsto (R n) atTop (𝓝 L))
    (hL : 0 < L) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ k, 1-δ ≤ R (n+t) k := by
  have hbound (t : ℕ) : L ≤ R n t :=
    le_of_tendsto hlim ((eventually_ge_atTop t).mono fun k hk ↦ ha n hk)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (δ*L/2) (by positivity)
  refine ⟨N, fun t ht k ↦ ?_⟩
  have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using hN t ht :
    |R n t - L| < δ*L/2)).2
  by_contra! hbad
  have hp : 0 < R n t := hL.trans_le (hbound t)
  have hd : δ*L < R n t * (1 - R (n+t) k) := by
    calc
      δ*L ≤ R n t * δ := by
        rw [mul_comm δ L]
        exact mul_le_mul_of_nonneg_right (hbound t) hδ.le
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hp
  have hb := hbound (t+k)
  rw [hs] at hb
  nlinarith only [hclose, hd, hb, mul_pos hδ hL]

/-- Actual joint survival vanishes. A positive survival limit would force late
terminal payoffs near the negative perpetual reward of core player 1. -/
theorem extracted_joint_proper (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance/2)) (n : ℕ) :
    Tendsto ((extractCalendar σ hr).reach n) atTop (𝓝 0) := by
  let C := extractCalendar σ hr
  let L := ⨅ k, C.reach n k
  have hlim : Tendsto (C.reach n) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (C.reach_antitone n) ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ C.reach_nonneg n k⟩
  have hLn : 0 ≤ L := ge_of_tendsto' hlim (C.reach_nonneg n)
  rcases eq_or_lt_of_le hLn with hzero | hp
  · rw [hzero]
    exact hlim
  · obtain ⟨N, hN⟩ := tails_large_of_pos_limit C.reach C.reach_antitone C.reach_split
      hlim hp (by norm_num : (0:ℝ) < 1/100)
    let t := n+N
    have hU : C.u t 1 ≤ -1 + 7/100 := by
      apply le_of_tendsto (terminalTrunc_converges σ t 1)
      exact Eventually.of_forall (fun k ↦ by
        rw [terminalTrunc_exit σ hr, live_prize_core 1 (by decide)]
        change (∑ a, C.partialMass t k a * prize a 1) + C.reach t k * (-1) ≤ _
        have hb : (∑ a, C.partialMass t k a * prize a 1) ≤ 6*(1-C.reach t k) := by
          calc
            _ ≤ ∑ a : State, C.partialMass t k a * 6 :=
              Finset.sum_le_sum (fun a _ ↦
                mul_le_mul_of_nonneg_left (prize_one_le_six a) (C.partialMass_nonneg t k a))
            _ = _ := by rw [← Finset.sum_mul, C.partialMass_sum]; ring
        linarith only [hb, hN N le_rfl k])
    have hq := C.quit_le t 1
    rw [quit_one] at hq
    have hpos := (C.unit t 0).1
    norm_num [tolerance] at hq
    linarith only [hq, hU, hpos]

/-- Any named rival's rate is bounded by the probability of at least one
opposing quit. -/
theorem individual_le_opposing_hazard (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {i j : Player} (hji : j ≠ i) : p j ≤ 1-opponentsSurvival p i := by
  let q := Function.update p i 0
  have hqunit (j : Player) : 0 ≤ q j ∧ q j ≤ 1 := by
    by_cases h : j = i
    · subst j
      simp [q]
    · simpa [q, Function.update_of_ne h] using hp j
  change p j ≤ 1-jointSurvival q
  rw [survival_factor q j]
  have hj : q j = p j := by simp [q, Function.update_of_ne hji]
  rw [hj]
  have hO : opponentsSurvival q j ≤ 1 := by
    apply (survival_unit _ ?_).2
    intro k
    by_cases h : k = j
    · subst k
      simp
    · simpa [Function.update_of_ne h] using hqunit k
  have hh := mul_le_mul_of_nonneg_left hO (sub_nonneg.mpr (hp j).2)
  linarith only [hh]

namespace Calendar

theorem opposing_exit_mass (C : Calendar) (n k : ℕ) (i : Player) :
    (∑ j ∈ Finset.range k, C.opposingReach n i j *
      (1-opponentsSurvival (C.p (n+j)) i)) + C.opposingReach n i k = 1 := by
  induction k with
  | zero => simp [opposingReach]
  | succ k ih =>
    rw [Finset.sum_range_succ, opposingReach]
    linear_combination ih

theorem opposing_participation_le (C : Calendar) (n k : ℕ) {i j : Player}
    (hji : j ≠ i) :
    (∑ t ∈ Finset.range k, C.reach n t * C.p (n+t) j) ≤
      1-C.opposingReach n i k := by
  calc
    _ ≤ ∑ t ∈ Finset.range k, C.opposingReach n i t *
        (1-opponentsSurvival (C.p (n+t)) i) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul (C.reach_le_opposingReach n i t)
        (individual_le_opposing_hazard _ (C.unit (n+t)) hji)
        (C.unit (n+t) j).1 (C.opposingReach_nonneg n i t)
    _ = _ := by linarith only [C.opposing_exit_mass n k i]

end Calendar

theorem other_quitter_of (a : State) (j : Player) (hn : a ≠ live) (hs : a ≠ soloState j) :
    ∃ i : Player, i ≠ j ∧ a i = true := by
  by_contra h
  have hwait (i : Player) (hi : i ≠ j) : a i = false := by
    cases he : a i
    · rfl
    · exact (h ⟨i, hi, he⟩).elim
  cases hj : a j
  · apply hn
    funext i
    by_cases hi : i = j
    · subst i
      exact hj
    · exact hwait i hi
  · apply hs
    funext i
    by_cases hi : i = j
    · subst i
      simpa [soloState] using hj
    · simpa [soloState, hi] using hwait i hi

namespace ExitLaw

/-- If every rival is unlikely to participate in the first exit, expected prizes
are close to the named player's solo prize. -/
theorem close_solo (d : ExitLaw) (j i : Player) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ k : Player, k ≠ j → d.participation k ≤ δ) :
    |d.payoff i - prize (soloState j) i| ≤ 10000000*δ := by
  have hdiff (a : State) : |prize a i - prize (soloState j) i| ≤ 2000000 := by
    exact (abs_sub _ _).trans (by linarith [prize_abs_bound a i, prize_abs_bound (soloState j) i])
  have hnon (a : State) (k : Player) : 0 ≤ d.mass a * marks a k := by
    apply mul_nonneg (d.nonneg a)
    unfold marks
    split_ifs <;> norm_num
  have hper (a : State) :
      |d.mass a * (prize a i-prize (soloState j) i)| ≤
        2000000 * ∑ k ∈ Finset.univ.erase j, d.mass a * marks a k := by
    rw [abs_mul, abs_of_nonneg (d.nonneg a)]
    by_cases ha : a = live
    · subst a
      simp only [d.no_live, zero_mul]
      positivity
    · by_cases hs : a = soloState j
      · rw [hs, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ ↦ hnon _ k))
      · obtain ⟨k,hkj,hk⟩ := other_quitter_of a j ha hs
        have hmass : d.mass a ≤ ∑ l ∈ Finset.univ.erase j, d.mass a * marks a l := by
          have hsingle := Finset.single_le_sum (s := Finset.univ.erase j)
            (fun l _ ↦ hnon a l) (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩)
          simpa [marks, hk] using hsingle
        calc
          _ ≤ d.mass a * 2000000 := mul_le_mul_of_nonneg_left (hdiff a) (d.nonneg a)
          _ ≤ _ := by rw [mul_comm (d.mass a)]; exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  have he : d.payoff i - prize (soloState j) i =
      ∑ a : State, d.mass a * (prize a i - prize (soloState j) i) := by
    unfold payoff
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, d.total, one_mul]
  rw [he]
  calc
    _ ≤ ∑ a : State, |d.mass a * (prize a i - prize (soloState j) i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : State, 2000000 * ∑ k ∈ Finset.univ.erase j, d.mass a * marks a k :=
      Finset.sum_le_sum fun a _ ↦ hper a
    _ = 2000000 * ∑ k ∈ Finset.univ.erase j, d.participation k := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      rfl
    _ ≤ 2000000 * ∑ _k ∈ Finset.univ.erase j, δ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ hp k (Finset.ne_of_mem_erase hk))
        (by norm_num)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.erase j).card ≤ 5 := by
        exact (Finset.card_le_univ _).trans_eq (by decide)
      have hcr : ((Finset.univ.erase j).card : ℝ) ≤ 5 := by exact_mod_cast hc
      nlinarith only [mul_le_mul_of_nonneg_right hcr hδ]

end ExitLaw

/-- A player 0 who never quits receives nearly the perpetual price 1 on
a tail where the opposing survival is uniformly close to one. -/
theorem alwaysWait_trunc_lower (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance/2)) (k n : ℕ) :
    1-1000000*(1-(extractCalendar σ hr).opposingReach n 0 k) ≤
      terminalTrunc (game.revise σ 0 (alwaysWait 0)) 0 k n := by
  let C := extractCalendar σ hr
  induction k generalizing n with
  | zero => simp [terminalTrunc, live_prize_zero, Calendar.opposingReach]
  | succ k ih =>
    rw [terminalTrunc, oneDate_exit, alwaysWait_prob, C.opposing_succ_left]
    let q := Function.update (C.p n) 0 0
    change 1-1000000*(1-opponentsSurvival (C.p n) 0*C.opposingReach (n+1) 0 k) ≤
      jointSurvival q * terminalTrunc (game.revise σ 0 (alwaysWait 0)) 0 k (n+1) +
      ∑ a : State, exitWeight q a*prize a 0
    have hu (i : Player) : 0 ≤ q i ∧ q i ≤ 1 := by
      by_cases he : i = 0
      · subst i
        simp [q]
      · simpa [q, Function.update_of_ne he] using C.unit n i
    have hlow (a : State) : -999999 ≤ prize a 0 := by
      simpa [lowerQ] using (prize_bounds a 0).1
    have hf : -999999 * (1-jointSurvival q) ≤
        ∑ a : State, exitWeight q a*prize a 0 := by
      rw [← exitWeight_sum q, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      rw [mul_comm (-999999 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hlow a) (exitWeight_nonneg q hu a)
    have hh := mul_le_mul_of_nonneg_left (ih (n+1)) (survival_unit q hu).1
    change jointSurvival q * (1-1000000*(1-C.opposingReach (n+1) 0 k)) ≤
      _ at hh
    have hq : jointSurvival q = opponentsSurvival (C.p n) 0 := rfl
    rw [hq] at hh hf ⊢
    nlinarith only [hh, hf]

/-- The actual game has vanishing opposing survival for every player and
every feasible live suffix. This uses the permanent live payoff of a genuine
always-wait deviation for player 0, not just a solution of a Bellman equation. -/
theorem extracted_opposing_proper (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance/2)) (n : ℕ) (j : Player) :
    Tendsto ((extractCalendar σ hr).opposingReach n j) atTop (𝓝 0) := by
  let C := extractCalendar σ hr
  let L := ⨅ k, C.opposingReach n j k
  have hlim : Tendsto (C.opposingReach n j) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (C.opposingReach_antitone n j)
      ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ C.opposingReach_nonneg n j k⟩
  have hLn : 0 ≤ L := ge_of_tendsto' hlim (C.opposingReach_nonneg n j)
  rcases eq_or_lt_of_le hLn with hz | hpos
  · rw [hz]
    exact hlim
  · let δ : ℝ := 1/1000000000000
    obtain ⟨N, hN⟩ := tails_large_of_pos_limit (fun a k ↦ C.opposingReach a j k)
      (fun a ↦ C.opposingReach_antitone a j) (fun a k l ↦ C.opposingReach_split a k l j)
      hlim hpos (by norm_num [δ] : 0 < δ)
    let t := n+N
    have hp (k : Player) (hk : k ≠ j) : C.p t k ≤ δ := by
      have hh := hN N le_rfl 1
      change 1-δ ≤ C.opposingReach t j 1 at hh
      simp only [Calendar.opposingReach, Nat.add_zero, one_mul] at hh
      linarith only [hh, individual_le_opposing_hazard _ (C.unit t) hk]
    let proper := extracted_joint_proper σ hr t
    let d := C.exitLaw t proper
    have hpart (k : Player) (hk : k ≠ j) : d.participation k ≤ δ := by
      apply le_of_tendsto (C.participation_limit t proper k)
      exact Eventually.of_forall fun l ↦
        le_trans (C.opposing_participation_le t l hk)
          (by linarith only [hN N le_rfl l])
    have hclose (i : Player) : |C.u t i - prize (soloState j) i| ≤ 10000000*δ := by
      rw [← C.payoff_eq t proper i game.rewardBound (fun k ↦ calendarValue_bound σ k i)]
      exact d.close_solo j i (by norm_num [δ]) hpart
    have hu (i : Player) := C.unit t i
    exfalso
    fin_cases j
    · have hw : 1-1000000*δ ≤ calendarValue (game.revise σ 0 (alwaysWait 0)) t 0 := by
        apply ge_of_tendsto' (terminalTrunc_converges (game.revise σ 0 (alwaysWait 0)) t 0)
        intro k
        have h := hN N le_rfl k
        change 1-δ ≤ C.opposingReach t 0 k at h
        refine le_trans ?_ (alwaysWait_trunc_lower σ hr k t)
        change 1-1000000*δ ≤ 1-1000000*(1-C.opposingReach t 0 k)
        linarith only [h]
      have he := dev_le_best σ t 0 (alwaysWait 0)
      have hr' := best_le_honest_add σ (tolerance/2) hr t 0
      change calendarValue (game.revise σ 0 (alwaysWait 0)) t 0 ≤ C.b t 0 at he
      change C.b t 0 ≤ C.u t 0 + tolerance/2 at hr'
      have hh := (abs_le.mp (hclose 0)).2
      change C.u t 0 - prize (soloState 0) 0 ≤ 10000000*δ at hh
      rw [solo_zero_prize_zero] at hh
      norm_num [δ, tolerance] at hw hr' hh
      linarith only [hw, he, hr', hh]
    · have hq := C.quit_le t 3
      rw [quit_three] at hq
      have hq0 : 0 ≤ C.p t 0 + 8*(1-C.p t 0)*C.p t 4 := by
        exact add_nonneg (hu 0).1
          (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 0).2)) (hu 4).1)
      have hh := (abs_le.mp (hclose 3)).2
      change C.u t 3 - prize (soloState 1) 3 ≤ 10000000*δ at hh
      rw [solo_one_prize_three] at hh
      norm_num [δ, tolerance] at hq hh
      linarith only [hq, hq0, hh]
    · have hq := C.quit_le t 4
      rw [quit_four] at hq
      have hh := (abs_le.mp (hclose 4)).2
      change C.u t 4 - prize (soloState 2) 4 ≤ 10000000*δ at hh
      rw [solo_two_prize_four] at hh
      norm_num [δ, tolerance] at hq hh
      linarith only [hq, hh, (hu 0).1]
    · have hq := C.quit_le t 2
      rw [quit_two] at hq
      have hq0 : -C.p t 3 ≤ C.p t 0 +
          (1-C.p t 0)*((C.p t 1+C.p t 4)/4-C.p t 3) := by
        nlinarith only [(hu 0).1, mul_nonneg (sub_nonneg.mpr (hu 0).2)
          (div_nonneg (add_nonneg (hu 1).1 (hu 4).1) (by norm_num : (0:ℝ) ≤ 4)),
          mul_nonneg (hu 0).1 (hu 3).1]
      have hh := (abs_le.mp (hclose 2)).2
      change C.u t 2 - prize (soloState 3) 2 ≤ 10000000*δ at hh
      rw [solo_three_prize_two] at hh
      have hz := C.quit_le t 0
      rw [quit_zero] at hz
      have hh0 := (abs_le.mp (hclose 0)).2
      change C.u t 0 - prize (soloState 3) 0 ≤ 10000000*δ at hh0
      rw [solo_three_prize_zero] at hh0
      have hcore := p_le_coreHazard (C.p t) (C.unit t) 3 (by decide)
      unfold coreHazard at hcore
      have h34 := mul_le_mul (hu 3).2 (hp 4 (by decide)) (hu 4).1 (by norm_num [δ])
      norm_num [δ, tolerance] at hh hh0 hq hz h34
      linarith only [hq, hq0, hh, hz, hh0, hcore, h34]
    · have hq := C.quit_le t 1
      rw [quit_one] at hq
      have hh := (abs_le.mp (hclose 1)).2
      change C.u t 1 - prize (soloState 4) 1 ≤ 10000000*δ at hh
      rw [solo_four_prize_one] at hh
      norm_num [δ, tolerance] at hq hh
      linarith only [hq, hh, (hu 0).1]

theorem extractCalendar_halfCut (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance/2)) :
    (extractCalendar σ hr).HalfCutProperty :=
  (extractCalendar σ hr).halfCut_of_tendsto (extracted_opposing_proper σ hr)

#print axioms alwaysWait_trunc_lower
#print axioms extracted_opposing_proper
#print axioms extractCalendar_halfCut
#print axioms extracted_joint_proper
#print axioms ExitLaw.close_solo

#print axioms terminal_step
#print axioms payoff_permanent

end

end Cardozo
