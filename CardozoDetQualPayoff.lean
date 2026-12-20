module

public import CardozoDetQualGame
public import CardozoQualitativeNormalization
public import UniformBounds

@[expose] public section

/-! Finite-date and terminal payoff identities for the deterministic
qualitative game. A gadget takes one date and its terminal continuation
is permanent. Live payoffs approximate the normalized quitting calendar
whenever every gadget payoff has a uniform approximation bound. -/

open StochasticGame DeterministicGame MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Cardozo

noncomputable section

variable (m : ℕ) [NeZero m] (count : State → Player → ℕ)
local notation "G" => dqGame m count

set_option allowUnsafeReducibility true in
attribute [local reducible] dqGame dqAction dqLive dqGadget dqTerminal dqLiveHistory dqExitHistory

local instance dqJointFintype' (s : DQState m) : Fintype (∀ i : DQPlayer, dqAction m i s) :=
  @Pi.instFintype DQPlayer (fun i ↦ dqAction m i s) inferInstance inferInstance
    (fun i ↦ dqActionFintype m i s)

set_option allowUnsafeReducibility true in
attribute [local reducible] dqJointFintype'

/-- Expected reward at a single finite date, expressed as the difference of
the actual finite-horizon expected sums. -/
def dqDelta (π : (G).Profile) (i : DQPlayer) (k : ℕ) (h : (G).History) : ℝ :=
  UniformBounds.total π i (k+1) h - UniformBounds.total π i k h

private theorem dq_joint_mass' (π : (G).Profile) (h : (G).History) :
    ∑ a, ((G).jointPMF π h a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ ((G).jointPMF π h).apply_ne_top a)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using
    congrArg ENNReal.toReal ((G).jointPMF π h).tsum_coe

theorem dqDelta_zero (π : (G).Profile) (i : DQPlayer) (h : (G).History) :
    dqDelta m count π i 0 h = dqPrize m count i h.current := by
  rw [dqDelta, UniformBounds.total_succ, UniformBounds.total_zero, sub_zero]
  unfold UniformBounds.step
  have hz (a : (G).JointAction h.current) (t : DQState m) :
      feasibleContinuation G h (UniformBounds.total π i 0) a t = 0 := by
    unfold feasibleContinuation
    split_ifs <;> simp
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_mul]
  have hm := dq_joint_mass' m count π h
  have H := congrArg (fun x : ℝ ↦ x * dqPrize m count i h.current) hm
  rw [one_mul] at H
  convert H using 2
  all_goals apply Finset.sum_congr (by ext a; simp); intros; rfl

theorem dqDelta_step (π : (G).Profile) (i : DQPlayer) (k : ℕ) (h : (G).History) :
    dqDelta m count π i (k+1) h =
      ∑ a, ((G).jointPMF π h a).toReal *
        ∑ t, ((G).transition h.current a t).toReal *
          feasibleContinuation G h (dqDelta m count π i k) a t := by
  unfold dqDelta
  rw [UniformBounds.total_succ, UniformBounds.total_succ]
  unfold UniformBounds.step
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr (by ext a; simp)
  intro a _
  rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_sub]
  unfold feasibleContinuation
  split_ifs <;> simp

theorem dqDelta_pure (π : (G).Profile) (i : DQPlayer) (k : ℕ)
    (h : (G).History) (a : (G).JointAction h.current) (t : DQState m)
    (ht : (G).transition h.current a = PMF.pure t) :
    ∑ u, ((G).transition h.current a u).toReal *
      feasibleContinuation G h (dqDelta m count π i k) a u =
      dqDelta m count π i k (h.extend a t (by rw [ht]; simp)) := by
  rw [Finset.sum_eq_single t]
  · have hp : (G).transition h.current a t ≠ 0 := by rw [ht]; simp
    rw [feasibleContinuation, dite_eq_left hp, ht, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · intro b _ hb
    rw [ht, PMF.pure_apply_of_ne _ _ hb, ENNReal.toReal_zero, zero_mul]
  · simp

theorem dq_total_sum_reward (π : (G).Profile) (i : DQPlayer) (N : ℕ) (h : (G).History) :
    UniformBounds.total π i N h =
      ∑ k ∈ Finset.range N, ∫ ω, (G).stageReward i (ω k) ∂(G).lawFrom h π := by
  by_cases hN : N = 0
  · subst N
    simp
  · have hh := UniformBounds.average_total π i N h
    rw [Game.expectedAverageFrom, BoundedPayoffs.Process.expectedAverage_eq] at hh
    have he : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN)
    exact (mul_right_inj' he).mp hh.symm

theorem dqDelta_converges (π : (G).Profile) (i : DQPlayer) (h : (G).History) :
    Tendsto (fun k ↦ dqDelta m count π i k h) atTop
      (𝓝 ((G).expectedPathLiminfFrom h π i)) := by
  apply (tendsto_congr (fun k ↦ ?_)).2 (dq_expected_reward_converges m count π h i)
  rw [dqDelta, dq_total_sum_reward, dq_total_sum_reward, Finset.sum_range_succ, add_sub_cancel_left]

-- The successor of a terminal history is terminal with the same label.
theorem dqDelta_terminal (π : (G).Profile) (i : DQPlayer) (k : ℕ) (h : (G).History)
    (s : State) (x y : Fin m) (hs : h.current = dqTerminal s x y) :
    dqDelta m count π i k h = dqPrize m count i (dqTerminal s x y) := by
  induction k generalizing h with
  | zero => rw [dqDelta_zero, hs]
  | succ k ih =>
    rw [dqDelta_step]
    have he (a : (G).JointAction h.current) :
        ∑ t, ((G).transition h.current a t).toReal *
          feasibleContinuation G h (dqDelta m count π i k) a t =
          dqPrize m count i (dqTerminal s x y) := by
      have ht (z : DQState m) (a : (G).JointAction z) (hz : z = dqTerminal s x y) :
          (G).transition z a = PMF.pure (dqTerminal s x y) := by
        subst z
        rfl
      rw [dqDelta_pure m count π i k h a _ (ht _ _ hs)]
      exact ih _ rfl
    simp_rw [he]
    rw [← Finset.sum_mul, dq_joint_mass', one_mul]

/-- The two enforcers' probabilities at a feasible gadget history. -/
def dq_gadgetP (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) (x : Fin m) : ℝ :=
  (π (.inr false) (dqExitHistory m count n s hs) x).toReal

def dq_gadgetQ (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) (y : Fin m) : ℝ :=
  (π (.inr true) (dqExitHistory m count n s hs) y).toReal

theorem dq_gadgetP_nonneg (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) (x : Fin m) :
    0 ≤ dq_gadgetP m count π n s hs x := ENNReal.toReal_nonneg

theorem dq_gadgetQ_nonneg (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) (y : Fin m) :
    0 ≤ dq_gadgetQ m count π n s hs y := ENNReal.toReal_nonneg

omit [NeZero m] in
private theorem dq_pmf_mass (p : PMF (Fin m)) :
    ∑ x, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal p.tsum_coe

theorem dq_gadgetP_sum (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) :
    ∑ x, dq_gadgetP m count π n s hs x = 1 :=
  dq_pmf_mass m (π (.inr false) (dqExitHistory m count n s hs))

theorem dq_gadgetQ_sum (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live) :
    ∑ y, dq_gadgetQ m count π n s hs y = 1 :=
  dq_pmf_mass m (π (.inr true) (dqExitHistory m count n s hs))

private theorem dqDelta_gadget (π : (G).Profile) (i : DQPlayer) (k n : ℕ)
    (s : State) (hs : s ≠ live) :
    dqDelta m count π i (k+1) (dqExitHistory m count n s hs) =
      ∑ x : Fin m, ∑ y : Fin m, dq_gadgetP m count π n s hs x *
        dq_gadgetQ m count π n s hs y * dqPrize m count i (dqTerminal s x y) := by
  rw [dqDelta_step]
  let f (A : ∀ j : DQPlayer, dqAction m j (dqGadget s)) : ℝ :=
    ((G).jointPMF π (dqExitHistory m count n s hs) A).toReal *
      ∑ t, ((G).transition (dqExitHistory m count n s hs).current A t).toReal *
        feasibleContinuation (G) (dqExitHistory m count n s hs) (dqDelta m count π i k) A t
  change (∑ A, f A) = _
  rw [← (dqGadgetEquiv m s).sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change ((G).jointPMF π (dqExitHistory m count n s hs) (dqGadgetActions m s x y)).toReal *
    (∑ t, ((G).transition (dqExitHistory m count n s hs).current (dqGadgetActions m s x y) t).toReal *
      feasibleContinuation G (dqExitHistory m count n s hs) (dqDelta m count π i k)
        (dqGadgetActions m s x y) t) = _
  rw [dq_joint_gadget]
  change dq_gadgetP m count π n s hs x * dq_gadgetQ m count π n s hs y * _ = _
  rw [dqDelta_pure m count π i k (dqExitHistory m count n s hs)
    (dqGadgetActions m s x y) (dqTerminal s x y) (dq_gadget m count s x y)]
  rw [dqDelta_terminal m count π i k _ s x y rfl]

/-- The exact continuation payoff of every player at every encoded gadget,
including profile-null histories. -/
theorem dq_gadget_path (π : (G).Profile) (i : DQPlayer) (n : ℕ)
    (s : State) (hs : s ≠ live) :
    (G).expectedPathLiminfFrom (dqExitHistory m count n s hs) π i =
      ∑ x : Fin m, ∑ y : Fin m, dq_gadgetP m count π n s hs x *
        dq_gadgetQ m count π n s hs y * dqPrize m count i (dqTerminal s x y) := by
  have hL := (dqDelta_converges m count π i (dqExitHistory m count n s hs)).comp
    (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hL
  apply (tendsto_congr (fun k ↦ dqDelta_gadget m count π i k n s hs)).2
  exact tendsto_const_nhds

/-- A unilateral core revision cannot affect the gadget payoff at any feasible
exit history: both enforcers' distributions are unchanged and all core actions
are forced there. -/
theorem dq_core_revise_gadget_path (π : (G).Profile) (j : Player) (τ : (G).Strategy (.inl j))
    (i : DQPlayer) (n : ℕ) (s : State) (hs : s ≠ live) :
    (G).expectedPathLiminfFrom (dqExitHistory m count n s hs) ((G).revise π (.inl j) τ) i =
      (G).expectedPathLiminfFrom (dqExitHistory m count n s hs) π i := by
  rw [dq_gadget_path, dq_gadget_path]
  simp [dq_gadgetP, dq_gadgetQ, Game.revise_other, Sum.inr_ne_inl]

private theorem dqDelta_gadget_path (π : (G).Profile) (i : DQPlayer) (k n : ℕ)
    (s : State) (hs : s ≠ live) :
    dqDelta m count π i (k+1) (dqExitHistory m count n s hs) =
      (G).expectedPathLiminfFrom (dqExitHistory m count n s hs) π i := by
  rw [dqDelta_gadget, dq_gadget_path]

omit [NeZero m] in
private theorem dqPrize_live (i : Player) :
    dqPrize m count (.inl i) dqLive = normalizedPrize live i := by
  by_cases h : i = 0 <;> simp [dqPrize, dqGood, normalizedPrize_live, h]

omit [NeZero m] in
private theorem dqPrize_gadget (i : Player) (s : State) :
    dqPrize m count (.inl i) (dqGadget s) = normalizedPrize live i := by
  by_cases h : i = 0 <;> simp [dqPrize, dqGood, normalizedPrize_live, h]

private theorem dq_liveDelta_one (π : (G).Profile) (i : Player) (n : ℕ) :
    dqDelta m count π (.inl i) 1 (dqLiveHistory m count n) =
      normalizedPrize live i := by
  rw [dqDelta_step]
  let f (A : ∀ j : DQPlayer, dqAction m j dqLive) : ℝ :=
    ((G).jointPMF π (dqLiveHistory m count n) A).toReal *
      ∑ t, ((G).transition (dqLiveHistory m count n).current A t).toReal *
        feasibleContinuation (G) (dqLiveHistory m count n) (dqDelta m count π (.inl i) 0) A t
  change (∑ A, f A) = _
  rw [← (dqLiveEquiv m).sum_comp f]
  have he (a : State) :
      ((G).jointPMF π (dqLiveHistory m count n) (dqLiveActions m a)).toReal *
       (∑ t, ((G).transition (dqLiveHistory m count n).current (dqLiveActions m a) t).toReal *
          feasibleContinuation G (dqLiveHistory m count n) (dqDelta m count π (.inl i) 0)
          (dqLiveActions m a) t) = quittingWeight (dqCalendar m count π) n a *
            normalizedPrize live i := by
    rw [dq_joint_live]
    congr 1
    by_cases ha : a = live
    · subst a
      rw [dqDelta_pure m count π (.inl i) 0 (dqLiveHistory m count n)
        (dqLiveActions m live) dqLive (dq_wait m count), dqDelta_zero]
      exact dqPrize_live m count i
    · rw [dqDelta_pure m count π (.inl i) 0 (dqLiveHistory m count n)
        (dqLiveActions m a) (dqGadget a) (dq_quit m count a ha), dqDelta_zero]
      exact dqPrize_gadget m count i a
  change (∑ a : State,
    ((G).jointPMF π (dqLiveHistory m count n) (dqLiveActions m a)).toReal *
       (∑ t, ((G).transition (dqLiveHistory m count n).current (dqLiveActions m a) t).toReal *
          feasibleContinuation G (dqLiveHistory m count n) (dqDelta m count π (.inl i) 0)
          (dqLiveActions m a) t)) = _
  simp_rw [he]
  rw [← Finset.sum_mul, quittingWeight_sum, one_mul]

/-- The finite truncation that assigns a live reward if there has been no
exit, and otherwise the actual value at the exit's gadget. -/
def dqTrunc (π : (G).Profile) (i : Player) : ℕ → ℕ → ℝ
  | 0, _ => normalizedPrize live i
  | k+1, n => ∑ a : State, quittingWeight (dqCalendar m count π) n a *
      (if ha : a = live then dqTrunc π i k (n+1) else
        (G).expectedPathLiminfFrom (dqExitHistory m count n a ha) π (.inl i))

theorem dqTrunc_delta (π : (G).Profile) (i : Player) (k n : ℕ) :
    dqTrunc m count π i k n =
      dqDelta m count π (.inl i) (k+1) (dqLiveHistory m count n) := by
  induction k generalizing n with
  | zero => rw [dqTrunc, dq_liveDelta_one]
  | succ k ih =>
    rw [dqTrunc, dqDelta_step]
    let f (A : ∀ j : DQPlayer, dqAction m j dqLive) : ℝ :=
      ((G).jointPMF π (dqLiveHistory m count n) A).toReal *
        ∑ t, ((G).transition (dqLiveHistory m count n).current A t).toReal *
          feasibleContinuation (G) (dqLiveHistory m count n) (dqDelta m count π (.inl i) (k+1)) A t
    change _ = ∑ A, f A
    rw [← (dqLiveEquiv m).sum_comp f]
    apply Finset.sum_congr rfl
    intro a _
    change quittingWeight (dqCalendar m count π) n a * _ =
      ((G).jointPMF π (dqLiveHistory m count n) (dqLiveActions m a)).toReal *
        (∑ t, ((G).transition (dqLiveHistory m count n).current (dqLiveActions m a) t).toReal *
          feasibleContinuation G (dqLiveHistory m count n) (dqDelta m count π (.inl i) (k+1))
            (dqLiveActions m a) t)
    rw [dq_joint_live]
    congr 1
    by_cases ha : a = live
    · subst a
      rw [dite_eq_left rfl, ih, dqDelta_pure m count π (.inl i) (k+1)
        (dqLiveHistory m count n) (dqLiveActions m live) dqLive (dq_wait m count),
        dqLiveHistory_succ]
    · rw [dite_eq_right ha, dqDelta_pure m count π (.inl i) (k+1)
        (dqLiveHistory m count n) (dqLiveActions m a) (dqGadget a) (dq_quit m count a ha),
        dqExitHistory_extend m count n a ha, dqDelta_gadget_path]

theorem dqTrunc_converges (π : (G).Profile) (i : Player) (n : ℕ) :
    Tendsto (fun k ↦ dqTrunc m count π i k n) atTop
      (𝓝 ((G).expectedPathLiminfFrom (dqLiveHistory m count n) π (.inl i))) := by
  apply (tendsto_congr (fun k ↦ dqTrunc_delta m count π i k n)).2
  exact (dqDelta_converges m count π (.inl i) (dqLiveHistory m count n)).comp
    (tendsto_add_atTop_nat 1)

private def dqIdeal (p : QuittingCalendar 5) (i : Player) (k n : ℕ) : ℝ :=
  (∑ a : State, quittingPartialMass p n k a * normalizedPrize a i) +
    quittingSurvival p n k * normalizedPrize live i

private theorem dqIdeal_zero (p : QuittingCalendar 5) (i : Player) (n : ℕ) :
    dqIdeal p i 0 n = normalizedPrize live i := by
  simp [dqIdeal, quittingPartialMass, quittingSurvival]

private theorem dqIdeal_step (p : QuittingCalendar 5) (i : Player) (k n : ℕ) :
    dqIdeal p i (k+1) n = ∑ a : State, quittingWeight p n a *
      (if a = live then dqIdeal p i k (n+1) else normalizedPrize a i) := by
  have hsplit (a : State) : quittingWeight p n a *
        (if a = live then dqIdeal p i k (n+1) else normalizedPrize a i) =
        (if a = live then 0 else quittingWeight p n a * normalizedPrize a i) +
        (if a = live then quittingWeight p n a * dqIdeal p i k (n+1) else 0) := by
    split_ifs <;> ring
  simp_rw [hsplit]
  have hsingle : (∑ a : State, if a = live then quittingWeight p n a *
        dqIdeal p i k (n+1) else 0) =
        quittingWeight p n live * dqIdeal p i k (n+1) := by
    rw [Finset.sum_eq_single live (fun a _ ha ↦ ite_eq_right ha) (by simp), ite_eq_left rfl]
  rw [Finset.sum_add_distrib, hsingle]
  unfold dqIdeal
  simp only [quittingPartialMass_succ_left, quittingSurvival_succ_left, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have he (a : State) : (if a = live then 0 else quittingWeight p n a) * normalizedPrize a i =
        if a = live then 0 else quittingWeight p n a * normalizedPrize a i := by
    split_ifs <;> simp
  simp_rw [he]
  change _ = _
  unfold live
  ring

private theorem dqIdeal_converges (p : QuittingCalendar 5) (i : Player) (n : ℕ) :
    Tendsto (fun k ↦ dqIdeal p i k n) atTop (𝓝 (quittingTerminalPayoff normalizedPrize p n i)) := by
  have hm := tendsto_finsetSum (Finset.univ : Finset State)
    (fun a _ ↦ (quittingMass_limit p n a).mul_const (normalizedPrize a i))
  have hs := tendsto_finsetSum (Finset.univ : Finset State) (fun a _ ↦ quittingMass_limit p n a)
  have hlim := hm.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul_const (normalizedPrize live i))
  apply (tendsto_congr (fun k ↦ ?_)).2 hlim
  unfold dqIdeal
  rw [quittingPartialMass_sum]
  ring

private theorem dqTrunc_close (π : (G).Profile) (i : Player) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n s (hs : s ≠ live),
      |(G).expectedPathLiminfFrom (dqExitHistory m count n s hs) π (.inl i) -
         normalizedPrize s i| ≤ B) (k n : ℕ) :
    |dqTrunc m count π i k n - dqIdeal (dqCalendar m count π) i k n| ≤ B := by
  induction k generalizing n with
  | zero => simpa [dqTrunc, dqIdeal_zero] using hB
  | succ k ih =>
    rw [dqTrunc, dqIdeal_step, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a : State, |quittingWeight (dqCalendar m count π) n a *
          (if ha : a = live then dqTrunc m count π i k (n+1) else
            (G).expectedPathLiminfFrom (dqExitHistory m count n a ha) π (.inl i)) -
          quittingWeight (dqCalendar m count π) n a *
          (if a = live then dqIdeal (dqCalendar m count π) i k (n+1) else normalizedPrize a i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : State, quittingWeight (dqCalendar m count π) n a * B := by
        apply Finset.sum_le_sum
        intro a _
        rw [← mul_sub, abs_mul, abs_of_nonneg (quittingWeight_nonneg _ _ _)]
        apply mul_le_mul_of_nonneg_left _ (quittingWeight_nonneg _ _ _)
        by_cases ha : a = live
        · rw [dite_eq_left ha, ite_eq_left ha]
          exact ih (n+1)
        · rw [dite_eq_right ha, ite_eq_right ha]
          exact hb n a ha
      _ = B := by rw [← Finset.sum_mul, quittingWeight_sum, one_mul]

/-- Every approximate realization of all the gadget values approximates the
whole normalized quitting table at every feasible live history, against
the full class of behavioral profiles. The bound is uniform over horizons
in the limit and does not require any properness assumption. -/
theorem dq_live_close (π : (G).Profile) (i : Player) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n s (hs : s ≠ live),
      |(G).expectedPathLiminfFrom (dqExitHistory m count n s hs) π (.inl i) -
         normalizedPrize s i| ≤ B) (n : ℕ) :
    |(G).expectedPathLiminfFrom (dqLiveHistory m count n) π (.inl i) -
      quittingTerminalPayoff normalizedPrize (dqCalendar m count π) n i| ≤ B := by
  apply le_of_tendsto ((dqTrunc_converges m count π i n).sub
    (dqIdeal_converges (dqCalendar m count π) i n)).abs
  exact Eventually.of_forall fun k ↦ dqTrunc_close m count π i B hB hb k n

#print axioms dq_gadget_path
#print axioms dq_core_revise_gadget_path
#print axioms dq_live_close

end

end Cardozo
