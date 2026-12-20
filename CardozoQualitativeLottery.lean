module

public import CardozoTerminalQuitting

@[expose] public section

/-! An absorbing winner-set lottery realizes a normalized quitting game using
binary stage rewards, with no new observations before the first exit. -/

open StochasticGame DeterministicGame MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology ENNReal

namespace Cardozo

noncomputable section

abbrev QualState := Option State

def qualGood (i : Player) : QualState → Prop
  | none => i = 0
  | some w => w i = true

def qualPrize (i : Player) (s : QualState) : ℝ :=
  if qualGood i s then 1 else 0

variable (r : State → Player → ℝ) (hr : ∀ s i, 0 ≤ r s i ∧ r s i ≤ 1)

/-- The public exit lottery selects the set of winners by independent Bernoulli draws. -/
def lotteryPMF (a : State) : PMF State :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (weight (r a) w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ weight_nonneg _ (hr a) w)]
    rw [weight_sum, ENNReal.ofReal_one])

@[simp] theorem lotteryPMF_apply (a w : State) :
    (lotteryPMF r hr a w).toReal = weight (r a) w := by
  rw [lotteryPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (weight_nonneg _ (hr a) w)]

theorem lotteryPMF_win (a : State) (i : Player) :
    ∑ w : State, (lotteryPMF r hr a w).toReal * qualPrize i (.some w) = r a i := by
  simp only [lotteryPMF_apply]
  fin_cases i <;>
    simp [sum_states, weight, Fin.prod_univ_five, Fintype.univ_bool, qualPrize, qualGood] <;> ring

def lotteryAction (_i : Player) : QualState → Type
  | none => Bool
  | some _ => Unit

instance lotteryActionFintype (i : Player) (s : QualState) :
    Fintype (lotteryAction i s) := by cases s <;> unfold lotteryAction <;> infer_instance

instance lotteryActionNonempty (i : Player) (s : QualState) :
    Nonempty (lotteryAction i s) := by cases s <;> unfold lotteryAction <;> infer_instance

def lotteryTransition : ∀ s : QualState, (∀ i, lotteryAction i s) → PMF QualState
  | none, a => if a = live then PMF.pure none else (lotteryPMF r hr a).map some
  | some w, _ => PMF.pure (some w)

def lotteryGame : Game Player QualState where
  Action := lotteryAction
  actionFintype := lotteryActionFintype
  actionNonempty := lotteryActionNonempty
  transition := lotteryTransition r hr
  reward := fun i s _ => qualPrize i s

local notation "G" => lotteryGame r hr

set_option allowUnsafeReducibility true in
attribute [local reducible] lotteryGame lotteryAction

@[simp] theorem lottery_wait :
    (G).transition none live = PMF.pure none := by
  simp [lotteryTransition]

theorem lottery_quit (a : State) (ha : a ≠ live) :
    (G).transition none a = (lotteryPMF r hr a).map some := by
  simp [lotteryTransition, ha]

@[simp] theorem lottery_absorbed (w : State) (a : (G).JointAction (some w)) :
    (G).transition (some w) a = PMF.pure (some w) := rfl

theorem lottery_no_none (a : State) (ha : a ≠ live) :
    (G).transition none a none = 0 := by
  rw [lottery_quit r hr a ha, PMF.map_apply]
  simp

theorem lottery_winner_mass (a : State) (ha : a ≠ live) (w : State) :
    (G).transition none a (some w) = lotteryPMF r hr a w := by
  rw [lottery_quit r hr a ha, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

def lotteryLiveStage : (G).Stage := ⟨none, live⟩

theorem lotteryLiveFeasible (n : ℕ) :
    Game.RawHistory.feasiblePast G (List.replicate n (lotteryLiveStage r hr)) none := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    change (G).transition none live (Game.RawHistory.initialState G
      ⟨List.replicate n (lotteryLiveStage r hr), none⟩) ≠ 0 ∧ _
    have hh : Game.RawHistory.initialState G
        ⟨List.replicate n (lotteryLiveStage r hr), none⟩ = none := by
      cases n <;> rfl
    rw [hh, lottery_wait]
    exact ⟨by simp, ih⟩

/-- The feasible public history of n unanimous waits, including when its
probability under the profile is zero. -/
def lotteryLiveHistory (n : ℕ) : (G).History :=
  ⟨⟨List.replicate n (lotteryLiveStage r hr), none⟩, lotteryLiveFeasible r hr n⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] lotteryLiveHistory

@[simp] theorem lotteryLiveHistory_current (n : ℕ) :
    (lotteryLiveHistory r hr n).current = none := rfl

@[simp] theorem lotteryLiveHistory_length (n : ℕ) :
    (lotteryLiveHistory r hr n).length = n := by
  simp [Game.History.length, Game.History.past]

theorem lotteryLiveHistory_succ (n : ℕ)
    (hp : (G).transition (lotteryLiveHistory r hr n).current live none ≠ 0) :
    (lotteryLiveHistory r hr n).extend live none hp = lotteryLiveHistory r hr (n+1) := by
  apply Subtype.ext
  change Game.RawHistory.mk (List.replicate n (lotteryLiveStage r hr) ++ [lotteryLiveStage r hr])
    none = ⟨List.replicate (n+1) (lotteryLiveStage r hr),none⟩
  rw [List.replicate_add]
  rfl

def lotteryCalendar (π : (G).Profile) : QuittingCalendar 5 :=
  fun n i ↦ π i (lotteryLiveHistory r hr n)

def lottery_deviation (i : Player) (q : ℕ → PMF Bool) : (G).Strategy i := by
  intro h
  change PMF (lotteryAction i h.current)
  cases hn : h.current with
  | none => exact q h.length
  | some w => exact PMF.pure ()

theorem lottery_revise_calendar (π : (G).Profile) (i : Player) (q : ℕ → PMF Bool) :
    lotteryCalendar r hr ((G).revise π i (lottery_deviation r hr i q)) =
      quittingRevise (lotteryCalendar r hr π) i q := by
  funext n j
  by_cases h : j = i
  · subst j
    simp [lotteryCalendar, quittingRevise, lottery_deviation]
  · simp [lotteryCalendar, quittingRevise, Game.revise_other _ _ _ h, Function.update_of_ne h]
    rfl

theorem lottery_joint (π : (G).Profile) (n : ℕ) (a : State) :
    ((G).jointPMF π (lotteryLiveHistory r hr n) a).toReal =
      quittingWeight (lotteryCalendar r hr π) n a := by
  change (∏ i, π i (lotteryLiveHistory r hr n) (a i)).toReal = _
  rw [ENNReal.toReal_prod]
  rfl

theorem lotteryLiveHistory_past_live (n : ℕ) :
    ∀ z ∈ (lotteryLiveHistory r hr n).past, z.1 = none := by
  intro z hz
  change z ∈ List.replicate n (lotteryLiveStage r hr) at hz
  rw [(List.mem_replicate.mp hz).2]
  rfl

theorem lottery_ae_initial (π : (G).Profile) (h : (G).History) :
    ∀ᵐ ω ∂(G).lawFrom h π, (ω 0).1 = h := by
  have hm := (G).map_initial_history_lawFrom h π
  have ha : ∀ᵐ k ∂((G).lawFrom h π).map (fun ω ↦ (ω 0).1), k = h := by
    rw [hm]
    simp
  exact ae_of_ae_map (((measurable_of_countable (Sigma.fst : (G).Turn → (G).History)).comp
    (measurable_pi_apply 0)).aemeasurable) ha

theorem lottery_ae_initial_live (π : (G).Profile) (n : ℕ) :
    ∀ᵐ ω ∂(G).lawFrom (lotteryLiveHistory r hr n) π, (ω 0).1.current = none :=
  (lottery_ae_initial r hr π (lotteryLiveHistory r hr n)).mono fun _ h ↦
    congrArg Game.History.current h

theorem lottery_ae_next_kernel (π : (G).Profile) (x : (G).Turn) :
    ∀ᵐ y ∂(G).nextKernel π x, ∀ w, x.1.current = some w → y.1.current = some w := by
  rw [ae_iff_of_countable]
  intro y hy w hw
  change ((G).nextTurn π x).toMeasure {y} ≠ 0 at hy
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hy
  have hn := ((G).nextTurn_history_of_mem_support π x y
    ((PMF.mem_support_iff _ _).2 hy)).2.1
  have ht (s : QualState) (a : (G).JointAction s) (hs : s = some w) :
      (G).transition s a = PMF.pure (some w) := by
    subst s
    rfl
  rw [ht x.1.current x.2 hw] at hn
  by_contra hne
  exact hn (PMF.pure_apply_of_ne _ _ hne)

theorem lottery_ae_adjacent (π : (G).Profile) (h : (G).History) :
    ∀ᵐ ω ∂(G).lawFrom h π,
      ∀ n w, (ω n).1.current = some w → (ω (n+1)).1.current = some w := by
  apply ae_all_iff.2
  intro n
  let u : (Finset.Iic n → (G).Turn) × (G).Turn → Prop := fun z =>
    ∀ w, (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1.current = some w →
      z.2.1.current = some w
  have hu : ∀ᵐ z ∂(((G).lawFrom h π).map (Preorder.frestrictLe n) ⊗ₘ
      (G).turnKernel π n), u z := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (Set.to_countable _).measurableSet
    · exact ae_of_all _ fun z => lottery_ae_next_kernel r hr π (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  have he : ((G).lawFrom h π).map (Preorder.frestrictLe n) ⊗ₘ (G).turnKernel π n =
      ((G).lawFrom h π).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [he] at hu
  exact ae_of_ae_map (by fun_prop) hu

theorem lottery_eventually_constant (π : (G).Profile) (h : (G).History) :
    ∀ᵐ ω ∂(G).lawFrom h π, ∃ s : QualState, ∀ᶠ n in atTop, (ω n).1.current = s := by
  filter_upwards [lottery_ae_adjacent r hr π h] with ω hs
  by_cases hstay : ∀ n, (ω n).1.current = none
  · exact ⟨none, Eventually.of_forall hstay⟩
  · push Not at hstay
    obtain ⟨n,hn⟩ := hstay
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hn
    refine ⟨some w, (eventually_ge_atTop n).mono ?_⟩
    intro k hk
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => simpa using hw
    | succ d ih => exact hs (n+d) w ih

theorem lottery_ae_reward_converges (π : (G).Profile) (h : (G).History) (i : Player) :
    ∀ᵐ ω ∂(G).lawFrom h π, Tendsto (fun k ↦ (G).stageReward i (ω k)) atTop
      (𝓝 (((G).rewardProcess i).pathLiminf ω)) := by
  filter_upwards [lottery_eventually_constant r hr π h] with ω hω
  obtain ⟨s,he⟩ := hω
  have hr' : Tendsto (fun k ↦ (G).stageReward i (ω k)) atTop (𝓝 (qualPrize i s)) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    exact he.mono (fun k hk ↦ by change qualPrize i (ω k).1.current = qualPrize i s; rw [hk])
  have hL : ((G).rewardProcess i).pathLiminf ω = qualPrize i s := hr'.cesaro.liminf_eq
  rw [hL]
  exact hr'

theorem lottery_expected_reward_converges (π : (G).Profile) (h : (G).History) (i : Player) :
    Tendsto (fun k ↦ ∫ ω, (G).stageReward i (ω k) ∂(G).lawFrom h π) atTop
      (𝓝 ((G).expectedPathLiminfFrom h π i)) := by
  let X := (G).rewardProcess i
  change Tendsto (fun k ↦ ∫ ω, X.reward k ω ∂(G).lawFrom h π) atTop
    (𝓝 (X.expectedPathLiminf ((G).lawFrom h π)))
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ X.bound)
    (fun k ↦ (X.measurable_reward k).aestronglyMeasurable) (integrable_const _)
    (fun k ↦ ae_of_all _ (X.norm_reward_le k)) (lottery_ae_reward_converges r hr π h i)

theorem lottery_expected_converges (π : (G).Profile) (h : (G).History) (i : Player) :
    Tendsto ((G).expectedAverageFrom h π i) atTop
      (𝓝 ((G).expectedPathLiminfFrom h π i)) := by
  apply Transfer.of_ae_convergence
  filter_upwards [lottery_ae_reward_converges r hr π h i] with ω hω
  exact ⟨_,hω.cesaro⟩

local instance lotteryJointFintype (s : QualState) : Fintype (∀ i : Player, lotteryAction i s) :=
  @Pi.instFintype Player (fun i ↦ lotteryAction i s) inferInstance inferInstance
    (fun i ↦ lotteryActionFintype i s)

set_option allowUnsafeReducibility true in
attribute [local reducible] lotteryJointFintype

/-- Expected reward of the date k in the actual finite-horizon recursion. -/
def lotteryDelta (π : (G).Profile) (i : Player) (k : ℕ) (h : (G).History) : ℝ :=
  UniformBounds.total π i (k+1) h - UniformBounds.total π i k h

theorem lottery_joint_mass (π : (G).Profile) (h : (G).History) :
    ∑ a, ((G).jointPMF π h a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ ((G).jointPMF π h).apply_ne_top a)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using
    congrArg ENNReal.toReal ((G).jointPMF π h).tsum_coe

theorem lotteryDelta_zero (π : (G).Profile) (i : Player) (h : (G).History) :
    lotteryDelta r hr π i 0 h = qualPrize i h.current := by
  rw [lotteryDelta, UniformBounds.total_succ, UniformBounds.total_zero, sub_zero]
  unfold UniformBounds.step
  have hz (a : (G).JointAction h.current) (t : QualState) :
      feasibleContinuation (G) h (UniformBounds.total π i 0) a t = 0 := by
    unfold feasibleContinuation
    split_ifs <;> simp
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_mul]
  have hm := lottery_joint_mass r hr π h
  have H := congrArg (fun x : ℝ ↦ x * qualPrize i h.current) hm
  rw [one_mul] at H
  convert H using 2
  all_goals apply Finset.sum_congr (by ext a; simp); intros; rfl

theorem lotteryDelta_step (π : (G).Profile) (i : Player) (k : ℕ) (h : (G).History) :
    lotteryDelta r hr π i (k+1) h =
      ∑ a, ((G).jointPMF π h a).toReal *
        ∑ t, ((G).transition h.current a t).toReal *
          feasibleContinuation (G) h (lotteryDelta r hr π i k) a t := by
  unfold lotteryDelta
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

theorem lotteryDelta_pure (π : (G).Profile) (i : Player) (k : ℕ)
    (h : (G).History) (a : (G).JointAction h.current) (t : QualState)
    (ht : (G).transition h.current a = PMF.pure t) :
    ∑ u, ((G).transition h.current a u).toReal *
      feasibleContinuation (G) h (lotteryDelta r hr π i k) a u =
      lotteryDelta r hr π i k (h.extend a t (by rw [ht]; simp)) := by
  rw [Finset.sum_eq_single t]
  · have hp : (G).transition h.current a t ≠ 0 := by rw [ht]; simp
    rw [feasibleContinuation, dite_eq_left hp, ht, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · intro b _ hb
    rw [ht, PMF.pure_apply_of_ne _ _ hb, ENNReal.toReal_zero, zero_mul]
  · simp

theorem lotteryDelta_permanent (π : (G).Profile) (i : Player) (k : ℕ)
    (h : (G).History) (w : State) (hw : h.current = some w) :
    lotteryDelta r hr π i k h = qualPrize i (some w) := by
  induction k generalizing h with
  | zero => rw [lotteryDelta_zero, hw]
  | succ k ih =>
    rw [lotteryDelta_step]
    have he (a : (G).JointAction h.current) :
        ∑ t, ((G).transition h.current a t).toReal *
          feasibleContinuation (G) h (lotteryDelta r hr π i k) a t =
          qualPrize i (some w) := by
      have ht (s : QualState) (a : (G).JointAction s) (hs : s = some w) :
          (G).transition s a = PMF.pure (some w) := by subst s; rfl
      rw [lotteryDelta_pure r hr π i k h a _ (ht _ _ hw)]
      exact ih _ rfl
    simp_rw [he]
    rw [← Finset.sum_mul, lottery_joint_mass, one_mul]

theorem lotteryDelta_exit (π : (G).Profile) (i : Player) (k n : ℕ) (a : State)
    (ha : a ≠ live) :
    ∑ t, ((G).transition (lotteryLiveHistory r hr n).current a t).toReal *
      feasibleContinuation (G) (lotteryLiveHistory r hr n) (lotteryDelta r hr π i k) a t =
      r a i := by
  rw [Fintype.sum_option]
  change ((G).transition none a (none : QualState)).toReal * _ + (∑ w : State,
    ((G).transition none a (some w)).toReal * _) = _
  rw [lottery_no_none r hr a ha, ENNReal.toReal_zero, zero_mul, zero_add]
  rw [← lotteryPMF_win r hr a i]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : (G).transition none a (some w) = 0
  · rw [← lottery_winner_mass r hr a ha w, hp, ENNReal.toReal_zero, zero_mul, zero_mul]
  · rw [← lottery_winner_mass r hr a ha w]
    congr 1
    unfold feasibleContinuation
    split_ifs with hpos
    · exact lotteryDelta_permanent r hr π i k _ w rfl
    · exact (hp (not_ne_iff.mp hpos)).elim

def lotteryTrunc (π : (G).Profile) (i : Player) : ℕ → ℕ → ℝ
  | 0, _ => qualPrize i none
  | k+1, n =>
    ∑ a : State, quittingWeight (lotteryCalendar r hr π) n a *
      (if a = live then lotteryTrunc π i k (n+1) else r a i)

set_option maxHeartbeats 1000000 in
theorem lotteryTrunc_delta (π : (G).Profile) (i : Player) (k n : ℕ) :
    lotteryTrunc r hr π i k n = lotteryDelta r hr π i k (lotteryLiveHistory r hr n) := by
  induction k generalizing n with
  | zero => rw [lotteryTrunc, lotteryDelta_zero]; rfl
  | succ k ih =>
    rw [lotteryTrunc, lotteryDelta_step]
    apply Finset.sum_congr rfl
    intro a _
    rw [lottery_joint]
    congr 1
    by_cases ha : a = live
    · subst a
      rw [ite_eq_left rfl, ih, lotteryDelta_pure r hr π i k (lotteryLiveHistory r hr n) live none (lottery_wait r hr)]
      rw [lotteryLiveHistory_succ]
    · rw [ite_eq_right ha, lotteryDelta_exit r hr π i k n a ha]

theorem lotteryTrunc_formula (π : (G).Profile) (i : Player)
    (hrlive : ∀ i, r live i = if i=0 then 1 else 0) (k n : ℕ) :
    lotteryTrunc r hr π i k n =
      (∑ a : State, quittingPartialMass (lotteryCalendar r hr π) n k a * r a i) +
        quittingSurvival (lotteryCalendar r hr π) n k * r live i := by
  induction k generalizing n with
  | zero =>
    simp [lotteryTrunc, quittingPartialMass, quittingSurvival, hrlive, qualPrize, qualGood]
    split_ifs <;> simp_all
  | succ k ih =>
    rw [lotteryTrunc]
    let p := lotteryCalendar r hr π
    have hsplit (a : State) : quittingWeight p n a *
        (if a = live then lotteryTrunc r hr π i k (n+1) else r a i) =
        (if a = live then 0 else quittingWeight p n a * r a i) +
        (if a = live then quittingWeight p n a * lotteryTrunc r hr π i k (n+1) else 0) := by
      split_ifs <;> ring
    change (∑ a : State, quittingWeight p n a *
      (if a = live then lotteryTrunc r hr π i k (n+1) else r a i)) =
      (∑ a : State, quittingPartialMass p n (k+1) a * r a i) +
        quittingSurvival p n (k+1) * r live i
    have hsingle : (∑ a : State, if a = live then quittingWeight p n a *
        lotteryTrunc r hr π i k (n+1) else 0) =
        quittingWeight p n live * lotteryTrunc r hr π i k (n+1) := by
      rw [Finset.sum_eq_single live (fun a _ ha ↦ ite_eq_right ha) (by simp), ite_eq_left rfl]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hsingle, ih]
    simp only [quittingPartialMass_succ_left, quittingSurvival_succ_left, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have he (a : State) : (if a = live then 0 else quittingWeight p n a) * r a i =
        if a = live then 0 else quittingWeight p n a * r a i := by
      split_ifs <;> simp
    simp_rw [he]
    unfold p live
    ring

theorem lottery_total_sum_reward (π : (G).Profile) (i : Player) (N : ℕ) (h : (G).History) :
    UniformBounds.total π i N h =
      ∑ k ∈ Finset.range N, ∫ ω, (G).stageReward i (ω k) ∂(G).lawFrom h π := by
  by_cases hN : N = 0
  · subst N
    simp
  · have hh := UniformBounds.average_total π i N h
    rw [Game.expectedAverageFrom, BoundedPayoffs.Process.expectedAverage_eq] at hh
    have he : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN)
    exact (mul_right_inj' he).mp hh.symm

theorem lotteryTrunc_converges (π : (G).Profile) (i : Player) (n : ℕ) :
    Tendsto (fun k ↦ lotteryTrunc r hr π i k n) atTop
      (𝓝 ((G).expectedPathLiminfFrom (lotteryLiveHistory r hr n) π i)) := by
  apply (tendsto_congr (fun k ↦ ?_)).2 (lottery_expected_reward_converges r hr π
    (lotteryLiveHistory r hr n) i)
  rw [lotteryTrunc_delta, lotteryDelta, lottery_total_sum_reward, lottery_total_sum_reward,
    Finset.sum_range_succ, add_sub_cancel_left]

theorem lottery_value (hrlive : ∀ i, r live i = if i=0 then 1 else 0)
    (π : (G).Profile) (n : ℕ) (i : Player) :
    (G).expectedPathLiminfFrom (lotteryLiveHistory r hr n) π i =
      quittingTerminalPayoff r (lotteryCalendar r hr π) n i := by
  let p := lotteryCalendar r hr π
  have hm := tendsto_finsetSum (Finset.univ : Finset State)
    (fun a _ ↦ (quittingMass_limit p n a).mul_const (r a i))
  have hs := tendsto_finsetSum (Finset.univ : Finset State) (fun a _ ↦ quittingMass_limit p n a)
  have hlim := hm.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul_const (r live i))
  apply tendsto_nhds_unique (lotteryTrunc_converges r hr π i n)
  apply (tendsto_congr (fun k ↦ ?_)).2 hlim
  rw [lotteryTrunc_formula r hr π i hrlive]
  change _ = _ + (1 - ∑ a : State, quittingPartialMass p n k a) * r live i
  rw [quittingPartialMass_sum]
  ring

#print axioms lotteryPMF_win
#print axioms lottery_revise_calendar
#print axioms lottery_eventually_constant
#print axioms lottery_expected_converges
#print axioms lottery_value

end
end Cardozo
