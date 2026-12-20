module

public import DiscountedPayoffBridge

/-! Shift Cardozo's five-player quitting game by its perpetual reward vector,
making the live reward zero. History correspondence and payoff comparison
are proved for arbitrary behavioral profiles, with no reachability restriction. -/

@[expose] public section

open StochasticGame DeterministicGame MeasureTheory ProbabilityTheory Filter BoundedPayoffs
open scoped Classical Topology ENNReal

namespace Cardozo

noncomputable section

def signedPrize (s : State) (i : Player) : ℝ := prize s i - prize live i

abbrev signedGame := ordinaryQuittingGame signedPrize

set_option allowUnsafeReducibility true in
attribute [local reducible] game ordinaryQuittingGame

/-- Feasibility is invariant under the change of reward. -/
theorem signed_feasible_iff (xs : List game.Stage) (s : State) :
    Game.RawHistory.feasiblePast game xs s ↔
      Game.RawHistory.feasiblePast signedGame xs s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Game.RawHistory.feasiblePast
    have hfirst : Game.RawHistory.initialState game ⟨xs, s⟩ =
        Game.RawHistory.initialState signedGame ⟨xs, s⟩ := by
      cases xs <;> rfl
    rw [hfirst, ih]
    rfl

/-- Retain the full public actions and states, changing only the game index. -/
def signedHistory (h : game.History) : signedGame.History :=
  ⟨⟨h.past, h.current⟩, (signed_feasible_iff h.past h.current).mp h.2⟩

def unsignedHistory (h : signedGame.History) : game.History :=
  ⟨⟨h.past, h.current⟩, (signed_feasible_iff h.past h.current).mpr h.2⟩

@[simp] theorem signed_unsigned_history (h : signedGame.History) :
    signedHistory (unsignedHistory h) = h := by
  cases h with
  | mk h hh => cases h; rfl

@[simp] theorem unsigned_signed_history (h : game.History) :
    unsignedHistory (signedHistory h) = h := by
  cases h with
  | mk h hh => cases h; rfl

@[simp] theorem signedHistory_initialState (h : game.History) :
    (signedHistory h).initialState = h.initialState := by
  rcases h with ⟨⟨xs, s⟩, hh⟩
  cases xs <;> rfl

def signedNext (h : signedGame.History) (a : signedGame.JointAction h.current) :
    signedGame.History :=
  h.extend a (nextState h.current a) (by
    change PMF.pure (nextState h.current a) (nextState h.current a) ≠ 0
    simp)

@[simp] theorem signedHistory_next (h : game.History) (a : game.JointAction h.current) :
    signedNext (signedHistory h) a = signedHistory (nextHistory h a) := by rfl

def unsignedProfile (σ : signedGame.Profile) : game.Profile :=
  fun i h ↦ σ i (signedHistory h)

def signedDeviation (i : Player) (τ : game.Strategy i) : signedGame.Strategy i :=
  fun h ↦ τ (unsignedHistory h)

theorem unsigned_revise (σ : signedGame.Profile) (i : Player) (τ : game.Strategy i) :
    unsignedProfile (signedGame.revise σ i (signedDeviation i τ)) =
      game.revise (unsignedProfile σ) i τ := by
  funext j h
  by_cases hj : j = i
  · subst j
    unfold unsignedProfile
    rw [Game.revise_same, Game.revise_same]
    change τ (unsignedHistory (signedHistory h)) = τ h
    rw [unsigned_signed_history]
  · simp [unsignedProfile, Game.revise_other, hj]

theorem signed_joint_eq (σ : signedGame.Profile) (h : game.History)
    (a : game.JointAction h.current) :
    signedGame.jointPMF σ (signedHistory h) a =
      game.jointPMF (unsignedProfile σ) h a := by
  rw [Game.jointPMF_apply, Game.jointPMF_apply]
  rfl

theorem signed_continuation_eq (h : signedGame.History) (a : signedGame.JointAction h.current)
    (f : signedGame.History → ℝ) :
    (∑ t, (signedGame.transition h.current a t).toReal *
      feasibleContinuation signedGame h f a t) = f (signedNext h a) := by
  rw [Finset.sum_eq_single (nextState h.current a)]
  · have hs : signedGame.transition h.current a (nextState h.current a) = 1 := by
      change PMF.pure (nextState h.current a) (nextState h.current a) = 1
      simp
    have hp : signedGame.transition h.current a (nextState h.current a) ≠ 0 := by
      rw [hs]
      exact one_ne_zero
    rw [feasibleContinuation, dite_eq_left hp, hs, ENNReal.toReal_one, one_mul]
    rfl
  · intro t _ hne
    change (PMF.pure (nextState h.current a) t).toReal * _ = 0
    rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
  · simp

theorem signed_total_step (σ : signedGame.Profile) (i : Player) (n : ℕ)
    (h : signedGame.History) :
    UniformBounds.total σ i (n+1) h =
      ∑ a, (signedGame.jointPMF σ h a).toReal *
        (signedPrize h.current i + UniformBounds.total σ i n (signedNext h a)) := by
  rw [UniformBounds.total_succ, UniformBounds.step]
  simp only [signed_continuation_eq]
  apply Finset.sum_congr
  · ext a
    simp
  · intro a _
    rfl

/-- Finite cumulative rewards shift by the length times the player's constant. -/
theorem signed_total_eq (σ : signedGame.Profile) (i : Player) (n : ℕ)
    (h : game.History) :
    UniformBounds.total σ i n (signedHistory h) =
      UniformBounds.total (unsignedProfile σ) i n h - (n : ℝ) * prize live i := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [signed_total_step, total_step, Nat.cast_succ]
    simp_rw [signedHistory_next, signed_joint_eq, ih]
    change (∑ a, (game.jointPMF (unsignedProfile σ) h a).toReal *
      (prize h.current i - prize live i +
        (UniformBounds.total (unsignedProfile σ) i n (nextHistory h a) -
          (n : ℝ) * prize live i))) = _
    simp_rw [show ∀ x : ℝ, prize h.current i - prize live i +
        (x - (n : ℝ) * prize live i) = (prize h.current i + x) -
          ((n : ℝ) + 1) * prize live i from fun x ↦ by ring, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, joint_mass, one_mul]

theorem signed_average_eq (σ : signedGame.Profile) (i : Player) (n : ℕ)
    (h : game.History) (hn : 0 < n) :
    signedGame.expectedAverageFrom (signedHistory h) σ i n =
      game.expectedAverageFrom h (unsignedProfile σ) i n - prize live i := by
  rw [UniformBounds.average_total, UniformBounds.average_total, signed_total_eq]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- The signed game's state process is still eventually constant almost surely.
This one-step property uses the actual transition law. -/
theorem signed_ae_next_kernel (σ : signedGame.Profile) (x : signedGame.Turn) :
    ∀ᵐ y ∂signedGame.nextKernel σ x, y.1.current = nextState x.1.current x.2 := by
  rw [ae_iff_of_countable]
  intro y hy
  change (signedGame.nextTurn σ x).toMeasure {y} ≠ 0 at hy
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hy
  have hn := (signedGame.nextTurn_history_of_mem_support σ x y
    ((PMF.mem_support_iff _ _).2 hy)).2.1
  change (PMF.pure (nextState x.1.current x.2)) y.1.current ≠ 0 at hn
  by_contra hne
  exact hn (PMF.pure_apply_of_ne _ _ hne)

theorem signed_ae_adjacent (σ : signedGame.Profile) (h : signedGame.History) (n : ℕ) :
    ∀ᵐ ω ∂signedGame.lawFrom h σ,
      (ω (n+1)).1.current = nextState (ω n).1.current (ω n).2 := by
  let u : (Finset.Iic n → signedGame.Turn) × signedGame.Turn → Prop := fun z =>
    z.2.1.current = nextState (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1.current
      (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
  have hu : ∀ᵐ z ∂((signedGame.lawFrom h σ).map (Preorder.frestrictLe n) ⊗ₘ
      signedGame.turnKernel σ n), u z := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (Set.to_countable _).measurableSet
    · exact ae_of_all _ fun z => signed_ae_next_kernel σ (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  have he : (signedGame.lawFrom h σ).map (Preorder.frestrictLe n) ⊗ₘ
      signedGame.turnKernel σ n =
      (signedGame.lawFrom h σ).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [he] at hu
  exact ae_of_ae_map (by fun_prop) hu

theorem signed_all_profile_converges (σ : signedGame.Profile) :
    Transfer.HonestConvergence σ := by
  intro h i
  filter_upwards [ae_all_iff.2 (signed_ae_adjacent σ h)] with ω hs
  let ω' : ℕ → game.Turn := fun n ↦ ⟨unsignedHistory (ω n).1, (ω n).2⟩
  obtain ⟨s, he⟩ := convergent_states ω' hs
  have hr : Tendsto (fun n ↦ signedGame.stageReward i (ω n))
      atTop (𝓝 (signedPrize s i)) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    exact he.mono (fun n hn ↦ by
      change signedPrize (ω n).1.current i = signedPrize s i
      change (ω n).1.current = s at hn
      rw [hn])
  exact ⟨signedPrize s i, hr.cesaro⟩

theorem signed_expected_converges (h : signedGame.History) (σ : signedGame.Profile)
    (i : Player) :
    Tendsto (signedGame.expectedAverageFrom h σ i) atTop
      (𝓝 (signedGame.expectedPathLiminfFrom h σ i)) :=
  Transfer.of_ae_convergence (signedGame.rewardProcess i) (signedGame.lawFrom h σ)
    (signed_all_profile_converges σ h i)

theorem signed_path_eq (h : game.History) (σ : signedGame.Profile) (i : Player) :
    signedGame.expectedPathLiminfFrom (signedHistory h) σ i =
      game.expectedPathLiminfFrom h (unsignedProfile σ) i - prize live i := by
  apply tendsto_nhds_unique (signed_expected_converges (signedHistory h) σ i)
  apply Tendsto.congr' _ ((expected_converges h (unsignedProfile σ) i).sub tendsto_const_nhds)
  exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ (signed_average_eq σ i n h hn).symm

theorem signed_expected_liminf_eq (h : signedGame.History) (σ : signedGame.Profile)
    (i : Player) :
    signedGame.liminfExpectedFrom h σ i = signedGame.expectedPathLiminfFrom h σ i :=
  (signed_expected_converges h σ i).liminf_eq

theorem signed_expected_limsup_eq (h : signedGame.History) (σ : signedGame.Profile)
    (i : Player) :
    signedGame.limsupExpectedFrom h σ i = signedGame.expectedPathLiminfFrom h σ i :=
  (signed_expected_converges h σ i).limsup_eq

theorem signed_discounted_eq (h : game.History) (σ : signedGame.Profile) (i : Player)
    {rate : ℝ} (hrate : 0 < rate) (hrate' : rate < 1) :
    signedGame.expectedDiscountedFrom (signedHistory h) σ i rate =
      game.expectedDiscountedFrom h (unsignedProfile σ) i rate - prize live i := by
  unfold Game.expectedDiscountedFrom
  rw [Process.expected_abel_identity _ _ hrate hrate',
    Process.expected_abel_identity _ _ hrate hrate']
  change (∑' n, abelWeight rate n *
    signedGame.expectedAverageFrom (signedHistory h) σ i (n+1)) = _
  simp_rw [signed_average_eq σ i _ h (Nat.succ_pos _), mul_sub]
  have hA : Summable (fun n : ℕ ↦ abelWeight rate n *
      game.expectedAverageFrom h (unsignedProfile σ) i (n+1)) :=
    summable_abel_mul_of_bound hrate hrate'
      (fun n ↦ game.norm_expectedAverageFrom_le h (unsignedProfile σ) i (n+1))
  have hw := hasSum_abelWeight hrate hrate'
  rw [hA.tsum_sub (hw.summable.mul_right _), tsum_mul_right, hw.tsum_eq, one_mul]
  rfl

/-- Actual incentive inequalities at a given history survive translation,
for each of the six evaluation criteria. -/
theorem unsigned_incentives (e : EvaluationCriterion) (h : game.History)
    (σ : signedGame.Profile) (ε : ℝ)
    (hs : signedGame.IncentivesAt e (signedHistory h) σ ε) :
    game.IncentivesAt e h (unsignedProfile σ) ε := by
  have hcesaro (hs : signedGame.CesaroAt (signedHistory h) σ ε) :
      game.CesaroAt h (unsignedProfile σ) ε := by
    obtain ⟨N,hN,hreg⟩ := hs
    refine ⟨N,hN,?_⟩
    intro n hn i τ
    have h := hreg n hn i (signedDeviation i τ)
    rw [signed_average_eq _ _ _ _ (by omega), signed_average_eq _ _ _ _ (by omega),
      unsigned_revise] at h
    linarith only [h]
  have hdiscounted (hs : signedGame.DiscountedAt (signedHistory h) σ ε) :
      game.DiscountedAt h (unsignedProfile σ) ε := by
    obtain ⟨r,hr,hr',hreg⟩ := hs
    refine ⟨r,hr,hr',?_⟩
    intro rate hpos hle i τ
    have hx := hreg rate hpos hle i (signedDeviation i τ)
    rw [signed_discounted_eq _ _ _ hpos (hle.trans_lt hr'),
      signed_discounted_eq _ _ _ hpos (hle.trans_lt hr'), unsigned_revise] at hx
    linarith only [hx]
  cases e with
  | cesaro => exact hcesaro hs
  | discounted => exact hdiscounted hs
  | joint => exact ⟨hcesaro hs.1, hdiscounted hs.2⟩
  | pathLiminf =>
    intro i τ
    have hx := hs i (signedDeviation i τ)
    change signedGame.expectedPathLiminfFrom _ _ _ ≤
      signedGame.expectedPathLiminfFrom _ _ _ + _ at hx
    rw [signed_path_eq, signed_path_eq, unsigned_revise] at hx
    exact by
      change game.expectedPathLiminfFrom _ _ _ ≤ game.expectedPathLiminfFrom _ _ _ + _
      linarith only [hx]
  | expectedLiminf =>
    intro i τ
    have hx := hs i (signedDeviation i τ)
    change signedGame.liminfExpectedFrom _ _ _ ≤ signedGame.liminfExpectedFrom _ _ _ + _ at hx
    rw [signed_expected_liminf_eq, signed_expected_liminf_eq,
      signed_path_eq, signed_path_eq, unsigned_revise] at hx
    change game.liminfExpectedFrom _ _ _ ≤ game.liminfExpectedFrom _ _ _ + _
    rw [expected_liminf_eq, expected_liminf_eq]
    linarith only [hx]
  | mean =>
    intro i
    obtain ⟨L,hL,hreg⟩ := hs i
    have hL' := tendsto_nhds_unique hL (signed_expected_converges (signedHistory h) σ i)
    refine ⟨_, expected_converges h (unsignedProfile σ) i, ?_⟩
    intro τ
    have hx := hreg (signedDeviation i τ)
    rw [signed_expected_limsup_eq, hL', signed_path_eq, signed_path_eq, unsigned_revise] at hx
    rw [expected_limsup_eq]
    linarith only [hx]

/-- One signed recursive quitting game refutes all six subgame-perfect
approximate equilibrium questions. Its live payoff is zero. -/
theorem signed_recursive_of_no_path (hno : NoPathProfile) :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ),
      0 < ε ∧ r (fun _ ↦ false) = 0 ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        ¬ (ordinaryQuittingGame r).SubgameFrom e (fun _ ↦ false) σ ε := by
  refine ⟨signedPrize,tolerance/2,half_tolerance_pos,?_,?_⟩
  · funext i
    exact sub_self _
  · intro e σ hs
    apply hno (unsignedProfile σ)
    apply path_of_prescribed (e := e) _ half_tolerance_pos.le
    intro h hh
    exact unsigned_incentives e h σ _ (hs _ ((signedHistory_initialState h).trans hh))

#print axioms signed_recursive_of_no_path

end
end Cardozo
