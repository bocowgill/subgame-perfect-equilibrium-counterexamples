module

public import TerminalPayoffRecursion
public import ExtendedQuestions

/-! Uniform normalized-discount incentives imply the same terminal incentive
bound in Cardozo's absorbing game. The convergence is for each fixed profile,
history and deviation. No interchange of a supremum and limit is required. -/

@[expose] public section

open StochasticGame Filter BoundedPayoffs
open scoped Topology

namespace Cardozo

noncomputable section

/-- Every fixed behavioral profile's normalized discounted continuation payoff
approaches its expected terminal payoff as the positive rate vanishes. -/
theorem discounted_close (h : game.History) (σ : game.Profile) (i : Player)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ rate₀ : ℝ, 0 < rate₀ ∧ rate₀ < 1 ∧ ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
      ‖game.expectedDiscountedFrom h σ i rate - game.expectedPathLiminfFrom h σ i‖ ≤ δ := by
  let L := game.expectedPathLiminfFrom h σ i
  let x (n : ℕ) := game.expectedAverageFrom h σ i (n+1) - L
  have hx (n : ℕ) : ‖x n‖ ≤ 2*game.rewardBound := by
    change ‖game.expectedAverageFrom h σ i (n+1) - L‖ ≤ _
    have hA := game.norm_expectedAverageFrom_le h σ i (n+1)
    have hL : ‖L‖ ≤ game.rewardBound := game.norm_expectedPathLiminfFrom_le h σ i
    exact (norm_sub_le _ _).trans (by linarith only [hA,hL])
  have hd2 : 0 < δ/2 := by linarith
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp (expected_converges h σ i) (δ/2) hd2
  have ht (n : ℕ) (hn : K ≤ n) : ‖x n‖ ≤ δ/2 := by
    have hh := hK (n+1) (by omega : K ≤ n+1)
    exact (by simpa [Real.dist_eq, Real.norm_eq_abs, x, L] using hh : ‖x n‖ < δ/2).le
  obtain ⟨r₀,hr₀,hr₀',hbound⟩ := exists_abel_mixture_norm_bound
    (B := 2*game.rewardBound) hd2 K
  refine ⟨r₀,hr₀,hr₀',fun r hr hle ↦ ?_⟩
  have hr' : r < 1 := hle.trans_lt hr₀'
  have hmix := hbound r hr hle x hx ht
  have hA : Summable (fun n : ℕ ↦ abelWeight r n * game.expectedAverageFrom h σ i (n+1)) :=
    summable_abel_mul_of_bound hr hr' (fun n ↦ game.norm_expectedAverageFrom_le h σ i (n+1))
  have hw := hasSum_abelWeight hr hr'
  have hL := hw.summable.mul_right L
  have heq : (∑' n, abelWeight r n * x n) = game.expectedDiscountedFrom h σ i r - L := by
    simp only [x, mul_sub]
    rw [hA.tsum_sub hL, tsum_mul_right, hw.tsum_eq, one_mul]
    exact congrArg (· - L) ((game.rewardProcess i).expected_abel_identity
      (game.lawFrom h σ) hr hr').symm
  rw [heq] at hmix
  have hh : 2*(δ/2) = δ := by ring
  exact hh ▸ hmix

/-- A single profile that deters all deviations at all sufficiently small
rates at a history also deters them under the expected terminal evaluation. -/
theorem path_of_discountedAt {h : game.History} {σ : game.Profile} {ε : ℝ}
    (hdisc : game.DiscountedAt h σ ε) :
    ∀ (i : Player) (τ : game.Strategy i),
      game.expectedPathLiminfFrom h (game.revise σ i τ) i ≤
        game.expectedPathLiminfFrom h σ i + ε := by
  intro i τ
  by_contra! hbad
  let δ := (game.expectedPathLiminfFrom h (game.revise σ i τ) i -
    game.expectedPathLiminfFrom h σ i - ε)/3
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hbad]
  obtain ⟨r₀,hr₀,_,hreg⟩ := hdisc
  obtain ⟨r₁,hr₁,_,hdev⟩ := discounted_close h (game.revise σ i τ) i hδ
  obtain ⟨r₂,hr₂,_,hhon⟩ := discounted_close h σ i hδ
  let r := min r₀ (min r₁ r₂)
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  have hdevnorm := hdev r hr ((min_le_right _ _).trans (min_le_left _ _))
  have hhonnorm := hhon r hr ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.norm_eq_abs] at hdevnorm hhonnorm
  have hdev' := abs_le.mp hdevnorm
  have hhon' := abs_le.mp hhonnorm
  have hreg' := hreg r hr (min_le_left _ _) i τ
  dsimp [δ] at hδ hdev' hhon'
  linarith only [hδ,hdev'.1,hhon'.2,hreg']

/-- Each of the six historywise criteria implies the pathwise-liminf incentive
bound in this particular game. -/
theorem path_of_criterion (e : EvaluationCriterion) {h : game.History}
    {σ : game.Profile} {ε : ℝ} (he : game.IncentivesAt e h σ ε) :
    ∀ (i : Player) (τ : game.Strategy i),
      game.expectedPathLiminfFrom h (game.revise σ i τ) i ≤
        game.expectedPathLiminfFrom h σ i + ε := by
  cases e with
  | cesaro =>
    intro i τ
    obtain ⟨N,_,hN⟩ := he
    exact le_of_tendsto_of_tendsto (expected_converges h (game.revise σ i τ) i)
      ((expected_converges h σ i).add tendsto_const_nhds)
      ((eventually_ge_atTop N).mono fun n hn ↦ hN n hn i τ)
  | discounted => exact path_of_discountedAt he
  | joint => exact path_of_discountedAt he.2
  | pathLiminf => exact he
  | expectedLiminf =>
    intro i τ
    have h := he i τ
    change game.liminfExpectedFrom _ _ _ ≤ game.liminfExpectedFrom _ _ _ + _ at h
    simpa only [expected_liminf_eq] using h
  | mean =>
    intro i τ
    obtain ⟨L,hL,hτ⟩ := he i
    have hL' := tendsto_nhds_unique hL (expected_converges h σ i)
    simpa only [expected_limsup_eq,hL'] using hτ τ

set_option allowUnsafeReducibility true in
attribute [local reducible] game

/-- Any feasible history whose current state is live must have started live.
An already permanent state cannot move back to the live state. -/
theorem live_initial_of_live (h : game.History) (hh : h.current = live) :
    h.initialState = live := by
  refine (Game.History.induction (motive := fun h : game.History ↦
    h.current = live → h.initialState = live) h ?_ ?_) hh
  · intro s hs
    exact hs
  · intro h a s hp ih hs
    have hs' : s = nextState h.current a := by
      by_contra hn
      apply hp
      change PMF.pure (nextState h.current a) s = 0
      exact PMF.pure_apply_of_ne _ _ hn
    have hl : h.current = live := by
      by_contra hn
      have hperm := next_permanent hn a
      change s = live at hs
      exact hn (hperm ▸ (hs'.symm.trans hs))
    rw [Game.History.initialState_extend]
    exact ih hl

/-- The all-history terminal bound follows even if the continuation tests
are imposed only at feasible histories rooted at the prescribed live state.
At other histories the current state is permanent and the payoff is fixed. -/
theorem path_of_prescribed {e : EvaluationCriterion} {σ : game.Profile} {ε : ℝ}
    (hs : game.SubgameFrom e live σ ε) (hε : 0 ≤ ε) :
    game.SubgameLongRun .pathLiminf σ ε := by
  intro h i τ
  by_cases hl : h.current = live
  · exact path_of_criterion e (hs h (live_initial_of_live h hl)) i τ
  · change game.expectedPathLiminfFrom h (game.revise σ i τ) i ≤
      game.expectedPathLiminfFrom h σ i + ε
    rw [payoff_permanent _ _ _ hl, payoff_permanent _ _ _ hl]
    linarith

#print axioms discounted_close
#print axioms path_of_discountedAt
#print axioms path_of_prescribed

end
end Cardozo
