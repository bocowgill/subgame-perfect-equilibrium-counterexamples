module

public import PeriodicProfileExtraction
public import PreliminaryCalendarBounds
public import SmallPairCalendarBridge
public import MarkedIntervals
public import DiscountedPayoffBridge
public import StationaryNashCounterexample
public import SignedRecursiveCounterexample
public import UnitPrizeCounterexample
public import TerminalQuittingGames
public import QualitativeCounterexamples
public import DeterministicQualitativeCounterexamples

@[expose] public section

/-! # Negative answers to all eight stochastic-game subgame-perfection questions

The counterexample is the five-player instance of Proposition 3 of Marcos Cardozo,
*Subgame perfect equilibria in finite quitting games*, arXiv:2612.27767v1, Appendix C.
The exact game and a reconstruction of the proof appear in the preceding modules.
The conclusions use the original Formal Conjectures game API and quantify over all
behavioral profiles and unilateral behavioral deviations.
-/

namespace Cardozo

open Filter StochasticGame
open scoped BigOperators Topology Classical

noncomputable section

/-- No unrestricted behavioral profile satisfies the pathwise-liminf subgame
incentives at the positive tolerance `tolerance / 2` in the explicit game. -/
theorem no_path_profile : NoPathProfile := by
  intro σ hr
  obtain ⟨D,k,hk,hper,hproper,hopposing⟩ := actual_periodic σ hr
  obtain ⟨M,hM⟩ := D.periodic_label_bound hk (fun t ↦ (hper t).2.1)
    (fun t ↦ (hper t).2.2)
  have hbound : ∀ t i, |D.u t i| ≤ M := fun t i ↦ (hM t i).1
  have upper0 := D.upper_zero_proper M hbound hproper
  obtain ⟨H,beta,P⟩ := D.periodic_prelim_bounds hk (fun t ↦ (hper t).1)
    (fun t ↦ (hper t).2.1) M hM upper0 hproper hopposing
  have hsmall := fun t ↦ D.small_core_disj t (P.small t)
  have hh : ∀ t, D.p t 0 < 0.0001 := fun t ↦ (P.maxH t).trans_lt P.hH
  have low2 (t : ℕ) : -0.000102 ≤ D.u t 2 := by
    linarith only [P.low2 t, P.hbeta]
  have upper2 (t : ℕ) : D.u t 2 ≤ 1.005 := by
    have h := (D.payoff_bounds_proper M hbound hproper t 2).2
    have hQ : upperQ (2 : Player) = 201/200 := by rfl
    rw [hQ] at h
    norm_num at h ⊢
    exact h
  have he : smallE = 2*tolerance := by norm_num [smallE, highError, tolerance]
  have gap (t : ℕ) (i : Player) (hi : i ≠ 0) :
      quitValue (D.p t) i - waitValue (D.p t) i (D.u (t+1) i) ≤ 300*smallE := by
    have h := P.advCore t i hi
    unfold Calendar.adv at h
    linarith only [h]
  have link (t : ℕ) : D.u t 4 ≤ 12*D.u t 0+2*D.u t 2+0.0003041 := by
    linarith only [P.link t, P.hH, P.hbeta]
  have smallPair := D.small_pair_of_periodic hk
    (fun t ↦ ⟨(hper t).1,(hper t).2.1⟩) hproper hh P.safe gap
    (by rw [he]; exact P.low1) (by rw [he]; exact P.low3) low2 upper2 hsmall link
  have markBounds : Calendar.MarkBounds D :=
    ⟨hh, P.safe, P.low0, upper0, P.low1, low2, P.low3, P.low4, hproper, smallPair⟩
  have r3 := D.marked_participation_bound markBounds
  exact D.final_contradiction hproper M hbound hsmall
    (fun t ↦ ⟨by linarith only [P.low1 t], by linarith only [P.low3 t],
      by linarith only [P.low4 t]⟩) hh P.safe r3

/-- Negative answer to `StochasticSubgamePerfect.uniform_equilibrium`. -/
theorem uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasUniformPayoffs (fun ε σ ↦ G.SubgameUniform σ ε)) :=
  not_uniform_equilibrium no_path_profile

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_uniform_equilibrium`. -/
theorem finite_memory_uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasUniformPayoffs
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameUniform σ ε)) :=
  not_finite_memory_uniform_equilibrium no_path_profile

/-- Negative answer to `StochasticSubgamePerfect.path_liminf_equilibrium`. -/
theorem path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .pathLiminf
        (fun ε σ ↦ G.SubgameLongRun .pathLiminf σ ε)) :=
  not_path_liminf_equilibrium no_path_profile

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_path_liminf_equilibrium`. -/
theorem finite_memory_path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .pathLiminf
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameLongRun .pathLiminf σ ε)) :=
  not_finite_memory_path_liminf_equilibrium no_path_profile

/-- Negative answer to `StochasticSubgamePerfect.expected_liminf_equilibrium`. -/
theorem expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .expectedLiminf
        (fun ε σ ↦ G.SubgameLongRun .expectedLiminf σ ε)) :=
  not_expected_liminf_equilibrium no_path_profile

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_expected_liminf_equilibrium`. -/
theorem finite_memory_expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .expectedLiminf
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameLongRun .expectedLiminf σ ε)) :=
  not_finite_memory_expected_liminf_equilibrium no_path_profile

/-- Negative answer to `StochasticSubgamePerfect.limiting_mean_equilibrium`. -/
theorem limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasMeanPayoffs (fun ε σ ↦ G.SubgameMean σ ε)) :=
  not_limiting_mean_equilibrium no_path_profile

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_limiting_mean_equilibrium`. -/
theorem finite_memory_limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasMeanPayoffs (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameMean σ ε)) :=
  not_finite_memory_limiting_mean_equilibrium no_path_profile

#print axioms no_path_profile
#print axioms uniform_equilibrium_false
#print axioms finite_memory_uniform_equilibrium_false
#print axioms path_liminf_equilibrium_false
#print axioms finite_memory_path_liminf_equilibrium_false
#print axioms expected_liminf_equilibrium_false
#print axioms finite_memory_expected_liminf_equilibrium_false
#print axioms limiting_mean_equilibrium_false
#print axioms finite_memory_limiting_mean_equilibrium_false

end
end Cardozo

/-! Additional applications to the variants in we-solve Econ-1(a)--(d). -/

namespace Cardozo

open StochasticGame

/-- One ordinary quitting game with the fixed perpetual reward vector
(1,-1,-1,-1,-1) is a counterexample for every evaluation criterion. -/
theorem ordinary_quitting_counterexample :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ),
      0 < ε ∧ r (fun _ ↦ false) = (fun i ↦ if i = 0 then 1 else -1) ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        ¬ (ordinaryQuittingGame r).SubgameFrom e (fun _ ↦ false) σ ε := by
  refine ⟨prize,tolerance/2,half_tolerance_pos,?_,?_⟩
  · funext i
    change prize live i = _
    unfold prize prizeQ
    rw [ite_eq_left rfl]
    by_cases hi : i = 0 <;> norm_num [hi]
  · intro e σ hs
    change game.SubgameFrom e live σ (tolerance/2) at hs
    exact no_path_profile σ (path_of_prescribed hs half_tolerance_pos.le)

/-- One fixed five-player game, prescribed start, and positive tolerance
exclude all six continuation criteria even for unrestricted profiles. -/
theorem common_counterexample_all_criteria :
    ∃ (G : Game (Fin 5) (Fin 5 → Bool)) (s₀ : Fin 5 → Bool) (ε : ℝ),
      0 < ε ∧ ∀ (e : EvaluationCriterion) (σ : G.Profile), ¬ G.SubgameFrom e s₀ σ ε := by
  refine ⟨game, live, tolerance/2, half_tolerance_pos, fun e σ hs ↦ ?_⟩
  exact no_path_profile σ (path_of_prescribed hs half_tolerance_pos.le)

/-- No one of the six evaluations has universal all-start subgame-perfect
payoff existence in any of the five profile classes. -/
theorem all_start_criteria_false (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs e kind) := by
  intro hex
  obtain ⟨G,s,ε,hε,hno⟩ := common_counterexample_all_criteria
  obtain ⟨v,hv⟩ := hex (Fin 5) (Fin 5 → Bool) G
  obtain ⟨σ,_,_,hh⟩ := hv ε hε
  exact hno e σ (fun h _ ↦ hh h)

/-- The same universal existence questions fail when payoff approximation and
subgame incentives are required only from a prescribed initial state. -/
theorem prescribed_start_criteria_false (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e kind s) := by
  intro hex
  obtain ⟨G,s,ε,hε,hno⟩ := common_counterexample_all_criteria
  obtain ⟨v,hv⟩ := hex (Fin 5) (Fin 5 → Bool) G s
  obtain ⟨σ,_,_,hh⟩ := hv ε hε
  exact hno e σ hh

/-- Uniform normalized-discount subgame-perfect payoffs, unrestricted profiles. -/
theorem discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .unrestricted) :=
  all_start_criteria_false .discounted .unrestricted

/-- Uniform normalized-discount subgame-perfect payoffs, clocked finite memory. -/
theorem finite_memory_discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .finiteMemory) :=
  all_start_criteria_false .discounted .finiteMemory

/-- Joint Cesàro--discounted subgame-perfect payoffs, one unrestricted profile
and one target at each tolerance, uniformly over both evaluations. -/
theorem joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .unrestricted) :=
  all_start_criteria_false .joint .unrestricted

/-- Joint Cesàro--discounted subgame-perfect payoffs, clocked finite memory. -/
theorem finite_memory_joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .finiteMemory) :=
  all_start_criteria_false .joint .finiteMemory

/-- Named stationary and Markov instances of the two general refutations. -/
theorem stationary_all_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs e .stationary) :=
  all_start_criteria_false e .stationary

theorem markov_all_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs e .markov) :=
  all_start_criteria_false e .markov

theorem stationary_prescribed_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e .stationary s) :=
  prescribed_start_criteria_false e .stationary

theorem markov_prescribed_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e .markov s) :=
  prescribed_start_criteria_false e .markov

theorem periodic_markov_prescribed_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e .periodicMarkov s) :=
  prescribed_start_criteria_false e .periodicMarkov

#print axioms stationary_all_start_false
#print axioms markov_all_start_false
#print axioms stationary_prescribed_start_false
#print axioms markov_prescribed_start_false
#print axioms periodic_markov_prescribed_start_false
#print axioms ordinary_quitting_counterexample
#print axioms common_counterexample_all_criteria
#print axioms all_start_criteria_false
#print axioms prescribed_start_criteria_false
#print axioms discounted_equilibrium_false
#print axioms finite_memory_discounted_equilibrium_false
#print axioms joint_equilibrium_false
#print axioms finite_memory_joint_equilibrium_false

/-! The twelve individually named stationary and Markov entries complete the
six-by-four table of all-start existence refutations. -/

theorem stationary_uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .cesaro .stationary) :=
  all_start_criteria_false .cesaro .stationary

theorem markov_uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .cesaro .markov) :=
  all_start_criteria_false .cesaro .markov

theorem stationary_path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .pathLiminf .stationary) :=
  all_start_criteria_false .pathLiminf .stationary

theorem markov_path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .pathLiminf .markov) :=
  all_start_criteria_false .pathLiminf .markov

theorem stationary_expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .expectedLiminf .stationary) :=
  all_start_criteria_false .expectedLiminf .stationary

theorem markov_expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .expectedLiminf .markov) :=
  all_start_criteria_false .expectedLiminf .markov

theorem stationary_limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .mean .stationary) :=
  all_start_criteria_false .mean .stationary

theorem markov_limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .mean .markov) :=
  all_start_criteria_false .mean .markov

theorem stationary_joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .stationary) :=
  all_start_criteria_false .joint .stationary

theorem markov_joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .markov) :=
  all_start_criteria_false .joint .markov

theorem stationary_discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .stationary) :=
  all_start_criteria_false .discounted .stationary

theorem markov_discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .markov) :=
  all_start_criteria_false .discounted .markov

#print axioms stationary_uniform_equilibrium_false
#print axioms markov_uniform_equilibrium_false
#print axioms stationary_path_liminf_equilibrium_false
#print axioms markov_path_liminf_equilibrium_false
#print axioms stationary_expected_liminf_equilibrium_false
#print axioms markov_expected_liminf_equilibrium_false
#print axioms stationary_limiting_mean_equilibrium_false
#print axioms markov_limiting_mean_equilibrium_false
#print axioms stationary_joint_equilibrium_false
#print axioms markov_joint_equilibrium_false
#print axioms stationary_discounted_equilibrium_false
#print axioms markov_discounted_equilibrium_false

theorem ordinary_stationary_counterexample :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ), 0 < ε ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        (ordinaryQuittingGame r).WitnessKind .stationary σ →
        ¬ (ordinaryQuittingGame r).IncentivesAt e
          (Game.History.initial (fun _ ↦ false)) σ ε :=
  ordinary_stationary_counterexample_of_no_path no_path_profile

theorem ordinary_stationary_existence_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), ∃ v : I → ℝ, ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.WitnessKind .stationary σ ∧ G.ApproximationAt e s σ v ε ∧
          G.IncentivesAt e (Game.History.initial s) σ ε) :=
  ordinary_stationary_existence_false_of_no_path no_path_profile e

theorem signed_recursive_counterexample :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ),
      0 < ε ∧ r (fun _ ↦ false) = 0 ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        ¬ (ordinaryQuittingGame r).SubgameFrom e (fun _ ↦ false) σ ε :=
  signed_recursive_of_no_path no_path_profile

theorem unit_prize_uniform_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S), DeterministicGame.HasDeterministicTransitions G →
      DeterministicGame.HasUnitPrize G → G.HasEvaluationPayoffs .cesaro .unrestricted) :=
  unit_prize_uniform_false_of_no_path no_path_profile

#print axioms ordinary_stationary_counterexample
#print axioms ordinary_stationary_existence_false
#print axioms signed_recursive_counterexample
#print axioms unit_prize_uniform_false

theorem terminal_quitting_spe_false :
    ¬ (∀ m : ℕ, 2 ≤ m → ∀ (r : (Fin m → Bool) → Fin m → ℝ) (ε : ℝ),
      0 < ε → ∃ p : QuittingCalendar m, QuittingTerminalSPE r p ε) :=
  terminal_quitting_spe_false_of_no_path_profile no_path_profile

#print axioms terminal_quitting_spe_false

theorem unit_prize_all_criteria_false (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S), DeterministicGame.HasDeterministicTransitions G →
      DeterministicGame.HasUnitPrize G → G.HasEvaluationPayoffs e kind) :=
  unit_prize_all_criteria_false_of_no_path no_path_profile e kind

#print axioms unit_prize_all_criteria_false

/-! Further qualitative-game applications at a prescribed initial state. -/

theorem binary_stage_prescribed_false
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), G.HasBinaryStateRewards → G.EventuallyConstantStates →
      G.HasPrescribedPayoffs e kind s) :=
  binary_stage_prescribed_false_of_no_path no_path_profile e kind

theorem buchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .buchi (good i)) s σ ε) :=
  buchi_spe_prescribed_false_of_no_path no_path_profile

theorem cobuchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .coBuchi (good i)) s σ ε) :=
  cobuchi_spe_prescribed_false_of_no_path no_path_profile

theorem two_priority_parity_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (priority : I → S → Fin 2), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .parity (priority i)) s σ ε) :=
  two_priority_parity_spe_prescribed_false_of_no_path no_path_profile

theorem reachability_safety_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop) (safety : I → Bool), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.QualitativeSPEFrom
        (fun i ↦ if safety i then .safety (good i) else .reachability (good i)) s σ ε) :=
  reachability_safety_spe_prescribed_false_of_no_path no_path_profile

#print axioms binary_stage_prescribed_false
#print axioms buchi_spe_prescribed_false
#print axioms cobuchi_spe_prescribed_false
#print axioms two_priority_parity_spe_prescribed_false
#print axioms reachability_safety_spe_prescribed_false

/-! Deterministic qualitative counterexamples with exactly seven players. -/

theorem det_binary_stage_prescribed_false
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.HasBinaryStateRewards → G.EventuallyConstantStates →
      G.HasPrescribedPayoffs e kind s) :=
  det_binary_stage_prescribed_false_of_no_path no_path_profile e kind

theorem det_buchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .buchi (good i)) s σ ε) :=
  det_buchi_spe_prescribed_false_of_no_path no_path_profile

theorem det_cobuchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .coBuchi (good i)) s σ ε) :=
  det_cobuchi_spe_prescribed_false_of_no_path no_path_profile

theorem det_two_priority_parity_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (priority : I → S → Fin 2), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .parity (priority i)) s σ ε) :=
  det_two_priority_parity_spe_prescribed_false_of_no_path no_path_profile

theorem det_reachability_safety_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop) (safety : I → Bool),
      Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G → G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.QualitativeSPEFrom
        (fun i ↦ if safety i then .safety (good i) else .reachability (good i)) s σ ε) :=
  det_reachability_safety_spe_prescribed_false_of_no_path no_path_profile

#print axioms det_binary_stage_prescribed_false
#print axioms det_buchi_spe_prescribed_false
#print axioms det_cobuchi_spe_prescribed_false
#print axioms det_two_priority_parity_spe_prescribed_false
#print axioms det_reachability_safety_spe_prescribed_false

end Cardozo
