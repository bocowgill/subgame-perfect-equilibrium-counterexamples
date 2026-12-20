module

public import CardozoAssemblyBase
public import CardozoPrelimAdapter
public import CardozoSmallPairBridge
public import CardozoMarked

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
