module

public import RationalPrizeDenominator
public import DeterministicQualitativeIncentives
public import DeterministicQualitativeObjectives
public import PerpetualPayoffShift
public import DeterministicGame.UnitPrizeGame

/-! Deterministic qualitative counterexamples from the two-player matching
gadget. The auxiliary incentives hold at all feasible exit histories of the
original live start, including histories of probability zero under a profile. -/

@[expose] public section

open StochasticGame DeterministicGame Filter
open scoped Classical Topology

namespace Cardozo

noncomputable section

private abbrev DGame := dqGame detQualM detQualCount
private abbrev DH := dqLiveHistory detQualM detQualCount
private abbrev DE := dqExitHistory detQualM detQualCount
private abbrev DC := dqCalendar detQualM detQualCount

/-- Tolerance allowing the two gadget approximation errors and the original
deviation gain. It is strictly below the normalized obstruction after scaling. -/
def detQualTolerance : ℝ :=
  qualitativeTolerance / (2*(1+4*(detQualM : ℝ)))

theorem detQualTolerance_pos : 0 < detQualTolerance :=
  div_pos qualitativeTolerance_pos (by positivity)

theorem detQualTolerance_scaled :
    (1+4*(detQualM : ℝ))*detQualTolerance = qualitativeTolerance/2 := by
  have hh : (1+4*(detQualM : ℝ)) ≠ 0 := by positivity
  unfold detQualTolerance
  field_simp

private theorem DplayerCard : Fintype.card DQPlayer = 7 := by
  simp [DQPlayer, Player]

private theorem Ddeterministic : HasDeterministicTransitions DGame :=
  fun s a ↦ ⟨dqNextState detQualM s a, rfl⟩

private theorem Dbinary : DGame.HasBinaryStateRewards := by
  classical
  refine ⟨fun i s ↦ decide (dqGood detQualM detQualCount i s), ?_⟩
  intro i s a
  change dqPrize detQualM detQualCount i s = _
  by_cases hg : dqGood detQualM detQualCount i s <;> simp [dqPrize,hg]

private theorem Deventual : DGame.EventuallyConstantStates :=
  fun h π ↦ dq_eventually_constant detQualM detQualCount π h

/-- Simultaneous matching-gadget incentive inequalities and source live
continuation inequalities would induce a normalized quitting-game SPE, which
the modified perpetual-payoff obstruction rules out. -/
private theorem no_Dpath (hno : NoPathProfile) (π : DGame.Profile)
    (hLive : ∀ (n : ℕ) (i : DQPlayer) (τ : DGame.Strategy i),
      DGame.expectedPathLiminfFrom (DH n) (DGame.revise π i τ) i ≤
        DGame.expectedPathLiminfFrom (DH n) π i + detQualTolerance)
    (hExit : ∀ (n : ℕ) (s : State) (hs : s ≠ live) (i : DQPlayer) (τ : DGame.Strategy i),
      DGame.expectedPathLiminfFrom (DE n s hs) (DGame.revise π i τ) i ≤
        DGame.expectedPathLiminfFrom (DE n s hs) π i + detQualTolerance) : False := by
  apply normalized_terminal_false_of_modified modifiedPrize modifiedPrize_live_eq modifiedPrize_exit_eq
    (modified_terminal_false_of_no_path hno) (DC π)
  intro n i q
  let B : ℝ := 2*(detQualM : ℝ)*detQualTolerance
  have hB : 0 ≤ B := mul_nonneg (by positivity : 0 ≤ 2*(detQualM : ℝ)) detQualTolerance_pos.le
  have hgadget (j : Player) (k : ℕ) (s : State) (hs : s ≠ live) :
      |DGame.expectedPathLiminfFrom (DE k s hs) π (.inl j) -
        normalizedPrize s j| ≤ B := by
    rw [← detQualCount_ratio]
    exact dq_gadget_error detQualM detQualCount π k s hs detQualTolerance
      detQualTolerance_pos.le (hExit k s hs) j (detQualCount_le s j)
  let τ := dqDeviation detQualM detQualCount i q
  let ρ := DGame.revise π (.inl i) τ
  have hhon := dq_live_close detQualM detQualCount π i B hB (hgadget i) n
  have hdev := dq_live_close detQualM detQualCount ρ i B hB
    (fun k s hs ↦ by
      rw [show DGame.expectedPathLiminfFrom (DE k s hs) ρ (.inl i) =
          DGame.expectedPathLiminfFrom (DE k s hs) π (.inl i) from
        dq_core_revise_gadget_path detQualM detQualCount π i τ (.inl i) k s hs]
      exact hgadget i k s hs) n
  have hcal : dqCalendar detQualM detQualCount ρ =
      quittingRevise (dqCalendar detQualM detQualCount π) i q :=
    dq_revise_calendar detQualM detQualCount π i q
  rw [hcal] at hdev
  change |DGame.expectedPathLiminfFrom (DH n) ρ (.inl i) -
    quittingTerminalPayoff normalizedPrize (quittingRevise (DC π) i q) n i| ≤ B at hdev
  change |DGame.expectedPathLiminfFrom (DH n) π (.inl i) -
    quittingTerminalPayoff normalizedPrize (DC π) n i| ≤ B at hhon
  have hreg := hLive n (.inl i) τ
  change DGame.expectedPathLiminfFrom (DH n) ρ (.inl i) ≤ _ at hreg
  have hsum : detQualTolerance + 2*B ≤ qualitativeTolerance := by
    dsimp only [B]
    have heq := detQualTolerance_scaled
    linarith only [heq,qualitativeTolerance_pos]
  linarith only [(abs_le.mp hdev).1,(abs_le.mp hhon).2,hreg,hsum]

/-- Uniform and long-run equilibrium payoff existence fails even in
eventually constant deterministic games with binary state rewards. -/
theorem det_binary_stage_prescribed_false_of_no_path (hno : NoPathProfile)
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), Fintype.card I = 7 → HasDeterministicTransitions G →
      G.HasBinaryStateRewards → G.EventuallyConstantStates →
      G.HasPrescribedPayoffs e kind s) := by
  intro hex
  obtain ⟨v,hv⟩ := hex DQPlayer (DQState detQualM) DGame dqLive DplayerCard Ddeterministic Dbinary Deventual
  obtain ⟨π,_,_,hs⟩ := hv detQualTolerance detQualTolerance_pos
  apply no_Dpath hno π
  · intro n i τ
    exact Game.path_of_criterion_of_convergence e
      (fun ρ j ↦ dq_expected_converges detQualM detQualCount ρ (DH n) j)
      (hs (DH n) (dqLiveHistory_initialState detQualM detQualCount n)) i τ
  · intro n s hn i τ
    exact Game.path_of_criterion_of_convergence e
      (fun ρ j ↦ dq_expected_converges detQualM detQualCount ρ (DE n s hn) j)
      (hs (DE n s hn) (dqExitHistory_initialState detQualM detQualCount n s hn)) i τ

/-- The payoff identities at every tested live and gadget history yield
the exact same pair of terminal incentive tests for each qualitative objective. -/
private theorem no_Dobjective (hno : NoPathProfile) (obj : DQPlayer → QualitativeObjective (DQState detQualM))
    (hv : ∀ (π : DGame.Profile) (h : DGame.History),
      (∀ z ∈ h.past, z.1 = none) → ∀ i,
      DGame.QualitativePayoffFrom (obj i) h π = DGame.expectedPathLiminfFrom h π i)
    (π : DGame.Profile) : ¬ DGame.QualitativeSPEFrom obj dqLive π detQualTolerance := by
  intro hs
  apply no_Dpath hno π
  · intro n i τ
    have he := hs (DH n) (dqLiveHistory_initialState detQualM detQualCount n) i τ
    rw [hv _ _ (dqLiveHistory_past_live detQualM detQualCount n),
      hv _ _ (dqLiveHistory_past_live detQualM detQualCount n)] at he
    exact he
  · intro n s hne i τ
    have he := hs (DE n s hne) (dqExitHistory_initialState detQualM detQualCount n s hne) i τ
    rw [hv _ _ (dqExitHistory_past_live detQualM detQualCount n s hne),
      hv _ _ (dqExitHistory_past_live detQualM detQualCount n s hne)] at he
    exact he

theorem det_buchi_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), Fintype.card I = 7 → HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .buchi (good i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex DQPlayer (DQState detQualM) DGame dqLive
    (dqGood detQualM detQualCount) DplayerCard Ddeterministic Deventual detQualTolerance detQualTolerance_pos
  exact no_Dobjective hno (fun i ↦ .buchi (dqGood detQualM detQualCount i))
    (fun π h _ i ↦ dq_buchi_value detQualM detQualCount π h i) π hπ

theorem det_cobuchi_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), Fintype.card I = 7 → HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .coBuchi (good i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex DQPlayer (DQState detQualM) DGame dqLive
    (dqGood detQualM detQualCount) DplayerCard Ddeterministic Deventual detQualTolerance detQualTolerance_pos
  exact no_Dobjective hno (fun i ↦ .coBuchi (dqGood detQualM detQualCount i))
    (fun π h _ i ↦ dq_cobuchi_value detQualM detQualCount π h i) π hπ

theorem det_two_priority_parity_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (priority : I → S → Fin 2), Fintype.card I = 7 → HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .parity (priority i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex DQPlayer (DQState detQualM) DGame dqLive
    (dqPriority detQualM detQualCount) DplayerCard Ddeterministic Deventual detQualTolerance detQualTolerance_pos
  exact no_Dobjective hno (fun i ↦ .parity (dqPriority detQualM detQualCount i))
    (fun π h _ i ↦ dq_parity_value detQualM detQualCount π h i) π hπ

theorem det_reachability_safety_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop) (safety : I → Bool),
      Fintype.card I = 7 → HasDeterministicTransitions G → G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.QualitativeSPEFrom
        (fun i ↦ if safety i then .safety (good i) else .reachability (good i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex DQPlayer (DQState detQualM) DGame dqLive
    (dqGood detQualM detQualCount) (fun i ↦ decide (i = .inl (0 : Player)))
    DplayerCard Ddeterministic Deventual detQualTolerance detQualTolerance_pos
  exact no_Dobjective hno (dqMixedObjective detQualM detQualCount)
    (fun π h hp i ↦ dq_mixed_value detQualM detQualCount π h i hp) π hπ

#print axioms det_binary_stage_prescribed_false_of_no_path
#print axioms det_buchi_spe_prescribed_false_of_no_path
#print axioms det_cobuchi_spe_prescribed_false_of_no_path
#print axioms det_two_priority_parity_spe_prescribed_false_of_no_path
#print axioms det_reachability_safety_spe_prescribed_false_of_no_path

end
end Cardozo
