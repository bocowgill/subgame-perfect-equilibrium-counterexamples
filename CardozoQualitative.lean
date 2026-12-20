module

public import CardozoModifiedPerpetual
public import CardozoQualitativeNormalization
public import CardozoQualitativeLottery
public import QualitativeBridge

/-! Five qualitative consequences of the same five-player counterexample. -/

@[expose] public section

open StochasticGame MeasureTheory Filter
open scoped Classical Topology

namespace Cardozo

noncomputable section

private abbrev Q := lotteryGame normalizedPrize normalizedPrize_bounds
private abbrev H := lotteryLiveHistory normalizedPrize normalizedPrize_bounds
private abbrev C := lotteryCalendar normalizedPrize normalizedPrize_bounds

private theorem Hinitial (n : ℕ) : (H n).initialState = none := by
  cases n <;> rfl

/-- Every feasible record ending at the live state consists only of unanimous
waits. Thus the canonical live histories exhaust the live subgames. -/
theorem qualitative_live_history_unique
    (h : (lotteryGame normalizedPrize normalizedPrize_bounds).History) (hh : h.current = none) :
    h = lotteryLiveHistory normalizedPrize normalizedPrize_bounds h.length := by
  have hlist (xs : List Q.Stage) (hf : Game.RawHistory.feasiblePast Q xs none) :
      xs = List.replicate xs.length (lotteryLiveStage normalizedPrize normalizedPrize_bounds) := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      have hz := ih hf.2
      have hfirst : Game.RawHistory.initialState Q ⟨zs,none⟩ = none := by
        rw [hz]
        cases zs.length <;> rfl
      have hp := hf.1
      rw [hfirst] at hp
      have hstage : z = lotteryLiveStage normalizedPrize normalizedPrize_bounds := by
        rcases z with ⟨s,a⟩
        cases s with
        | none =>
          have ha : a = live := by
            by_contra hne
            exact hp (lottery_no_none normalizedPrize normalizedPrize_bounds a hne)
          subst a
          rfl
        | some w =>
          exfalso
          apply hp
          rw [lottery_absorbed]
          simp [PMF.pure_apply]
      rw [hstage, List.length_cons, List.replicate_succ, ← hz]
  rcases h with ⟨⟨xs,s⟩,hf⟩
  change s = none at hh
  subst s
  apply Subtype.ext
  change Game.RawHistory.mk xs none = ⟨List.replicate xs.length
    (lotteryLiveStage normalizedPrize normalizedPrize_bounds),none⟩
  rw [← hlist xs hf]

private theorem normalized_no (hno : NoPathProfile) (p : QuittingCalendar 5) :
    ¬ QuittingTerminalSPE normalizedPrize p qualitativeTolerance :=
  normalized_terminal_false_of_modified modifiedPrize modifiedPrize_live_eq modifiedPrize_exit_eq
    (modified_terminal_false_of_no_path hno) p

private theorem Qeventual : Q.EventuallyConstantStates :=
  fun h π ↦ lottery_eventually_constant normalizedPrize normalizedPrize_bounds π h

private theorem Qbinary : Q.HasBinaryStateRewards := by
  classical
  refine ⟨fun i s ↦ decide (qualGood i s), ?_⟩
  intro i s a
  change qualPrize i s = _
  by_cases hg : qualGood i s <;> simp [qualPrize,hg]

/-- An arbitrary strategy profile inducing all terminal incentive bounds in
the actual lottery game would give an excluded stopping-time calendar. -/
private theorem no_Qpath (hno : NoPathProfile) (π : Q.Profile)
    (hs : ∀ (n : ℕ) (i : Player) (τ : Q.Strategy i),
      Q.expectedPathLiminfFrom (H n) (Q.revise π i τ) i ≤
        Q.expectedPathLiminfFrom (H n) π i + qualitativeTolerance) : False := by
  apply normalized_no hno (C π)
  intro n i q
  have hh := hs n i (lottery_deviation normalizedPrize normalizedPrize_bounds i q)
  rw [lottery_value normalizedPrize normalizedPrize_bounds normalizedPrize_live,
    lottery_value normalizedPrize normalizedPrize_bounds normalizedPrize_live,
    lottery_revise_calendar] at hh
  exact hh

/-- All evaluation criteria fail in a finite game with binary state rewards
and almost-sure eventual state constancy under every behavioral profile. -/
theorem binary_stage_all_criteria_false_of_no_path (hno : NoPathProfile)
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S), G.HasBinaryStateRewards → G.EventuallyConstantStates →
      G.HasEvaluationPayoffs e kind) := by
  intro hex
  obtain ⟨v,hv⟩ := hex Player QualState Q Qbinary Qeventual
  obtain ⟨π,_,_,hs⟩ := hv qualitativeTolerance qualitativeTolerance_pos
  apply no_Qpath hno π
  intro n i τ
  exact Game.path_of_criterion_of_convergence e
    (fun ρ j ↦ lottery_expected_converges normalizedPrize normalizedPrize_bounds ρ (H n) j)
    (hs (H n)) i τ

private theorem payoff_eq_path_of_terminal_event (π : Q.Profile) (n : ℕ) (i : Player)
    (obj : QualitativeObjective QualState)
    (he : ∀ᵐ ω ∂Q.lawFrom (H n) π, ∃ s : QualState,
      (∀ᶠ k in atTop, (ω k).1.current = s) ∧
        (Q.QualitativeEvent obj (H n) ω ↔ qualGood i s)) :
    Q.QualitativePayoffFrom obj (H n) π = Q.expectedPathLiminfFrom (H n) π i := by
  classical
  unfold Game.QualitativePayoffFrom Game.expectedPathLiminfFrom BoundedPayoffs.Process.expectedPathLiminf
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  obtain ⟨s,hs,heq⟩ := hω
  have hp := Game.pathLiminf_of_indicator (G := Q) i (qualGood i)
    (fun s a ↦ by rfl) ω hs
  rw [hp]
  by_cases hg : qualGood i s
  · simp [hg, heq.mpr hg]
  · have hng : ¬ Q.QualitativeEvent obj (H n) ω := fun h ↦ hg (heq.mp h)
    simp [hg,hng]

private theorem buchi_value (π : Q.Profile) (n : ℕ) (i : Player) :
    Q.QualitativePayoffFrom (.buchi (qualGood i)) (H n) π =
      Q.expectedPathLiminfFrom (H n) π i := by
  apply payoff_eq_path_of_terminal_event
  filter_upwards [Qeventual (H n) π] with ω hw
  obtain ⟨s,hs⟩ := hw
  exact ⟨s,hs,Game.buchi_of_eventualState (qualGood i) (H n) ω hs⟩

private theorem cobuchi_value (π : Q.Profile) (n : ℕ) (i : Player) :
    Q.QualitativePayoffFrom (.coBuchi (qualGood i)) (H n) π =
      Q.expectedPathLiminfFrom (H n) π i := by
  apply payoff_eq_path_of_terminal_event
  filter_upwards [Qeventual (H n) π] with ω hw
  obtain ⟨s,hs⟩ := hw
  exact ⟨s,hs,Game.coBuchi_of_eventualState (qualGood i) (H n) ω hs⟩

private def qualPriority (i : Player) (s : QualState) : Fin 2 :=
  if qualGood i s then 0 else 1

private theorem parity_value (π : Q.Profile) (n : ℕ) (i : Player) :
    Q.QualitativePayoffFrom (.parity (qualPriority i)) (H n) π =
      Q.expectedPathLiminfFrom (H n) π i := by
  apply payoff_eq_path_of_terminal_event
  filter_upwards [Qeventual (H n) π] with ω hw
  obtain ⟨s,hs⟩ := hw
  refine ⟨s,hs,?_⟩
  rw [Game.parity_event_iff_buchi, Game.buchi_of_eventualState _ _ _ hs]
  by_cases hg : qualGood i s <;> simp [qualPriority,hg]

private def mixedObjective (i : Player) : QualitativeObjective QualState :=
  if (decide (i = 0) : Bool) then .safety (qualGood i) else .reachability (qualGood i)

/-- Any earlier visit of a winning-set state must be the final state, because
such a state is permanent. -/
private theorem earlier_none_or_final (ω : ℕ → Q.Turn) {s : QualState}
    (hs : ∀ᶠ k in atTop, (ω k).1.current = s)
    (ha : ∀ k w, (ω k).1.current = some w → (ω (k+1)).1.current = some w)
    (t : ℕ) : (ω t).1.current = none ∨ (ω t).1.current = s := by
  cases ht : (ω t).1.current with
  | none => exact Or.inl rfl
  | some w =>
    right
    obtain ⟨K,hK⟩ := eventually_atTop.mp hs
    have hstay (d : ℕ) : (ω (t+d)).1.current = some w := by
      induction d with
      | zero => simpa using ht
      | succ d ih => exact ha _ w ih
    have hk := hK (t+K) (by omega)
    exact (hstay K).symm.trans hk

private theorem mixed_value (π : Q.Profile) (n : ℕ) (i : Player) :
    Q.QualitativePayoffFrom (mixedObjective i) (H n) π =
      Q.expectedPathLiminfFrom (H n) π i := by
  apply payoff_eq_path_of_terminal_event
  filter_upwards [Qeventual (H n) π,
    lottery_ae_adjacent normalizedPrize normalizedPrize_bounds π (H n)] with ω hw ha
  obtain ⟨s,hs⟩ := hw
  refine ⟨s,hs,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp hs
  have hpast := lotteryLiveHistory_past_live normalizedPrize normalizedPrize_bounds n
  by_cases hi : i = 0
  · have hobj : mixedObjective i = .safety (qualGood i) := by simp [mixedObjective,hi]
    rw [hobj]
    change ((∀ z ∈ (H n).past, qualGood i z.1) ∧ ∀ k : ℕ, qualGood i (ω k).1.current) ↔ _
    constructor
    · intro hg
      simpa only [hK K le_rfl] using hg.2 K
    · intro hg
      refine ⟨fun z hz ↦ ?_,fun k ↦ ?_⟩
      · rw [hpast z hz]
        exact hi
      · rcases earlier_none_or_final ω hs ha k with he | he
        · rw [he]
          exact hi
        · rwa [he]
  · have hobj : mixedObjective i = .reachability (qualGood i) := by simp [mixedObjective,hi]
    rw [hobj]
    change ((∃ z ∈ (H n).past, qualGood i z.1) ∨ ∃ k : ℕ, qualGood i (ω k).1.current) ↔ _
    constructor
    · rintro (⟨z,hz,hg⟩ | ⟨k,hg⟩)
      · rw [hpast z hz] at hg
        exact (hi hg).elim
      · rcases earlier_none_or_final ω hs ha k with he | he
        · rw [he] at hg
          exact (hi hg).elim
        · rwa [← he]
    · intro hg
      exact Or.inr ⟨K,by rwa [hK K le_rfl]⟩

private theorem no_Qobjective (hno : NoPathProfile) (obj : Player → QualitativeObjective QualState)
    (hv : ∀ π n i, Q.QualitativePayoffFrom (obj i) (H n) π =
      Q.expectedPathLiminfFrom (H n) π i) (π : Q.Profile) :
    ¬ Q.QualitativeSPE obj π qualitativeTolerance := by
  intro hs
  apply no_Qpath hno π
  intro n i τ
  have hh := hs (H n) i τ
  rw [hv,hv] at hh
  exact hh

/-- Failure even when the state paths eventually become constant almost surely. -/
theorem buchi_spe_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPE (fun i ↦ .buchi (good i)) σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q qualGood Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_Qobjective hno (fun i ↦ .buchi (qualGood i)) buchi_value π hπ

theorem cobuchi_spe_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPE (fun i ↦ .coBuchi (good i)) σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q qualGood Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_Qobjective hno (fun i ↦ .coBuchi (qualGood i)) cobuchi_value π hπ

theorem two_priority_parity_spe_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (priority : I → S → Fin 2), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPE (fun i ↦ .parity (priority i)) σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q qualPriority Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_Qobjective hno (fun i ↦ .parity (qualPriority i)) parity_value π hπ

theorem reachability_safety_spe_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (good : I → S → Prop) (safety : I → Bool), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.QualitativeSPE
        (fun i ↦ if safety i then .safety (good i) else .reachability (good i)) σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q qualGood (fun i ↦ decide (i = 0)) Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_Qobjective hno mixedObjective mixed_value π hπ

/-- The binary stage-reward counterexample also excludes equilibrium payoffs
from a single prescribed initial state. -/
theorem binary_stage_prescribed_false_of_no_path (hno : NoPathProfile)
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), G.HasBinaryStateRewards → G.EventuallyConstantStates →
      G.HasPrescribedPayoffs e kind s) := by
  intro hex
  obtain ⟨v,hv⟩ := hex Player QualState Q none Qbinary Qeventual
  obtain ⟨π,_,_,hs⟩ := hv qualitativeTolerance qualitativeTolerance_pos
  apply no_Qpath hno π
  intro n i τ
  exact Game.path_of_criterion_of_convergence e
    (fun ρ j ↦ lottery_expected_converges normalizedPrize normalizedPrize_bounds ρ (H n) j)
    (hs (H n) (Hinitial n)) i τ

private theorem no_QobjectiveFrom (hno : NoPathProfile) (obj : Player → QualitativeObjective QualState)
    (hv : ∀ π n i, Q.QualitativePayoffFrom (obj i) (H n) π =
      Q.expectedPathLiminfFrom (H n) π i) (π : Q.Profile) :
    ¬ Q.QualitativeSPEFrom obj none π qualitativeTolerance := by
  intro hs
  apply no_Qpath hno π
  intro n i τ
  have hh := hs (H n) (Hinitial n) i τ
  rw [hv,hv] at hh
  exact hh

theorem buchi_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .buchi (good i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q none qualGood Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_QobjectiveFrom hno (fun i ↦ .buchi (qualGood i)) buchi_value π hπ

theorem cobuchi_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .coBuchi (good i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q none qualGood Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_QobjectiveFrom hno (fun i ↦ .coBuchi (qualGood i)) cobuchi_value π hπ

theorem two_priority_parity_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (priority : I → S → Fin 2), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .parity (priority i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q none qualPriority Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_QobjectiveFrom hno (fun i ↦ .parity (qualPriority i)) parity_value π hπ

theorem reachability_safety_spe_prescribed_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop) (safety : I → Bool), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.QualitativeSPEFrom
        (fun i ↦ if safety i then .safety (good i) else .reachability (good i)) s σ ε) := by
  intro hex
  obtain ⟨π,hπ⟩ := hex Player QualState Q none qualGood (fun i ↦ decide (i = 0)) Qeventual
    qualitativeTolerance qualitativeTolerance_pos
  exact no_QobjectiveFrom hno mixedObjective mixed_value π hπ

#print axioms binary_stage_prescribed_false_of_no_path
#print axioms buchi_spe_prescribed_false_of_no_path
#print axioms cobuchi_spe_prescribed_false_of_no_path
#print axioms two_priority_parity_spe_prescribed_false_of_no_path
#print axioms reachability_safety_spe_prescribed_false_of_no_path

#print axioms binary_stage_all_criteria_false_of_no_path
#print axioms buchi_spe_false_of_no_path
#print axioms cobuchi_spe_false_of_no_path
#print axioms two_priority_parity_spe_false_of_no_path
#print axioms reachability_safety_spe_false_of_no_path

end
end Cardozo
