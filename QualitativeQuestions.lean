module

public import ExtendedQuestions

/-! State-based qualitative objectives on the actual public-turn law.
Reachability and safety retain the already recorded public-state prefix. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace StochasticGame

inductive QualitativeObjective (S : Type)
  | buchi (good : S → Prop)
  | coBuchi (good : S → Prop)
  | parity (priority : S → Fin 2)
  | reachability (good : S → Prop)
  | safety (good : S → Prop)

namespace Game

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

/-- A player's stage reward is a state-based zero-one indicator. -/
def HasBinaryStateRewards : Prop :=
  ∃ b : I → S → Bool, ∀ i s a, G.reward i s a = if b i s then 1 else 0

/-- Every behavioral profile from every feasible history eventually stays
at one state almost surely. -/
def EventuallyConstantStates : Prop :=
  ∀ (h : G.History) (σ : G.Profile), ∀ᵐ ω ∂G.lawFrom h σ,
    ∃ s : S, ∀ᶠ n in atTop, (ω n).1.current = s

/-- The event that a trajectory satisfies the specified objective.
For parity, the least priority recurring infinitely often must be even.
The two available priorities are zero and one. -/
def QualitativeEvent (obj : QualitativeObjective S) (h : G.History)
    (ω : ℕ → G.Turn) : Prop :=
  match obj with
  | .buchi good => ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ good (ω k).1.current
  | .coBuchi good => ∃ n : ℕ, ∀ k : ℕ, n ≤ k → good (ω k).1.current
  | .parity priority => ∃ p : Fin 2, Even (p : ℕ) ∧
      (∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ priority (ω k).1.current = p) ∧
      ∀ q : Fin 2, q < p → ¬ (∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ priority (ω k).1.current = q)
  | .reachability good => (∃ z ∈ h.past, good z.1) ∨ ∃ k : ℕ, good (ω k).1.current
  | .safety good => (∀ z ∈ h.past, good z.1) ∧ ∀ k : ℕ, good (ω k).1.current

omit [Fintype I] [Fintype S] in
theorem parity_event_iff_buchi (priority : S → Fin 2) (h : G.History)
    (ω : ℕ → G.Turn) :
    G.QualitativeEvent (.parity priority) h ω ↔
      G.QualitativeEvent (.buchi fun s ↦ priority s = 0) h ω := by
  constructor
  · rintro ⟨p,heven,hinf,_⟩
    fin_cases p
    · exact hinf
    · norm_num at heven
  · intro hgood
    exact ⟨0, by norm_num, hgood, fun q hq ↦ False.elim (by omega)⟩

theorem measurableSet_qualitativeEvent (obj : QualitativeObjective S) (h : G.History) :
    MeasurableSet {ω | G.QualitativeEvent obj h ω} := by
  classical
  have hgood (good : S → Prop) (t : ℕ) :
      MeasurableSet {ω : ℕ → G.Turn | good (ω t).1.current} := by
    change MeasurableSet ((fun ω : ℕ → G.Turn ↦ ω t) ⁻¹' {x : G.Turn | good x.1.current})
    exact (measurable_pi_apply t) (Set.to_countable _).measurableSet
  have hb (good : S → Prop) :
      MeasurableSet {ω : ℕ → G.Turn | ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ good (ω k).1.current} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    by_cases hh : n ≤ k
    · simpa only [hh, true_and] using hgood good k
    · simp only [hh, false_and, Set.ofPred_false]
      exact MeasurableSet.empty
  cases obj with
  | buchi good => exact hb good
  | coBuchi good =>
    change MeasurableSet {ω : ℕ → G.Turn | ∃ n : ℕ, ∀ k : ℕ, n ≤ k → good (ω k).1.current}
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    by_cases hk : n ≤ k
    · simpa only [hk, true_implies] using hgood good k
    · simp only [hk, false_implies, Set.ofPred_true]
      exact MeasurableSet.univ
  | parity pr =>
    have he : {ω | G.QualitativeEvent (.parity pr) h ω} =
        {ω | G.QualitativeEvent (.buchi fun s ↦ pr s = 0) h ω} :=
      Set.ext fun ω ↦ G.parity_event_iff_buchi pr h ω
    rw [he]
    change MeasurableSet {ω : ℕ → G.Turn | ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ pr (ω k).1.current = 0}
    exact hb (fun s : S ↦ pr s = 0)
  | reachability good =>
    change MeasurableSet {ω : ℕ → G.Turn | (∃ z ∈ h.past, good z.1) ∨ ∃ k : ℕ, good (ω k).1.current}
    by_cases hh : ∃ z ∈ h.past, good z.1
    · simp [hh]
    · simp only [hh, false_or, Set.ofPred_exists]
      exact MeasurableSet.iUnion (hgood good)
  | safety good =>
    change MeasurableSet {ω : ℕ → G.Turn | (∀ z ∈ h.past, good z.1) ∧ ∀ k : ℕ, good (ω k).1.current}
    by_cases hh : ∀ z ∈ h.past, good z.1
    · have he : {ω : ℕ → G.Turn | (∀ z ∈ h.past, good z.1) ∧ ∀ k : ℕ, good (ω k).1.current} =
          ⋂ k : ℕ, {ω : ℕ → G.Turn | good (ω k).1.current} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨hh,hp⟩⟩
      rw [he]
      exact MeasurableSet.iInter (hgood good)
    · simp [hh]

/-- Probability of the history-dependent qualitative objective. -/
noncomputable def QualitativePayoffFrom (obj : QualitativeObjective S)
    (h : G.History) (σ : G.Profile) : ℝ := by
  classical
  exact ∫ ω, if G.QualitativeEvent obj h ω then (1 : ℝ) else 0 ∂G.lawFrom h σ

theorem qualitativePayoff_eq_probability (obj : QualitativeObjective S)
    (h : G.History) (σ : G.Profile) :
    G.QualitativePayoffFrom obj h σ = (G.lawFrom h σ).real {ω | G.QualitativeEvent obj h ω} := by
  classical
  unfold QualitativePayoffFrom
  have he : (fun ω ↦ if G.QualitativeEvent obj h ω then (1 : ℝ) else 0) =
      Set.indicator {ω | G.QualitativeEvent obj h ω} (fun _ ↦ (1 : ℝ)) := by
    funext ω
    simp [Set.indicator_apply]
  rw [he]
  change (∫ ω, ({ω | G.QualitativeEvent obj h ω}).indicator
    (1 : (ℕ → G.Turn) → ℝ) ω ∂G.lawFrom h σ) = _
  exact integral_indicator_one (G.measurableSet_qualitativeEvent obj h)

/-- Every feasible history is tested against all unilateral behavioral deviations. -/
def QualitativeSPE (obj : I → QualitativeObjective S) (σ : G.Profile) (ε : ℝ) : Prop :=
  ∀ (h : G.History) (i : I) (τ : G.Strategy i),
    G.QualitativePayoffFrom (obj i) h (G.revise σ i τ) ≤
      G.QualitativePayoffFrom (obj i) h σ + ε

/-- The same requirement from a prescribed initial state, retaining every
feasible recorded history rooted there. -/
def QualitativeSPEFrom (obj : I → QualitativeObjective S) (s : S)
    (σ : G.Profile) (ε : ℝ) : Prop :=
  ∀ (h : G.History), h.initialState = s → ∀ (i : I) (τ : G.Strategy i),
    G.QualitativePayoffFrom (obj i) h (G.revise σ i τ) ≤
      G.QualitativePayoffFrom (obj i) h σ + ε

end Game
end StochasticGame
