module

public import DeterministicQualitativeGame
public import QualitativeBridge

/-! Qualitative payoff identities for the deterministic matching-gadget game.
The statements concern the actual recorded history and its future trajectory law. -/

@[expose] public section

open StochasticGame MeasureTheory Filter
open scoped Classical Topology

namespace Cardozo

noncomputable section

variable (m : ℕ) [NeZero m] (count : State → Player → ℕ)

local notation "DGame" => dqGame m count

/-- Every boundary and gadget history in the test starts with an all-live
prefix. Its terminal indicator is the expected probability of the objective
when the objective event is equivalent to the label of the eventual state. -/
private theorem dq_value_from_terminal_event (π : (DGame).Profile) (h : (DGame).History)
    (i : DQPlayer) (obj : QualitativeObjective (DQState m))
    (he : ∀ᵐ ω ∂(DGame).lawFrom h π, ∃ s : DQState m,
      (∀ᶠ k in atTop, (ω k).1.current = s) ∧
        ((DGame).QualitativeEvent obj h ω ↔ dqGood m count i s)) :
    (DGame).QualitativePayoffFrom obj h π = (DGame).expectedPathLiminfFrom h π i := by
  classical
  unfold Game.QualitativePayoffFrom Game.expectedPathLiminfFrom BoundedPayoffs.Process.expectedPathLiminf
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  obtain ⟨s,hs,heq⟩ := hω
  have hp := Game.pathLiminf_of_indicator (G := DGame) i (dqGood m count i)
    (fun s a ↦ by rfl) ω hs
  rw [hp]
  by_cases hg : dqGood m count i s
  · simp [hg,heq.mpr hg]
  · have hng : ¬ (DGame).QualitativeEvent obj h ω := fun h' ↦ hg (heq.mp h')
    simp [hg,hng]

theorem dq_buchi_value (π : (DGame).Profile) (h : (DGame).History) (i : DQPlayer) :
    (DGame).QualitativePayoffFrom (.buchi (dqGood m count i)) h π =
      (DGame).expectedPathLiminfFrom h π i := by
  apply dq_value_from_terminal_event
  filter_upwards [dq_eventually_constant m count π h] with ω hw
  obtain ⟨s,hs⟩ := hw
  exact ⟨s,hs,Game.buchi_of_eventualState (dqGood m count i) h ω hs⟩

theorem dq_cobuchi_value (π : (DGame).Profile) (h : (DGame).History) (i : DQPlayer) :
    (DGame).QualitativePayoffFrom (.coBuchi (dqGood m count i)) h π =
      (DGame).expectedPathLiminfFrom h π i := by
  apply dq_value_from_terminal_event
  filter_upwards [dq_eventually_constant m count π h] with ω hw
  obtain ⟨s,hs⟩ := hw
  exact ⟨s,hs,Game.coBuchi_of_eventualState (dqGood m count i) h ω hs⟩

def dqPriority (i : DQPlayer) (s : DQState m) : Fin 2 :=
  if dqGood m count i s then 0 else 1

theorem dq_parity_value (π : (DGame).Profile) (h : (DGame).History) (i : DQPlayer) :
    (DGame).QualitativePayoffFrom (.parity (dqPriority m count i)) h π =
      (DGame).expectedPathLiminfFrom h π i := by
  apply dq_value_from_terminal_event
  filter_upwards [dq_eventually_constant m count π h] with ω hw
  obtain ⟨s,hs⟩ := hw
  refine ⟨s,hs,?_⟩
  rw [Game.parity_event_iff_buchi, Game.buchi_of_eventualState _ _ _ hs]
  by_cases hg : dqGood m count i s <;> simp [dqPriority,hg]

def dqMixedObjective (i : DQPlayer) : QualitativeObjective (DQState m) :=
  if (decide (i = .inl (0 : Player)) : Bool) then .safety (dqGood m count i)
  else .reachability (dqGood m count i)

omit [NeZero m] in
private theorem dq_good_live_iff (i : DQPlayer) :
    dqGood m count i none ↔ i = .inl (0 : Player) := by
  cases i <;> simp [dqGood]

omit [NeZero m] in
private theorem dq_good_gadget_iff (i : DQPlayer) (s : State) :
    dqGood m count i (some (.inl s)) ↔ i = .inl (0 : Player) := by
  cases i <;> simp [dqGood]

/-- If a terminal state occurs earlier in a trajectory, it must be the
eventual state. -/
private theorem dq_earlier_terminal_eq (ω : ℕ → (DGame).Turn) {s : DQState m}
    (hs : ∀ᶠ k in atTop, (ω k).1.current = s)
    (ha : ∀ k a b c, (ω k).1.current = some (.inr (a,b,c)) →
      (ω (k+1)).1.current = some (.inr (a,b,c)))
    {t : ℕ} {a : State} {b c : Fin m}
    (ht : (ω t).1.current = some (.inr (a,b,c))) : (ω t).1.current = s := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hs
  have hstay (d : ℕ) : (ω (t+d)).1.current = some (.inr (a,b,c)) := by
    induction d with
    | zero => simpa using ht
    | succ d ih => exact ha _ a b c ih
  exact ht.trans ((hstay K).symm.trans (hK (t+K) (by omega)))

/-- Player 0 uses safety and all other players use reachability. The prefix
must consist of live states, as at all relevant boundary and gadget histories. -/
theorem dq_mixed_value (π : (DGame).Profile) (h : (DGame).History) (i : DQPlayer)
    (hpast : ∀ z ∈ h.past, z.1 = none) :
    (DGame).QualitativePayoffFrom (dqMixedObjective m count i) h π =
      (DGame).expectedPathLiminfFrom h π i := by
  apply dq_value_from_terminal_event
  filter_upwards [dq_eventually_constant m count π h, dq_ae_permanent m count π h] with ω hw ha
  obtain ⟨s,hs⟩ := hw
  refine ⟨s,hs,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp hs
  by_cases hi : i = .inl (0 : Player)
  · have hobj : dqMixedObjective m count i = .safety (dqGood m count i) := by
      simp [dqMixedObjective,hi]
    rw [hobj]
    change ((∀ z ∈ h.past, dqGood m count i z.1) ∧
      ∀ k : ℕ, dqGood m count i (ω k).1.current) ↔ _
    constructor
    · intro hg
      simpa only [hK K le_rfl] using hg.2 K
    · intro hg
      refine ⟨fun z hz ↦ ?_,fun k ↦ ?_⟩
      · rw [hpast z hz]
        exact (dq_good_live_iff m count i).2 hi
      · cases he : (ω k).1.current with
        | none =>
          exact (dq_good_live_iff m count i).2 hi
        | some state =>
          cases state with
          | inl a =>
            exact (dq_good_gadget_iff m count i a).2 hi
          | inr z =>
            rcases z with ⟨a,b,c⟩
            rw [he.symm.trans (dq_earlier_terminal_eq m count ω hs ha he)]
            exact hg
  · have hobj : dqMixedObjective m count i = .reachability (dqGood m count i) := by
      simp [dqMixedObjective,hi]
    rw [hobj]
    change ((∃ z ∈ h.past, dqGood m count i z.1) ∨ ∃ k : ℕ, dqGood m count i (ω k).1.current) ↔ _
    constructor
    · rintro (⟨z,hz,hg⟩ | ⟨k,hg⟩)
      · rw [hpast z hz] at hg
        exact (hi ((dq_good_live_iff m count i).1 hg)).elim
      · cases he : (ω k).1.current with
        | none =>
          rw [he] at hg
          exact (hi ((dq_good_live_iff m count i).1 hg)).elim
        | some state =>
          cases state with
          | inl a =>
            rw [he] at hg
            exact (hi ((dq_good_gadget_iff m count i a).1 hg)).elim
          | inr z =>
            rcases z with ⟨a,b,c⟩
            rw [dq_earlier_terminal_eq m count ω hs ha he] at hg
            exact hg
    · intro hg
      exact Or.inr ⟨K,by rwa [hK K le_rfl]⟩

end
end Cardozo
