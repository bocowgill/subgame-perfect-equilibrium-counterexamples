/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Relevant definitions reproduced from the exact FC source commit
 d860b206163d47532efabe7ad8caa4ec4ba69a9d.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Counterexamples to subgame-perfect equilibrium payoff existence in finite stochastic games

The following standalone statement uses the original stochastic-game model
from Formal Conjectures #7960 and PR #7968. It includes all feasible public
histories, independent behavioral randomization, and arbitrary unilateral
behavioral deviations. Six evaluations, witness classes and qualitative
objectives are treated in the declarations below.
The first eight conclusions are the negations of the eight original existence
statements. The remaining declarations apply the same counterexample to the
other payoff and strategy variants, quitting-game and qualitative restrictions.
The source is Marcos Cardozo, arXiv:2612.27767v1, Appendix C and Supplement.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace StochasticGame
/-- A finite-state stochastic game. Each player has nonempty finite actions at each state. -/
structure Game (I S : Type) where
  Action : I → S → Type
  actionFintype : ∀ i s, Fintype (Action i s)
  actionNonempty : ∀ i s, Nonempty (Action i s)
  transition : ∀ s, (∀ i, Action i s) → PMF S
  reward : ∀ (_i : I) (s : S), (∀ j, Action j s) → ℝ
attribute [instance] Game.actionFintype Game.actionNonempty
variable {I S : Type}
namespace Game
variable (G : Game I S)
/-- A simultaneous action profile at a state. -/
abbrev JointAction (s : S) := ∀ i, G.Action i s
/-- A public state and the action profile chosen there. -/
abbrev Stage := Σ s : S, G.JointAction s
/-- A finite public pre-action record, before imposing transition feasibility. -/
structure RawHistory where
  past : List G.Stage
  current : S
instance [Fintype I] [Fintype S] : Countable G.RawHistory := by
  let f : G.RawHistory → List G.Stage × S := fun h ↦ (h.past, h.current)
  exact Function.Injective.countable (f := f) (by
    intro a b h
    cases a
    cases b
    simpa [f] using h)
namespace RawHistory
/-- The first public state, including histories of length zero. -/
def initialState (h : G.RawHistory) : S :=
  match h.past with
  | [] => h.current
  | x :: _ => x.1
/-- Transition feasibility of a public record; chosen actions are legal by their types. -/
def feasiblePast : List G.Stage → S → Prop
  | [], _ => True
  | x :: xs, s => G.transition x.1 x.2 (initialState G ⟨xs, s⟩) ≠ 0 ∧
      feasiblePast xs s
/-- Every recorded transition has positive probability in the game. -/
def Feasible (h : G.RawHistory) : Prop := feasiblePast G h.past h.current
@[simp]
lemma feasible_nil (s : S) : Feasible G ⟨[], s⟩ := trivial
lemma initialState_append_singleton (xs : List G.Stage) (s s' : S)
    (a : G.JointAction s) :
    initialState G ⟨xs ++ [⟨s, a⟩], s'⟩ = initialState G ⟨xs, s⟩ := by
  cases xs <;> rfl
lemma feasiblePast_append_singleton {xs : List G.Stage} {s s' : S}
    (h : feasiblePast G xs s) (a : G.JointAction s) (hp : G.transition s a s' ≠ 0) :
    feasiblePast G (xs ++ [⟨s, a⟩]) s' := by
  induction xs with
  | nil => exact ⟨hp, trivial⟩
  | cons x xs ih =>
    change G.transition x.1 x.2 (initialState G ⟨xs ++ [⟨s, a⟩], s'⟩) ≠ 0 ∧ _
    rw [initialState_append_singleton]
    exact ⟨h.1, ih h.2⟩
end RawHistory

/-- A feasible public pre-action history. No strategy-probability restriction is imposed. -/
abbrev History := {h : G.RawHistory // h.Feasible G}
namespace History
variable {G}
instance : MeasurableSpace G.History := ⊤
instance : MeasurableSingletonClass G.History := ⟨fun _ ↦ trivial⟩
/-- The publicly observed current state. -/
def current (h : G.History) : S := h.1.current
/-- The completed public state-action stages. -/
def past (h : G.History) : List G.Stage := h.1.past
/-- The number of completed stages. The current stage has clock value `length + 1`. -/
def length (h : G.History) : ℕ := h.past.length
/-- The initial publicly observed state. -/
def initialState (h : G.History) : S := h.1.initialState G
/-- The history before the first stage, starting at `s`. -/
def initial (s : S) : G.History := ⟨⟨[], s⟩, trivial⟩
instance [Nonempty S] : Nonempty G.History := ⟨initial (Classical.choice ‹Nonempty S›)⟩
/-- Append the realized actions and a possible next state. -/
def extend (h : G.History) (a : G.JointAction h.current) (s' : S)
    (hp : G.transition h.current a s' ≠ 0) : G.History :=
  ⟨{past := h.past ++ [Sigma.mk h.current a], current := s'}, by
    exact RawHistory.feasiblePast_append_singleton G h.2 a hp⟩
@[simp] lemma current_initial (s : S) : (initial (G := G) s).current = s := rfl
end History

/-- A behavioral strategy uses only the public pre-action history. -/
abbrev Strategy (i : I) := (h : G.History) → PMF (G.Action i h.current)
/-- Independent behavioral strategies, one for each player. -/
abbrev Profile := ∀ i, G.Strategy i
instance strategyNonempty (i : I) : Nonempty (G.Strategy i) :=
  ⟨fun h ↦ PMF.pure (Classical.choice (G.actionNonempty i h.current))⟩
instance profileNonempty : Nonempty G.Profile := Pi.instNonempty
/-- A public history together with the actions taken at that history. -/
abbrev Turn := Σ h : G.History, G.JointAction h.current
@[instance] theorem instCountableTurnOfFintype [Fintype I] [Fintype S] : Countable G.Turn := by
  change Countable (Σ h : G.History, G.JointAction h.current)
  infer_instance
instance : MeasurableSpace G.Turn := ⊤
instance : MeasurableSingletonClass G.Turn := ⟨fun _ ↦ trivial⟩
/-- The current state-action stage of a turn; its earlier history does not enter the reward. -/
def Turn.stage (x : G.Turn) : G.Stage := ⟨x.1.current, x.2⟩
/-- Change exactly one player's strategy. Deviations may use arbitrary public histories. -/
noncomputable def revise (σ : G.Profile) (i : I) (τ : G.Strategy i) : G.Profile :=
  by classical exact Function.update σ i τ
section Actions
variable [Fintype I]
/-- The product PMF for independent actions at a public history. -/
noncomputable def jointPMF (σ : G.Profile) (h : G.History) : PMF (G.JointAction h.current) :=
  by
    classical
    exact PMF.ofFintype (fun a ↦ ∏ i, σ i h (a i)) (by
      rw [← Fintype.prod_sum]
      have hi (i : I) : ∑ a, σ i h a = 1 := by simpa using (σ i h).tsum_coe
      simp only [hi, Finset.prod_const_one])
@[simp] lemma jointPMF_apply (σ : G.Profile) (h : G.History) (a) :
    G.jointPMF σ h a = ∏ i, σ i h (a i) := rfl
/-- Sample actions at the supplied history. -/
noncomputable def initialTurn (h : G.History) (σ : G.Profile) : PMF G.Turn :=
  (G.jointPMF σ h).map (fun a ↦ ⟨h, a⟩)
/-- Sample a feasible next state, retain the full recorded history, then choose new actions. -/
noncomputable def nextTurn (σ : G.Profile) (x : G.Turn) : PMF G.Turn :=
  (G.transition x.1.current x.2).bindOnSupport fun s' hs' ↦
    G.initialTurn (x.1.extend x.2 s' ((PMF.mem_support_iff _ _).mp hs')) σ
end Actions

variable [Fintype I] [Fintype S]
/-- The one-step law from a complete public record. -/
noncomputable def nextKernel (σ : G.Profile) : Kernel G.Turn G.Turn where
  toFun x := (G.nextTurn σ x).toMeasure
  measurable' := measurable_of_countable _
instance nextKernel_markov (σ : G.Profile) : IsMarkovKernel (G.nextKernel σ) where
  isProbabilityMeasure x := by change IsProbabilityMeasure (PMF.toMeasure _); infer_instance
/-- The next-turn kernel depends on the latest complete public record. -/
noncomputable def turnKernel (σ : G.Profile) (n : ℕ) :
    Kernel (Finset.Iic n → G.Turn) G.Turn where
  toFun x := (G.nextTurn σ (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
  measurable' := measurable_of_countable _
instance turnKernel_markov (σ : G.Profile) (n : ℕ) : IsMarkovKernel (G.turnKernel σ n) where
  isProbabilityMeasure x := by change IsProbabilityMeasure (PMF.toMeasure _); infer_instance
/-- The actual infinite play law, including null histories through a fresh start at `h`. -/
noncomputable def lawFrom (h : G.History) (σ : G.Profile) : Measure (ℕ → G.Turn) :=
  Kernel.trajMeasure (G.initialTurn h σ).toMeasure (G.turnKernel σ)
instance lawFrom_probability (h : G.History) (σ : G.Profile) :
    IsProbabilityMeasure (G.lawFrom h σ) := by unfold lawFrom; infer_instance
/-- The play law from a public initial state. Stage zero in Lean is stage one in the source. -/
noncomputable def law (s : S) (σ : G.Profile) : Measure (ℕ → G.Turn) :=
  G.lawFrom (History.initial s) σ
instance law_probability (s : S) (σ : G.Profile) : IsProbabilityMeasure (G.law s σ) :=
  G.lawFrom_probability _ _
omit [Fintype I] [Fintype S] in
/-- The stage reward as a function of the current turn. -/
def stageReward (i : I) (x : G.Turn) : ℝ := G.reward i x.1.current x.2
lemma measurable_stageReward (i : I) : Measurable (G.stageReward i) :=
  measurable_of_countable _
/-- A common bound on every player's reward in every state and action profile. -/
noncomputable def rewardBound : ℝ := by
  classical
  exact ∑ i : I, ∑ x : G.Stage, ‖G.reward i x.1 x.2‖
lemma rewardBound_nonneg : 0 ≤ G.rewardBound := by
  classical
  exact Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
lemma norm_stageReward_le (i : I) (x : G.Turn) : ‖G.stageReward i x‖ ≤ G.rewardBound := by
  classical
  change ‖G.reward i x.stage.1 x.stage.2‖ ≤ ∑ i : I, ∑ x : G.Stage, ‖G.reward i x.1 x.2‖
  apply le_trans (Finset.single_le_sum (fun j _ ↦ norm_nonneg (G.reward i j.1 j.2))
    (Finset.mem_univ x.stage))
  exact Finset.single_le_sum (f := fun j : I ↦ ∑ z : G.Stage, ‖G.reward j z.1 z.2‖)
    (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) (Finset.mem_univ i)
end Game
end StochasticGame

open MeasureTheory Filter Finset
open scoped Topology
namespace BoundedPayoffs
variable {Ω : Type*} [MeasurableSpace Ω]
/-- A measurable real reward at each time, with a common deterministic bound. -/
structure Process (Ω : Type*) [MeasurableSpace Ω] where
  reward : ℕ → Ω → ℝ
  measurable_reward : ∀ t, Measurable (reward t)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_reward_le : ∀ t ω, ‖reward t ω‖ ≤ bound
namespace Process
variable (X : Process Ω)
/-- The average of the first `N` rewards. Time zero is the first stage. -/
noncomputable def average (N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ range N, X.reward t ω
/-- Expected finite-horizon average. -/
noncomputable def expectedAverage (μ : Measure Ω) (N : ℕ) : ℝ :=
  ∫ ω, X.average N ω ∂μ
/-- The lower limit of averages along one realized path. -/
noncomputable def pathLiminf (ω : Ω) : ℝ :=
  liminf (fun N ↦ X.average N ω) atTop
/-- Expectation of the pathwise lower limit; this differs from `liminfExpected`. -/
noncomputable def expectedPathLiminf (μ : Measure Ω) : ℝ := ∫ ω, X.pathLiminf ω ∂μ
/-- Lower limit of expected finite averages. -/
noncomputable def liminfExpected (μ : Measure Ω) : ℝ := liminf (X.expectedAverage μ) atTop
/-- Upper limit of expected finite averages, including deviations whose averages do not converge. -/
noncomputable def limsupExpected (μ : Measure Ω) : ℝ := limsup (X.expectedAverage μ) atTop
/-- Convergence to an actual expected-average payoff, with no default for nonexistent limits. -/
def HasExpectedLimit (μ : Measure Ω) (v : ℝ) : Prop :=
  Tendsto (X.expectedAverage μ) atTop (𝓝 v)
end Process

/-- Stage weight for a normalized discount rate. -/
def discountWeight (rate : ℝ) (t : ℕ) : ℝ := rate * (1 - rate) ^ t
namespace Process
variable (X : Process Ω)
/-- Normalized discounted payoff along a realized path. The rate must lie in `(0,1)` in uses. -/
noncomputable def discounted (rate : ℝ) (ω : Ω) : ℝ :=
  ∑' t, discountWeight rate t * X.reward t ω
/-- Expected normalized discounted payoff. -/
noncomputable def expectedDiscounted (μ : Measure Ω) (rate : ℝ) : ℝ :=
  ∫ ω, X.discounted rate ω ∂μ
end Process
end BoundedPayoffs

namespace StochasticGame
/-- The two distinct lower-limit evaluations; no interchange of expectation and liminf. -/
inductive LongRunEvaluation
  | pathLiminf
  | expectedLiminf
namespace Game
variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S)
/-- The reward process along an actual public-turn trajectory. -/
noncomputable def rewardProcess (i : I) : BoundedPayoffs.Process (ℕ → G.Turn) where
  reward t ω := G.stageReward i (ω t)
  measurable_reward t := (G.measurable_stageReward i).comp (measurable_pi_apply t)
  bound := G.rewardBound
  bound_nonneg := G.rewardBound_nonneg
  norm_reward_le t ω := G.norm_stageReward_le i (ω t)
/-- Expected average of the next `N` stages from a complete history. -/
noncomputable def expectedAverageFrom (h : G.History) (σ : G.Profile) (i : I) (N : ℕ) : ℝ :=
  (G.rewardProcess i).expectedAverage (G.lawFrom h σ) N
/-- Expected average from an initial public state; all research questions use `N ≥ 1`. -/
noncomputable def expectedAverage (s : S) (σ : G.Profile) (i : I) (N : ℕ) : ℝ :=
  G.expectedAverageFrom (History.initial s) σ i N
/-- Expected discounted continuation payoff, with rate tending to zero for patient play. -/
noncomputable def expectedDiscountedFrom (h : G.History) (σ : G.Profile) (i : I)
    (rate : ℝ) : ℝ :=
  (G.rewardProcess i).expectedDiscounted (G.lawFrom h σ) rate
/-- Expected normalized discounted payoff from an initial state. -/
noncomputable def expectedDiscounted (s : S) (σ : G.Profile) (i : I) (rate : ℝ) : ℝ :=
  G.expectedDiscountedFrom (History.initial s) σ i rate
/-- Expectation of the pathwise lower limit of continuation averages. -/
noncomputable def expectedPathLiminfFrom (h : G.History) (σ : G.Profile) (i : I) : ℝ :=
  (G.rewardProcess i).expectedPathLiminf (G.lawFrom h σ)
/-- Lower limit of expected continuation averages. -/
noncomputable def liminfExpectedFrom (h : G.History) (σ : G.Profile) (i : I) : ℝ :=
  (G.rewardProcess i).liminfExpected (G.lawFrom h σ)
/-- Upper limit of expected continuation averages, also used for nonconvergent deviations. -/
noncomputable def limsupExpectedFrom (h : G.History) (σ : G.Profile) (i : I) : ℝ :=
  (G.rewardProcess i).limsupExpected (G.lawFrom h σ)
/-- One of the two explicitly selected lower-limit continuation evaluations. -/
noncomputable def longRunPayoffFrom (evaluation : LongRunEvaluation) (h : G.History)
    (σ : G.Profile) (i : I) : ℝ :=
  match evaluation with
  | .pathLiminf => G.expectedPathLiminfFrom h σ i
  | .expectedLiminf => G.liminfExpectedFrom h σ i
/-- A selected lower-limit payoff from an initial state. -/
noncomputable def longRunPayoff (evaluation : LongRunEvaluation) (s : S)
    (σ : G.Profile) (i : I) : ℝ :=
  G.longRunPayoffFrom evaluation (History.initial s) σ i
/-- Upper limiting expected average from an initial state. -/
noncomputable def limsupExpected (s : S) (σ : G.Profile) (i : I) : ℝ :=
  G.limsupExpectedFrom (History.initial s) σ i
end Game
end StochasticGame

open Filter
open scoped Topology
namespace StochasticGame.Game
variable {I S : Type} [Fintype I] [Fintype S]
variable (G : StochasticGame.Game I S)
/-- One profile approximates `v` and is Nash for every sufficiently large positive horizon.
The threshold is common to all initial states and all unilateral deviations. -/
def UniformWitness (σ : G.Profile) (v : I → S → ℝ) (ε : ℝ) : Prop :=
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (s : S) (i : I) (N : ℕ), N₀ ≤ N →
    |G.expectedAverage s σ i N - v i s| ≤ ε ∧
      ∀ τ : G.Strategy i,
        G.expectedAverage s (G.revise σ i τ) i N ≤ G.expectedAverage s σ i N + ε
/-- Uniform approximate equilibrium payoffs with a specified class of witnessing profiles. -/
def HasUniformPayoffs (admissible : ℝ → G.Profile → Prop) : Prop :=
  ∃ v : I → S → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ σ : G.Profile, admissible ε σ ∧ G.UniformWitness σ v ε
/-- Nash incentives and payoff approximation for a specified, actual long-run evaluation. -/
def LongRunWitness (evaluation : LongRunEvaluation) (σ : G.Profile)
    (v : I → S → ℝ) (ε : ℝ) : Prop :=
  ∀ (s : S) (i : I),
    |G.longRunPayoff evaluation s σ i - v i s| ≤ ε ∧
      ∀ τ : G.Strategy i,
        G.longRunPayoff evaluation s (G.revise σ i τ) i ≤
          G.longRunPayoff evaluation s σ i + ε
/-- Approximate equilibrium payoffs for either lower-limit evaluation, kept separate. -/
def HasLongRunPayoffs (evaluation : LongRunEvaluation)
    (admissible : ℝ → G.Profile → Prop) : Prop :=
  ∃ v : I → S → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ σ : G.Profile, admissible ε σ ∧ G.LongRunWitness evaluation σ v ε
/-- Own expected averages converge; deviations need not converge and are evaluated by limsup. -/
def MeanWitness (σ : G.Profile) (v : I → S → ℝ) (ε : ℝ) : Prop :=
  ∀ (s : S) (i : I), ∃ L : ℝ,
    Tendsto (fun N ↦ G.expectedAverage s σ i N) atTop (𝓝 L) ∧
      |L - v i s| ≤ ε ∧ ∀ τ : G.Strategy i,
        G.limsupExpected s (G.revise σ i τ) i ≤ L + ε
/-- Limiting expected-average payoffs with unrestricted upper-limit deviations. -/
def HasMeanPayoffs (admissible : ℝ → G.Profile → Prop) : Prop :=
  ∃ v : I → S → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ σ : G.Profile, admissible ε σ ∧ G.MeanWitness σ v ε
end StochasticGame.Game

namespace PMF
open scoped ENNReal
noncomputable section
variable {M A M' : Type*}
/-- The probability of observing `a` when a hidden state has distribution `prior`. -/
def observationMass (prior : PMF M) (act : M → PMF A) (a : A) : ℝ≥0∞ :=
  prior.bind act a
/-- Bayes updating, with a designated hidden state used at zero-probability observations. -/
def observe (prior : PMF M) (act : M → PMF A) (a : A) (fallback : M) : PMF M := by
  classical
  exact if h : observationMass prior act a = 0 then pure fallback
    else normalize (fun m ↦ prior m * act m a) h ((prior.bind act).apply_ne_top a)
/-- Observe and update the hidden state, using a designated final state at null observations. -/
def observeUpdate (prior : PMF M) (act : M → PMF A) (a : A) (fallback : M')
    (update : M → PMF M') : PMF M' := by
  classical
  exact if h : observationMass prior act a = 0 then pure fallback
    else (normalize (fun m ↦ prior m * act m a) h
      ((prior.bind act).apply_ne_top a)).bind update
end
end PMF


open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace StochasticGame.Game
variable {I S : Type} (G : StochasticGame.Game I S)
/-- A player's finite private-state controller. The clock starts at one. -/
structure MemoryController (i : I) where
  Memory : Type
  memoryFintype : Fintype Memory
  fallback : Memory
  initial : S → PMF Memory
  action : ℕ → (s : S) → Memory → PMF (G.Action i s)
  update : ℕ → (s : S) → Memory → G.JointAction s → S → PMF Memory
attribute [instance] MemoryController.memoryFintype
namespace MemoryController
variable {G} {i : I} (C : G.MemoryController i)
instance : Nonempty C.Memory := ⟨C.fallback⟩
-- Keep the recursive matcher independent of earlier match expressions in the module.
set_option bootstrap.genMatcherCode false in
/-- Filter a recorded sequence, using no controller state beyond its private memory. -/
noncomputable def filterPast (t : ℕ) (prior : PMF C.Memory) : List G.Stage → S → PMF C.Memory
  | [], _ => prior
  | x :: xs, s =>
    filterPast (t + 1)
      (PMF.observeUpdate prior (C.action t x.1) (x.2 i) C.fallback
        (fun m ↦ C.update t x.1 m x.2 (RawHistory.initialState G ⟨xs, s⟩))) xs s
/-- The private-memory distribution before acting at a complete feasible public history. -/
noncomputable def belief (h : G.History) : PMF C.Memory :=
  C.filterPast 1 (C.initial h.initialState) h.past h.current
@[simp] theorem belief_initial (s : S) : C.belief (History.initial s) = C.initial s := rfl
/-- The behavioral action law obtained by filtering the controller's private memory. -/
noncomputable def behavior : G.Strategy i :=
  fun h ↦ (C.belief h).bind (C.action (h.length + 1) h.current)
end MemoryController

/-- Every player has a clocked finite-private-memory controller inducing this behavioral profile. -/
def FiniteMemoryRealizable (σ : G.Profile) : Prop :=
  ∀ i, ∃ C : G.MemoryController i, C.behavior = σ i
end StochasticGame.Game

open Filter
open scoped Topology
namespace StochasticGame.Game
variable {I S : Type} [Fintype I] [Fintype S]
variable (G : StochasticGame.Game I S)
/-- Approximate Nash incentives for all long enough horizons after each feasible history.
The positive horizon threshold is chosen separately for each history. -/
def SubgameUniform (σ : G.Profile) (ε : ℝ) : Prop :=
  ∀ h : G.History, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ (i : I) (τ : G.Strategy i),
      G.expectedAverageFrom h (G.revise σ i τ) i N ≤ G.expectedAverageFrom h σ i N + ε
/-- Approximate Nash incentives after every feasible history for one lower-limit evaluation. -/
def SubgameLongRun (evaluation : LongRunEvaluation) (σ : G.Profile) (ε : ℝ) : Prop :=
  ∀ (h : G.History) (i : I) (τ : G.Strategy i),
    G.longRunPayoffFrom evaluation h (G.revise σ i τ) i ≤
      G.longRunPayoffFrom evaluation h σ i + ε
/-- Own continuation averages converge, and all deviation upper limits satisfy Nash incentives. -/
def SubgameMean (σ : G.Profile) (ε : ℝ) : Prop :=
  ∀ (h : G.History) (i : I), ∃ L : ℝ,
    Tendsto (fun N ↦ G.expectedAverageFrom h σ i N) atTop (𝓝 L) ∧
      ∀ τ : G.Strategy i, G.limsupExpectedFrom h (G.revise σ i τ) i ≤ L + ε
end StochasticGame.Game

namespace DeterministicGame
variable {I S : Type} (G : StochasticGame.Game I S)
def HasDeterministicTransitions : Prop :=
  ∀ s a, ∃ t, G.transition s a = PMF.pure t

noncomputable def HasUnitPrize : Prop := by
  classical
  exact ∀ s a, ∃ i, ∀ j, G.reward j s a = if j = i then 1 else 0

end DeterministicGame

namespace Cardozo

open StochasticGame

/-- Negative answer to `StochasticSubgamePerfect.uniform_equilibrium`. -/
theorem uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasUniformPayoffs (fun ε σ ↦ G.SubgameUniform σ ε)) := by
  sorry

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_uniform_equilibrium`. -/
theorem finite_memory_uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasUniformPayoffs
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameUniform σ ε)) := by
  sorry

/-- Negative answer to `StochasticSubgamePerfect.path_liminf_equilibrium`. -/
theorem path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .pathLiminf
        (fun ε σ ↦ G.SubgameLongRun .pathLiminf σ ε)) := by
  sorry

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_path_liminf_equilibrium`. -/
theorem finite_memory_path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .pathLiminf
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameLongRun .pathLiminf σ ε)) := by
  sorry

/-- Negative answer to `StochasticSubgamePerfect.expected_liminf_equilibrium`. -/
theorem expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .expectedLiminf
        (fun ε σ ↦ G.SubgameLongRun .expectedLiminf σ ε)) := by
  sorry

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_expected_liminf_equilibrium`. -/
theorem finite_memory_expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .expectedLiminf
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameLongRun .expectedLiminf σ ε)) := by
  sorry

/-- Negative answer to `StochasticSubgamePerfect.limiting_mean_equilibrium`. -/
theorem limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasMeanPayoffs (fun ε σ ↦ G.SubgameMean σ ε)) := by
  sorry

/-- Negative answer to `StochasticSubgamePerfect.finite_memory_limiting_mean_equilibrium`. -/
theorem finite_memory_limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasMeanPayoffs (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameMean σ ε)) := by
  sorry

end Cardozo


/-! Additional subgame-perfect formulations of we-solve Econ-1(d). -/

open Filter
open scoped Topology

namespace StochasticGame

/-- The joint criterion uses one profile for both kinds of evaluation. -/
inductive EvaluationCriterion
  | cesaro
  | discounted
  | joint
  | pathLiminf
  | expectedLiminf
  | mean

/-- Restrictions on the witnessing profile, leaving deviations unrestricted. -/
inductive ProfileKind
  | unrestricted
  | stationary
  | markov
  | finiteMemory
  | periodicMarkov

open scoped Classical in
/-- An ordinary five-player quitting game. The all-wait state carries the
perpetual payoff; every nonempty quitter set is permanent. -/
noncomputable def ordinaryQuittingGame (r : (Fin 5 → Bool) → Fin 5 → ℝ) :
    Game (Fin 5) (Fin 5 → Bool) where
  Action := fun _ _ ↦ Bool
  actionFintype := fun _ _ ↦ inferInstance
  actionNonempty := fun _ _ ↦ inferInstance
  transition := fun s a ↦ PMF.pure (if s = (fun _ ↦ false) then a else s)
  reward := fun i s _ ↦ r s i

namespace Game

variable {I S : Type} (G : Game I S)

/-- Clocked Markov play depends only on the public date and current state.
A periodic Markov profile has one positive common period. -/
def WitnessKind (kind : ProfileKind) (σ : G.Profile) : Prop :=
  match kind with
  | .unrestricted => True
  | .stationary => ∃ a : (i : I) → (s : S) → PMF (G.Action i s),
      ∀ i h, σ i h = a i h.current
  | .markov => ∃ a : (i : I) → ℕ → (s : S) → PMF (G.Action i s),
      ∀ i h, σ i h = a i (h.length + 1) h.current
  | .finiteMemory => G.FiniteMemoryRealizable σ
  | .periodicMarkov => ∃ k : ℕ, 0 < k ∧
      ∃ a : (i : I) → ℕ → (s : S) → PMF (G.Action i s),
        (∀ i t s, a i (t+k) s = a i t s) ∧
        ∀ i h, σ i h = a i (h.length + 1) h.current

variable [Fintype I] [Fintype S]

/-- Uniform Cesàro incentives at an individual feasible history. -/
def CesaroAt (h : G.History) (σ : G.Profile) (ε : ℝ) : Prop :=
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ (i : I) (τ : G.Strategy i),
      G.expectedAverageFrom h (G.revise σ i τ) i N ≤ G.expectedAverageFrom h σ i N + ε

/-- Uniform normalized-discount incentives at one history, with a cutoff
chosen before all sufficiently small positive rates and all deviations. -/
def DiscountedAt (h : G.History) (σ : G.Profile) (ε : ℝ) : Prop :=
  ∃ rate₀ : ℝ, 0 < rate₀ ∧ rate₀ < 1 ∧ ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
    ∀ (i : I) (τ : G.Strategy i),
      G.expectedDiscountedFrom h (G.revise σ i τ) i rate ≤ G.expectedDiscountedFrom h σ i rate + ε

/-- The six continuation incentive criteria, each at a full public history. -/
def IncentivesAt (e : EvaluationCriterion) (h : G.History) (σ : G.Profile) (ε : ℝ) : Prop :=
  match e with
  | .cesaro => G.CesaroAt h σ ε
  | .discounted => G.DiscountedAt h σ ε
  | .joint => G.CesaroAt h σ ε ∧ G.DiscountedAt h σ ε
  | .pathLiminf => ∀ (i : I) (τ : G.Strategy i),
      G.longRunPayoffFrom .pathLiminf h (G.revise σ i τ) i ≤
        G.longRunPayoffFrom .pathLiminf h σ i + ε
  | .expectedLiminf => ∀ (i : I) (τ : G.Strategy i),
      G.longRunPayoffFrom .expectedLiminf h (G.revise σ i τ) i ≤
        G.longRunPayoffFrom .expectedLiminf h σ i + ε
  | .mean => ∀ i : I, ∃ L : ℝ,
      Tendsto (fun N ↦ G.expectedAverageFrom h σ i N) atTop (𝓝 L) ∧
        ∀ τ : G.Strategy i, G.limsupExpectedFrom h (G.revise σ i τ) i ≤ L + ε

/-- Subgame perfection from one prescribed start includes every feasible history
rooted at that start, even those with zero probability under the profile. -/
def SubgameFrom (e : EvaluationCriterion) (s : S) (σ : G.Profile) (ε : ℝ) : Prop :=
  ∀ h : G.History, h.initialState = s → G.IncentivesAt e h σ ε

/-- A single normalized-discount witness and rate cutoff for all starts. -/
def DiscountedWitness (σ : G.Profile) (v : I → S → ℝ) (ε : ℝ) : Prop :=
  ∃ rate₀ : ℝ, 0 < rate₀ ∧ rate₀ < 1 ∧ ∀ (s : S) (i : I) (rate : ℝ), 0 < rate → rate ≤ rate₀ →
    |G.expectedDiscounted s σ i rate - v i s| ≤ ε ∧
      ∀ τ : G.Strategy i,
        G.expectedDiscounted s (G.revise σ i τ) i rate ≤ G.expectedDiscounted s σ i rate + ε

/-- The all-start witness criteria in Econ-1, with the same profile and target
in both components of the joint criterion. -/
def EvaluationWitness (e : EvaluationCriterion) (σ : G.Profile) (v : I → S → ℝ)
    (ε : ℝ) : Prop :=
  match e with
  | .cesaro => G.UniformWitness σ v ε
  | .discounted => G.DiscountedWitness σ v ε
  | .joint => G.UniformWitness σ v ε ∧ G.DiscountedWitness σ v ε
  | .pathLiminf => G.LongRunWitness .pathLiminf σ v ε
  | .expectedLiminf => G.LongRunWitness .expectedLiminf σ v ε
  | .mean => G.MeanWitness σ v ε

/-- All-start subgame-perfect payoff existence with a selected profile class. -/
def HasEvaluationPayoffs (e : EvaluationCriterion) (kind : ProfileKind) : Prop :=
  ∃ v : I → S → ℝ, ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
    G.WitnessKind kind σ ∧ G.EvaluationWitness e σ v ε ∧
      ∀ h : G.History, G.IncentivesAt e h σ ε

/-- Payoff approximation at the prescribed start. The subgame incentive
conditions separately include that initial history. -/
def ApproximationAt (e : EvaluationCriterion) (s : S) (σ : G.Profile) (v : I → ℝ)
    (ε : ℝ) : Prop :=
  let cesaro := ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (i : I) (N : ℕ), N₀ ≤ N →
    |G.expectedAverage s σ i N - v i| ≤ ε
  let discounted := ∃ rate₀ : ℝ, 0 < rate₀ ∧ rate₀ < 1 ∧
    ∀ (i : I) (rate : ℝ), 0 < rate → rate ≤ rate₀ → |G.expectedDiscounted s σ i rate - v i| ≤ ε
  match e with
  | .cesaro => cesaro
  | .discounted => discounted
  | .joint => cesaro ∧ discounted
  | .pathLiminf => ∀ i, |G.longRunPayoff .pathLiminf s σ i - v i| ≤ ε
  | .expectedLiminf => ∀ i, |G.longRunPayoff .expectedLiminf s σ i - v i| ≤ ε
  | .mean => ∀ i, ∃ L : ℝ,
      Tendsto (fun N ↦ G.expectedAverage s σ i N) atTop (𝓝 L) ∧ |L - v i| ≤ ε

/-- The prescribed-start payoff vector precedes the tolerance. The approximation
and incentive cutoffs at the root can be combined by maximum or minimum. -/
def HasPrescribedPayoffs (e : EvaluationCriterion) (kind : ProfileKind) (s : S) : Prop :=
  ∃ v : I → ℝ, ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
    G.WitnessKind kind σ ∧ G.ApproximationAt e s σ v ε ∧ G.SubgameFrom e s σ ε

end Game
end StochasticGame

namespace Cardozo

open StochasticGame

noncomputable section
open scoped BigOperators Classical Topology

/-- Conditional independent mixed actions on the unique survival history at each date. -/
abbrev QuittingCalendar (m : ℕ) := ℕ → Fin m → PMF Bool

def quittingWeight {m : ℕ} (p : QuittingCalendar m) (t : ℕ) (a : Fin m → Bool) : ℝ :=
  ∏ i, (p t i (a i)).toReal

def quittingSurvival {m : ℕ} (p : QuittingCalendar m) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, quittingWeight p (n+j) (fun _ ↦ false)

def quittingPartialMass {m : ℕ} (p : QuittingCalendar m) (n k : ℕ) (a : Fin m → Bool) : ℝ :=
  if a = (fun _ ↦ false) then 0 else
    ∑ j ∈ Finset.range k, quittingSurvival p n j * quittingWeight p (n+j) a

/-- Probability of the first quitter set, summed over all finite first-exit dates. -/
def quittingMass {m : ℕ} (p : QuittingCalendar m) (n : ℕ) (a : Fin m → Bool) : ℝ :=
  ⨆ k : ℕ, quittingPartialMass p n k a

/-- Expected terminal prize, including the payoff on the event of perpetual continuation. -/
def quittingTerminalPayoff {m : ℕ} (r : (Fin m → Bool) → Fin m → ℝ)
    (p : QuittingCalendar m) (n : ℕ) (i : Fin m) : ℝ :=
  (∑ a, quittingMass p n a * r a i) +
    (1 - ∑ a, quittingMass p n a) * r (fun _ ↦ false) i

def quittingRevise {m : ℕ} (p : QuittingCalendar m) (i : Fin m) (q : ℕ → PMF Bool) :
    QuittingCalendar m := fun n ↦ Function.update (p n) i (q n)

/-- Every survival history is tested against every unilateral behavioral deviation. -/
def QuittingTerminalSPE {m : ℕ} (r : (Fin m → Bool) → Fin m → ℝ)
    (p : QuittingCalendar m) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin m) (q : ℕ → PMF Bool),
    quittingTerminalPayoff r (quittingRevise p i q) n i ≤ quittingTerminalPayoff r p n i + ε

end


theorem ordinary_quitting_counterexample :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ),
      0 < ε ∧ r (fun _ ↦ false) = (fun i ↦ if i = 0 then 1 else -1) ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        ¬ (ordinaryQuittingGame r).SubgameFrom e (fun _ ↦ false) σ ε := by
  sorry

theorem common_counterexample_all_criteria :
    ∃ (G : Game (Fin 5) (Fin 5 → Bool)) (s₀ : Fin 5 → Bool) (ε : ℝ),
      0 < ε ∧ ∀ (e : EvaluationCriterion) (σ : G.Profile), ¬ G.SubgameFrom e s₀ σ ε := by
  sorry

theorem all_start_criteria_false (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs e kind) := by
  sorry

theorem prescribed_start_criteria_false (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e kind s) := by
  sorry

theorem discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .unrestricted) := by
  sorry

theorem finite_memory_discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .finiteMemory) := by
  sorry

theorem joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .unrestricted) := by
  sorry

theorem finite_memory_joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .finiteMemory) := by
  sorry

theorem stationary_all_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs e .stationary) := by
  sorry

theorem markov_all_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs e .markov) := by
  sorry

theorem stationary_prescribed_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e .stationary s) := by
  sorry

theorem markov_prescribed_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e .markov s) := by
  sorry

theorem periodic_markov_prescribed_start_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S) (s : S),
      G.HasPrescribedPayoffs e .periodicMarkov s) := by
  sorry

/-! Individually stated stationary and Markov refinements. -/

theorem stationary_uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .cesaro .stationary) := by
  sorry

theorem markov_uniform_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .cesaro .markov) := by
  sorry

theorem stationary_path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .pathLiminf .stationary) := by
  sorry

theorem markov_path_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .pathLiminf .markov) := by
  sorry

theorem stationary_expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .expectedLiminf .stationary) := by
  sorry

theorem markov_expected_liminf_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .expectedLiminf .markov) := by
  sorry

theorem stationary_limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .mean .stationary) := by
  sorry

theorem markov_limiting_mean_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .mean .markov) := by
  sorry

theorem stationary_joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .stationary) := by
  sorry

theorem markov_joint_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .joint .markov) := by
  sorry

theorem stationary_discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .stationary) := by
  sorry

theorem markov_discounted_equilibrium_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasEvaluationPayoffs .discounted .markov) := by
  sorry

theorem ordinary_stationary_counterexample :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ), 0 < ε ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        (ordinaryQuittingGame r).WitnessKind .stationary σ →
        ¬ (ordinaryQuittingGame r).IncentivesAt e
          (Game.History.initial (fun _ ↦ false)) σ ε := by
  sorry

theorem ordinary_stationary_existence_false (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), ∃ v : I → ℝ, ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.WitnessKind .stationary σ ∧ G.ApproximationAt e s σ v ε ∧
          G.IncentivesAt e (Game.History.initial s) σ ε) := by
  sorry

theorem signed_recursive_counterexample :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ),
      0 < ε ∧ r (fun _ ↦ false) = 0 ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        ¬ (ordinaryQuittingGame r).SubgameFrom e (fun _ ↦ false) σ ε := by
  sorry

theorem unit_prize_uniform_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S), DeterministicGame.HasDeterministicTransitions G →
      DeterministicGame.HasUnitPrize G → G.HasEvaluationPayoffs .cesaro .unrestricted) := by
  sorry

theorem terminal_quitting_spe_false :
    ¬ (∀ m : ℕ, 2 ≤ m → ∀ (r : (Fin m → Bool) → Fin m → ℝ) (ε : ℝ),
      0 < ε → ∃ p : QuittingCalendar m, QuittingTerminalSPE r p ε) := by
  sorry

theorem unit_prize_all_criteria_false (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S), DeterministicGame.HasDeterministicTransitions G →
      DeterministicGame.HasUnitPrize G → G.HasEvaluationPayoffs e kind) := by
  sorry

end Cardozo

/-! Qualitative objectives and binary state reward games. -/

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

/-- Probability of the history-dependent qualitative objective. -/
noncomputable def QualitativePayoffFrom (obj : QualitativeObjective S)
    (h : G.History) (σ : G.Profile) : ℝ := by
  classical
  exact ∫ ω, if G.QualitativeEvent obj h ω then (1 : ℝ) else 0 ∂G.lawFrom h σ

/-- The same requirement from a prescribed initial state, retaining every
feasible recorded history rooted there. -/
def QualitativeSPEFrom (obj : I → QualitativeObjective S) (s : S)
    (σ : G.Profile) (ε : ℝ) : Prop :=
  ∀ (h : G.History), h.initialState = s → ∀ (i : I) (τ : G.Strategy i),
    G.QualitativePayoffFrom (obj i) h (G.revise σ i τ) ≤
      G.QualitativePayoffFrom (obj i) h σ + ε


end Game
end StochasticGame

namespace Cardozo

open StochasticGame

theorem binary_stage_prescribed_false
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), G.HasBinaryStateRewards → G.EventuallyConstantStates →
      G.HasPrescribedPayoffs e kind s) := by
  sorry

theorem buchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .buchi (good i)) s σ ε) := by
  sorry

theorem cobuchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .coBuchi (good i)) s σ ε) := by
  sorry

theorem two_priority_parity_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (priority : I → S → Fin 2), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .parity (priority i)) s σ ε) := by
  sorry

theorem reachability_safety_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop) (safety : I → Bool), G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.QualitativeSPEFrom
        (fun i ↦ if safety i then .safety (good i) else .reachability (good i)) s σ ε) := by
  sorry

/-! Deterministic qualitative counterexamples with exactly seven players. -/

theorem det_binary_stage_prescribed_false
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.HasBinaryStateRewards → G.EventuallyConstantStates →
      G.HasPrescribedPayoffs e kind s) := by
  sorry

theorem det_buchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .buchi (good i)) s σ ε) := by
  sorry

theorem det_cobuchi_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .coBuchi (good i)) s σ ε) := by
  sorry

theorem det_two_priority_parity_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (priority : I → S → Fin 2), Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G →
      G.EventuallyConstantStates → ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.QualitativeSPEFrom (fun i ↦ .parity (priority i)) s σ ε) := by
  sorry

theorem det_reachability_safety_spe_prescribed_false :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S) (good : I → S → Prop) (safety : I → Bool),
      Fintype.card I = 7 → DeterministicGame.HasDeterministicTransitions G → G.EventuallyConstantStates →
      ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.QualitativeSPEFrom
        (fun i ↦ if safety i then .safety (good i) else .reachability (good i)) s σ ε) := by
  sorry

end Cardozo
