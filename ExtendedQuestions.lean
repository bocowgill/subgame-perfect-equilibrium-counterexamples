module

public import FormalConjecturesForMathlib.GameTheory.StochasticGame.SubgamePerfect
public import FormalConjecturesForMathlib.GameTheory.StochasticGame.FiniteMemory

/-! Additional precise subgame-perfect refinements of we-solve Econ-1(a)--(d).
The original eight FC declarations remain separate. -/

@[expose] public section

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
