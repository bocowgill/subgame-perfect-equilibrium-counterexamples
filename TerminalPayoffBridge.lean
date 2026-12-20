module

public import QuittingPayoffTable
public import Transfer
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import FormalConjecturesForMathlib.GameTheory.StochasticGame.FiniteMemory

@[expose] public section

/-!
Reduction of the eight exact FC #7960 questions to the all-history terminal
regret obstruction for Cardozo's game. The path and expected average convergence
holds for every behavioral profile, including profiles with a unilateral deviation.
-/

open StochasticGame MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Cardozo

theorem ae_next_kernel (σ : game.Profile) (x : game.Turn) :
    ∀ᵐ y ∂game.nextKernel σ x, y.1.current = nextState x.1.current x.2 := by
  rw [ae_iff_of_countable]
  intro y hy
  change (game.nextTurn σ x).toMeasure {y} ≠ 0 at hy
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hy
  have hn := (game.nextTurn_history_of_mem_support σ x y
    ((PMF.mem_support_iff _ _).2 hy)).2.1
  change (PMF.pure (nextState x.1.current x.2)) y.1.current ≠ 0 at hn
  by_contra hne
  exact hn (PMF.pure_apply_of_ne _ _ hne)

theorem ae_adjacent (σ : game.Profile) (h : game.History) (n : ℕ) :
    ∀ᵐ ω ∂game.lawFrom h σ,
      (ω (n+1)).1.current = nextState (ω n).1.current (ω n).2 := by
  let u : (Finset.Iic n → game.Turn) × game.Turn → Prop := fun z =>
    z.2.1.current = nextState (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1.current
      (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
  have hu : ∀ᵐ z ∂((game.lawFrom h σ).map (Preorder.frestrictLe n) ⊗ₘ
      game.turnKernel σ n), u z := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (Set.to_countable _).measurableSet
    · exact ae_of_all _ fun z => ae_next_kernel σ (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  have he : (game.lawFrom h σ).map (Preorder.frestrictLe n) ⊗ₘ game.turnKernel σ n =
      (game.lawFrom h σ).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [he] at hu
  exact ae_of_ae_map (by fun_prop) hu

theorem convergent_states (ω : ℕ → game.Turn)
    (hstep : ∀ n, (ω (n+1)).1.current = nextState (ω n).1.current (ω n).2) :
    ∃ s : State, ∀ᶠ n in atTop, (ω n).1.current = s := by
  by_cases hlive : ∀ n, (ω n).1.current = live
  · exact ⟨live, Eventually.of_forall hlive⟩
  · push Not at hlive
    obtain ⟨n, hn⟩ := hlive
    refine ⟨(ω n).1.current, (eventually_ge_atTop n).mono ?_⟩
    intro k hk
    have hkeep : ∀ d, (ω (n+d)).1.current = (ω n).1.current := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        calc
          (ω (n+(d+1))).1.current = nextState (ω (n+d)).1.current (ω (n+d)).2 := hstep _
          _ = (ω (n+d)).1.current := next_permanent (fun h' ↦ hn (ih.symm.trans h')) _
          _ = _ := ih
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hkeep d

theorem all_profile_converges (σ : game.Profile) : Transfer.HonestConvergence σ := by
  intro h i
  filter_upwards [ae_all_iff.2 (ae_adjacent σ h)] with ω hs
  obtain ⟨s, he⟩ := convergent_states ω hs
  have hr : Tendsto (fun n ↦ game.stageReward i (ω n)) atTop (𝓝 (prize s i)) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    exact he.mono (fun n hn ↦ by change prize (ω n).1.current i = prize s i; rw [hn])
  exact ⟨prize s i, hr.cesaro⟩

theorem expected_converges (h : game.History) (σ : game.Profile) (i : Player) :
    Tendsto (game.expectedAverageFrom h σ i) atTop
      (𝓝 (game.expectedPathLiminfFrom h σ i)) :=
  Transfer.of_ae_convergence (game.rewardProcess i) (game.lawFrom h σ)
    (all_profile_converges σ h i)

theorem expected_liminf_eq (h : game.History) (σ : game.Profile) (i : Player) :
    game.liminfExpectedFrom h σ i = game.expectedPathLiminfFrom h σ i :=
  (expected_converges h σ i).liminf_eq

theorem expected_limsup_eq (h : game.History) (σ : game.Profile) (i : Player) :
    game.limsupExpectedFrom h σ i = game.expectedPathLiminfFrom h σ i :=
  (expected_converges h σ i).limsup_eq

theorem path_of_uniform {σ : game.Profile} {ε : ℝ} (hu : game.SubgameUniform σ ε) :
    game.SubgameLongRun .pathLiminf σ ε :=
  Transfer.subgame_path hu (all_profile_converges σ)

theorem path_of_expected_liminf {σ : game.Profile} {ε : ℝ}
    (hl : game.SubgameLongRun .expectedLiminf σ ε) :
    game.SubgameLongRun .pathLiminf σ ε := by
  intro h i τ
  have hw := hl h i τ
  change game.liminfExpectedFrom h (game.revise σ i τ) i ≤
    game.liminfExpectedFrom h σ i + ε at hw
  rw [expected_liminf_eq, expected_liminf_eq] at hw
  exact hw

theorem path_of_mean {σ : game.Profile} {ε : ℝ} (hm : game.SubgameMean σ ε) :
    game.SubgameLongRun .pathLiminf σ ε := by
  intro h i τ
  obtain ⟨L, hL, hτ⟩ := hm h i
  have he : L = game.expectedPathLiminfFrom h σ i :=
    tendsto_nhds_unique hL (expected_converges h σ i)
  have hw := hτ τ
  rw [expected_limsup_eq, he] at hw
  exact hw

/-- This is the remaining game-specific obstruction required by all eight questions. -/
def NoPathProfile : Prop :=
  ∀ σ : game.Profile, ¬ game.SubgameLongRun .pathLiminf σ (tolerance / 2)

theorem half_tolerance_pos : 0 < tolerance / 2 :=
  div_pos tolerance_pos (by norm_num)

theorem not_uniform_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasUniformPayoffs (fun ε σ ↦ G.SubgameUniform σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hu, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ (path_of_uniform hu)

theorem not_finite_memory_uniform_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasUniformPayoffs
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameUniform σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hσ, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ (path_of_uniform hσ.2)

theorem not_path_liminf_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .pathLiminf
        (fun ε σ ↦ G.SubgameLongRun .pathLiminf σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hl, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ hl

theorem not_finite_memory_path_liminf_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .pathLiminf
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameLongRun .pathLiminf σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hσ, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ hσ.2

theorem not_expected_liminf_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .expectedLiminf
        (fun ε σ ↦ G.SubgameLongRun .expectedLiminf σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hl, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ (path_of_expected_liminf hl)

theorem not_finite_memory_expected_liminf_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasLongRunPayoffs .expectedLiminf
        (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameLongRun .expectedLiminf σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hσ, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ (path_of_expected_liminf hσ.2)

theorem not_limiting_mean_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasMeanPayoffs (fun ε σ ↦ G.SubgameMean σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hm, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ (path_of_mean hm)

theorem not_finite_memory_limiting_mean_equilibrium (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] (G : Game I S),
      G.HasMeanPayoffs (fun ε σ ↦ G.FiniteMemoryRealizable σ ∧ G.SubgameMean σ ε)) := by
  intro hex
  obtain ⟨v, hv⟩ := hex Player State game
  obtain ⟨σ, hσ, _⟩ := hv (tolerance / 2) half_tolerance_pos
  exact hno σ (path_of_mean hσ.2)

#print axioms all_profile_converges
#print axioms expected_converges
#print axioms not_uniform_equilibrium
#print axioms not_finite_memory_uniform_equilibrium
#print axioms not_path_liminf_equilibrium
#print axioms not_finite_memory_path_liminf_equilibrium
#print axioms not_expected_liminf_equilibrium
#print axioms not_finite_memory_expected_liminf_equilibrium
#print axioms not_limiting_mean_equilibrium
#print axioms not_finite_memory_limiting_mean_equilibrium

end Cardozo
