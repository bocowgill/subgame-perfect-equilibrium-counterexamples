module

public import FormalConjecturesForMathlib.GameTheory.StochasticGame.SubgamePerfect
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Transfers between the four evaluations in FC #7960, with the original profiles. -/

open Filter MeasureTheory StochasticGame
open scoped Topology

namespace Transfer

theorem lower {x : ℕ → ℝ} {M : ℝ} (hx : ∀ k, ‖x k‖ ≤ M) :
    IsBoundedUnder (· ≥ ·) atTop x :=
  isBoundedUnder_of_eventually_ge (a := -M)
    (.of_forall fun k ↦ (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (hx k))).1)

theorem upper {x : ℕ → ℝ} {M : ℝ} (hx : ∀ k, ‖x k‖ ≤ M) :
    IsBoundedUnder (· ≤ ·) atTop x :=
  isBoundedUnder_of_eventually_le (a := M)
    (.of_forall fun k ↦ (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (hx k))).2)

theorem comparison {x y : ℕ → ℝ} {M e : ℝ} (hx : ∀ k, ‖x k‖ ≤ M)
    (hy : ∀ k, ‖y k‖ ≤ M) (h : ∀ᶠ k in atTop, x k ≤ y k + e) :
    liminf x atTop ≤ liminf y atTop + e :=
  liminf_le_of_le (lower hx) fun _ hb ↦
    sub_le_iff_le_add.mp (le_liminf_of_le (upper hy).isCoboundedUnder_ge
      ((hb.and h).mono fun _ hk ↦ sub_le_iff_le_add.mpr (hk.1.trans hk.2)))


variable {Ω : Type} [MeasurableSpace Ω] (X : BoundedPayoffs.Process Ω)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem cut_converges (ω : Ω) :
    Tendsto (fun k ↦ min (X.average k ω) (X.pathLiminf ω)) atTop (𝓝 (X.pathLiminf ω)) :=
  tendsto_order.mpr
    ⟨fun _ h ↦ (eventually_lt_of_lt_liminf (u := fun k ↦ X.average k ω)
      h (lower (fun k ↦ X.norm_average_le k ω))).mono fun _ hk ↦ lt_min hk h,
     fun _ h ↦ .of_forall fun _ ↦ lt_of_le_of_lt (min_le_right _ _) h⟩

theorem cut_integral :
    Tendsto (fun k ↦ ∫ ω, min (X.average k ω) (X.pathLiminf ω) ∂μ) atTop
      (𝓝 (X.expectedPathLiminf μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ X.bound)
    (F := fun k ω ↦ min (X.average k ω) (X.pathLiminf ω)) (f := X.pathLiminf)
    (fun k ↦ ((X.measurable_average k).min X.measurable_pathLiminf).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ .of_forall fun ω ↦
      (le_total (X.average k ω) (X.pathLiminf ω)).elim
        (fun h ↦ (congrArg (fun a : ℝ ↦ ‖a‖) (min_eq_left h)).trans_le (X.norm_average_le k ω))
        (fun h ↦ (congrArg (fun a : ℝ ↦ ‖a‖) (min_eq_right h)).trans_le (X.norm_pathLiminf_le ω)))
    (.of_forall (cut_converges X))

/-- Bounded Fatou on the actual processes. No convergence is assumed for a deviation. -/
theorem path_le_expected : X.expectedPathLiminf μ ≤ X.liminfExpected μ :=
  (cut_integral X μ).liminf_eq.ge.trans <|
    liminf_le_liminf
      (.of_forall fun k ↦ integral_mono
        (f := fun ω ↦ min (X.average k ω) (X.pathLiminf ω)) (g := X.average k)
        ((X.integrable_average μ k).inf (X.integrable_pathLiminf μ))
        (X.integrable_average μ k) (fun ω ↦ min_le_left (X.average k ω) (X.pathLiminf ω)))
      (cut_integral X μ).isBoundedUnder_ge
      (upper (X.norm_expectedAverage_le μ)).isCoboundedUnder_ge

theorem of_ae_convergence
    (h : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun k ↦ X.average k ω) atTop (𝓝 l)) :
    Tendsto (X.expectedAverage μ) atTop (𝓝 (X.expectedPathLiminf μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ X.bound)
    (F := X.average) (f := X.pathLiminf)
    (fun k ↦ (X.measurable_average k).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ .of_forall (X.norm_average_le k))
    (h.mono fun ω hw ↦ hw.elim fun l hl ↦
      Eq.mp (congrArg (fun a : ℝ ↦ Tendsto (fun k ↦ X.average k ω) atTop (𝓝 a))
        (show l = X.pathLiminf ω from hl.liminf_eq.symm)) hl)

#print axioms path_le_expected

variable {I S : Type} [Fintype I] [Fintype S] {G : StochasticGame.Game I S}
  {σ : G.Profile} {v : I → S → ℝ} {ε : ℝ}

theorem subgame_expected (hu : G.SubgameUniform σ ε) :
    G.SubgameLongRun .expectedLiminf σ ε :=
  fun h i τ ↦ (hu h).elim fun N hN ↦
    comparison (G.norm_expectedAverageFrom_le h (G.revise σ i τ) i)
      (G.norm_expectedAverageFrom_le h σ i)
      ((eventually_ge_atTop N).mono fun k hk ↦ hN.2 k hk i τ)

theorem root_interval (h : G.UniformWitness σ v ε) (s : S) (i : I) :
    |G.liminfExpectedFrom (.initial s) σ i - v i s| ≤ ε :=
  h.elim fun N hN ↦
    let low := lower (G.norm_expectedAverage_le s σ i)
    let high := upper (G.norm_expectedAverage_le s σ i)
    let hw := fun k hk ↦ abs_le.mp (hN.2 s i k hk).1
    abs_le.mpr
      ⟨le_sub_iff_add_le.mpr <| le_liminf_of_le high.isCoboundedUnder_ge
        ((eventually_ge_atTop N).mono fun k hk ↦ le_sub_iff_add_le.mp (hw k hk).1),
       sub_le_iff_le_add.mpr <| liminf_le_of_le low fun _ hb ↦
         let hw' := (hb.and (eventually_ge_atTop N)).exists
         hw'.elim fun k hk ↦ hk.1.trans (sub_le_iff_le_add.mp (hw k hk.2).2)⟩

theorem root_expected (h : G.UniformWitness σ v ε) (hu : G.SubgameUniform σ ε) :
    G.LongRunWitness .expectedLiminf σ v ε :=
  fun s i ↦ ⟨root_interval h s i, fun τ ↦ subgame_expected hu (.initial s) i τ⟩

#print axioms root_expected

/-- Convergence is required only for the specified, honest profile. -/
def HonestConvergence (σ : G.Profile) : Prop :=
  ∀ (h : G.History) (i : I), ∀ᵐ ω ∂(G.lawFrom h σ),
    ∃ l, Tendsto (fun k ↦ (G.rewardProcess i).average k ω) atTop (𝓝 l)

theorem subgame_mean (hu : G.SubgameUniform σ ε)
    (hc : ∀ (h : G.History) (i : I), ∃ l,
      Tendsto (G.expectedAverageFrom h σ i) atTop (𝓝 l)) :
    G.SubgameMean σ ε :=
  fun h i ↦ (hc h i).elim fun l hl ↦
    ⟨l, hl, fun τ ↦ (hu h).elim fun N hN ↦
      let he := hl.add_const ε
      (limsup_le_limsup (u := G.expectedAverageFrom h (G.revise σ i τ) i)
        (v := fun k ↦ G.expectedAverageFrom h σ i k + ε)
        ((eventually_ge_atTop N).mono fun k hk ↦ hN.2 k hk i τ)
        (lower (G.norm_expectedAverageFrom_le h (G.revise σ i τ) i)).isCoboundedUnder_le
        he.isBoundedUnder_le).trans_eq he.limsup_eq⟩

theorem root_mean (h : G.UniformWitness σ v ε) (hm : G.SubgameMean σ ε) :
    G.MeanWitness σ v ε :=
  fun s i ↦ (hm (.initial s) i).elim fun l hl ↦
    ⟨l, hl.1, Eq.mp (congrArg (fun a : ℝ ↦ |a - v i s| ≤ ε)
      (show G.liminfExpectedFrom (.initial s) σ i = l from hl.1.liminf_eq))
      (root_interval h s i), hl.2⟩

#print axioms subgame_mean
#print axioms root_mean

theorem subgame_path (hu : G.SubgameUniform σ ε) (hc : HonestConvergence σ) :
    G.SubgameLongRun .pathLiminf σ ε :=
  fun h i τ ↦
    let eq := (of_ae_convergence (G.rewardProcess i) (G.lawFrom h σ) (hc h i)).liminf_eq
    (path_le_expected (G.rewardProcess i) (G.lawFrom h (G.revise σ i τ))).trans
      ((subgame_expected hu h i τ).trans_eq (congrArg (· + ε) eq))

theorem root_path (h : G.UniformWitness σ v ε) (hu : G.SubgameUniform σ ε)
    (hc : HonestConvergence σ) : G.LongRunWitness .pathLiminf σ v ε :=
  fun s i ↦
    let eq := (of_ae_convergence (G.rewardProcess i)
      (G.lawFrom (.initial s) σ) (hc (.initial s) i)).liminf_eq
    ⟨Eq.mp (congrArg (fun a : ℝ ↦ |a - v i s| ≤ ε) eq) (root_interval h s i),
      fun τ ↦ subgame_path hu hc (.initial s) i τ⟩

/-- The same witnesses work for every evaluation. Extra admissibility constraints
on the profile, including FC finite memory, can be retained unchanged. -/
theorem all_evaluations (h : G.UniformWitness σ v ε)
    (hu : G.SubgameUniform σ ε) (hc : HonestConvergence σ) :
    (G.MeanWitness σ v ε ∧ G.SubgameMean σ ε) ∧
      ∀ e : LongRunEvaluation, G.LongRunWitness e σ v ε ∧ G.SubgameLongRun e σ ε :=
  let hm := subgame_mean hu fun a i ↦
    ⟨_, of_ae_convergence (G.rewardProcess i) (G.lawFrom a σ) (hc a i)⟩
  ⟨⟨root_mean h hm, hm⟩, fun
    | .pathLiminf => ⟨root_path h hu hc, subgame_path hu hc⟩
    | .expectedLiminf => ⟨root_expected h hu, subgame_expected hu⟩⟩

#print axioms all_evaluations
end Transfer
