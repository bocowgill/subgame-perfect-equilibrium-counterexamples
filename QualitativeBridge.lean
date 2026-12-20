module

public import QualitativeQuestions
public import BlockAverageLimits
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics


/-! Continuation incentive tests and qualitative objectives in games whose
state-reward paths eventually stay constant. -/

@[expose] public section

open StochasticGame MeasureTheory Filter
open scoped Topology

namespace StochasticGame.Game

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

omit [Fintype I] [Fintype S] in
theorem buchi_of_eventualState (good : S → Prop) (h : G.History)
    (ω : ℕ → G.Turn) {s : S} (hs : ∀ᶠ n in atTop, (ω n).1.current = s) :
    G.QualitativeEvent (.buchi good) h ω ↔ good s := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hs
  constructor
  · intro he
    obtain ⟨k,hk,hg⟩ := he K
    simpa only [hK k hk] using hg
  · intro hg n
    refine ⟨max n K, le_max_left _ _, ?_⟩
    rwa [hK _ (le_max_right _ _)]

omit [Fintype I] [Fintype S] in
theorem coBuchi_of_eventualState (good : S → Prop) (h : G.History)
    (ω : ℕ → G.Turn) {s : S} (hs : ∀ᶠ n in atTop, (ω n).1.current = s) :
    G.QualitativeEvent (.coBuchi good) h ω ↔ good s := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hs
  constructor
  · rintro ⟨n,hn⟩
    simpa only [hK _ (le_max_right n K)] using hn (max n K) (le_max_left _ _)
  · intro hg
    exact ⟨K,fun k hk ↦ by rwa [hK k hk]⟩

/-- A reward given by a state indicator has this pathwise average limit
whenever the input trajectory eventually stays at one state. -/
theorem pathLiminf_of_indicator (i : I) (good : S → Prop) [DecidablePred good]
    (hr : ∀ s a, G.reward i s a = if good s then (1 : ℝ) else 0)
    (ω : ℕ → G.Turn) {s : S} (hs : ∀ᶠ n in atTop, (ω n).1.current = s) :
    (G.rewardProcess i).pathLiminf ω = if good s then 1 else 0 := by
  have hh : Tendsto (fun n ↦ G.stageReward i (ω n)) atTop
      (𝓝 (if good s then (1 : ℝ) else 0)) := by
    apply tendsto_const_nhds.congr'
    exact hs.mono fun n hn ↦ by
      change (if good s then (1 : ℝ) else 0) = G.reward i (ω n).1.current (ω n).2
      rw [hr,hn]
  exact hh.cesaro.liminf_eq

/-- Each of the six continuation criteria implies the terminal incentive
inequality whenever the honest and all revised expected averages converge
to their expected pathwise lower limits at the specified history. -/
theorem path_of_criterion_of_convergence (e : EvaluationCriterion) {h : G.History}
    {σ : G.Profile} {ε : ℝ}
    (hc : ∀ (ρ : G.Profile) (i : I), Tendsto (G.expectedAverageFrom h ρ i) atTop
      (𝓝 (G.expectedPathLiminfFrom h ρ i)))
    (he : G.IncentivesAt e h σ ε) :
    ∀ (i : I) (τ : G.Strategy i), G.expectedPathLiminfFrom h (G.revise σ i τ) i ≤
      G.expectedPathLiminfFrom h σ i + ε := by
  have discounted (hdisc : G.DiscountedAt h σ ε) (i : I) (τ : G.Strategy i) :
      G.expectedPathLiminfFrom h (G.revise σ i τ) i ≤ G.expectedPathLiminfFrom h σ i + ε := by
    by_contra! hbad
    let δ := (G.expectedPathLiminfFrom h (G.revise σ i τ) i -
      G.expectedPathLiminfFrom h σ i - ε)/3
    have hδ : 0 < δ := by dsimp [δ]; linarith only [hbad]
    obtain ⟨r₀,hr₀,_,hreg⟩ := hdisc
    obtain ⟨r₁,hr₁,_,hdev⟩ := Cardozo.discounted_close_of_expected_convergence
      (G.rewardProcess i) (G.lawFrom h (G.revise σ i τ)) (hc (G.revise σ i τ) i) hδ
    obtain ⟨r₂,hr₂,_,hhon⟩ := Cardozo.discounted_close_of_expected_convergence
      (G.rewardProcess i) (G.lawFrom h σ) (hc σ i) hδ
    let r := min r₀ (min r₁ r₂)
    have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
    have hdevnorm := hdev r hr ((min_le_right _ _).trans (min_le_left _ _))
    have hhonnorm := hhon r hr ((min_le_right _ _).trans (min_le_right _ _))
    change ‖G.expectedDiscountedFrom h (G.revise σ i τ) i r -
      G.expectedPathLiminfFrom h (G.revise σ i τ) i‖ ≤ δ at hdevnorm
    change ‖G.expectedDiscountedFrom h σ i r - G.expectedPathLiminfFrom h σ i‖ ≤ δ at hhonnorm
    rw [Real.norm_eq_abs] at hdevnorm hhonnorm
    have hdev' := abs_le.mp hdevnorm
    have hhon' := abs_le.mp hhonnorm
    have hreg' := hreg r hr (min_le_left _ _) i τ
    dsimp [δ] at hδ hdev' hhon'
    linarith only [hδ,hdev'.1,hhon'.2,hreg']
  cases e with
  | cesaro =>
    intro i τ
    obtain ⟨N,_,hN⟩ := he
    exact le_of_tendsto_of_tendsto (hc (G.revise σ i τ) i)
      ((hc σ i).add_const ε)
      ((eventually_ge_atTop N).mono fun n hn ↦ hN n hn i τ)
  | discounted => exact discounted he
  | joint => exact discounted he.2
  | pathLiminf => exact he
  | expectedLiminf =>
    intro i τ
    have hreg := he i τ
    change G.liminfExpectedFrom h (G.revise σ i τ) i ≤ G.liminfExpectedFrom h σ i + ε at hreg
    rw [show G.liminfExpectedFrom h (G.revise σ i τ) i = _ from (hc (G.revise σ i τ) i).liminf_eq,
      show G.liminfExpectedFrom h σ i = _ from (hc σ i).liminf_eq] at hreg
    exact hreg
  | mean =>
    intro i τ
    obtain ⟨L,hL,hreg⟩ := he i
    have hL' := tendsto_nhds_unique hL (hc σ i)
    have hh := hreg τ
    rw [show G.limsupExpectedFrom h (G.revise σ i τ) i = _ from (hc (G.revise σ i τ) i).limsup_eq,
      hL'] at hh
    exact hh

end StochasticGame.Game
