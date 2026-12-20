module

public import DiscountedPayoffBridge

/-! Ordinary Nash incentives for stationary profiles in Cardozo's game imply
all-history terminal incentives, since the unique live state fixes every
surviving public action record. The deviations remain unrestricted. -/

@[expose] public section

open StochasticGame Filter
open scoped Classical Topology

namespace Cardozo

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] game

/-- Every live feasible history is the unique all-wait history of its length. -/
private theorem canonical_of_live (h : game.History) (hh : h.current = live) :
    h = liveHistory h.length := by
  refine (Game.History.induction (motive := fun h : game.History ↦
    h.current = live → h = liveHistory h.length) h ?_ ?_) hh
  · intro s hs
    change s = live at hs
    subst s
    rfl
  · intro h a s hp ih hs
    change s = live at hs
    have hnext : s = nextState h.current a := by
      by_contra hn
      apply hp
      change PMF.pure (nextState h.current a) s = 0
      exact PMF.pure_apply_of_ne _ _ hn
    have hprev : h.current = live := by
      by_contra hn
      exact hn ((next_permanent hn a).symm.trans (hnext.symm.trans hs))
    have ha : a = live := by
      simpa only [hprev, next_live] using hnext.symm.trans hs
    have hext : h.extend a s hp = nextHistory h a := by
      apply Subtype.ext
      change (⟨h.past ++ [⟨h.current, a⟩], s⟩ : game.RawHistory) =
        ⟨h.past ++ [⟨h.current, a⟩], nextState h.current a⟩
      rw [hnext]
    rw [hext]
    subst a
    rw [nextHistory_length, liveHistory]
    exact congrArg (fun h : game.History ↦ nextHistory h live) (ih hprev)

/-- Identical surviving action calendars give identical finite truncations
of the terminal payoff at the two respective starting dates. -/
private theorem terminalTrunc_eq_of_shift {σ η : game.Profile} {m n : ℕ}
    (he : ∀ t, calendarProb σ (m+t) = calendarProb η (n+t))
    (i : Player) (N : ℕ) :
    terminalTrunc σ i N m = terminalTrunc η i N n := by
  induction N generalizing m n with
  | zero => rfl
  | succ N ih =>
    have hnow := he 0
    simp only [Nat.add_zero] at hnow
    have hlater : ∀ t, calendarProb σ ((m+1)+t) = calendarProb η ((n+1)+t) := by
      intro t
      simpa only [Nat.add_assoc] using he (1+t)
    rw [terminalTrunc, terminalTrunc, hnow, ih hlater]

/-- The finite truncations converge to the actual terminal payoff, also on
histories with zero probability under the profile. -/
private theorem calendarValue_eq_of_shift {σ η : game.Profile} {m n : ℕ}
    (he : ∀ t, calendarProb σ (m+t) = calendarProb η (n+t)) (i : Player) :
    calendarValue σ m i = calendarValue η n i := by
  apply tendsto_nhds_unique (terminalTrunc_converges σ m i)
  exact (tendsto_congr (fun N ↦ terminalTrunc_eq_of_shift he i N)).2
    (terminalTrunc_converges η n i)

private theorem stationary_calendar_const {σ : game.Profile}
    (hs : game.WitnessKind .stationary σ) (m n : ℕ) :
    calendarProb σ m = calendarProb σ n := by
  obtain ⟨a,ha⟩ := hs
  funext i
  unfold calendarProb
  rw [ha i (liveHistory m), ha i (liveHistory n)]
  let b : Player → State → PMF Bool := a
  change ((b i (liveHistory m).current) true).toReal =
    ((b i (liveHistory n).current) true).toReal
  simp only [liveHistory_current]

/-- Transplant a continuation deviation at date `n` to the initial live
history. Actions taken at permanent states cannot affect the payoff. -/
private def transplant (i : Player) (τ : game.Strategy i) (n : ℕ) :
    game.Strategy i := fun h ↦ τ (liveHistory (n+h.length))

/-- For a stationary profile, terminal Nash incentives at the live start
force terminal Nash incentives at each feasible history. -/
theorem stationary_path_of_initial {σ : game.Profile} {ε : ℝ}
    (hs : game.WitnessKind .stationary σ) (hε : 0 ≤ ε)
    (hr : game.IncentivesAt .pathLiminf (Game.History.initial live) σ ε) :
    game.SubgameLongRun .pathLiminf σ ε := by
  intro h i τ
  by_cases hl : h.current = live
  · let n := h.length
    have hc : h = liveHistory n := canonical_of_live h hl
    have hhon : calendarValue σ 0 i = calendarValue σ n i := by
      apply calendarValue_eq_of_shift
      intro t
      simpa only [Nat.zero_add] using (stationary_calendar_const hs t (n+t))
    have hdeviated : calendarValue (game.revise σ i (transplant i τ n)) 0 i =
        calendarValue (game.revise σ i τ) n i := by
      apply calendarValue_eq_of_shift
      intro t
      simp only [Nat.zero_add, calendarProb_revise]
      rw [stationary_calendar_const hs t (n+t)]
      let f : ℕ → ℝ := fun k ↦ (τ (liveHistory k) true).toReal
      change Function.update (calendarProb σ (n+t)) i (f (n+(liveHistory t).length)) =
        Function.update (calendarProb σ (n+t)) i (f (n+t))
      rw [liveHistory_length]
    have hh := hr i (transplant i τ n)
    change calendarValue (game.revise σ i (transplant i τ n)) 0 i ≤
      calendarValue σ 0 i + ε at hh
    rw [hdeviated, hhon] at hh
    change game.expectedPathLiminfFrom h (game.revise σ i τ) i ≤
      game.expectedPathLiminfFrom h σ i + ε
    rw [hc]
    exact hh
  · change game.expectedPathLiminfFrom h (game.revise σ i τ) i ≤
      game.expectedPathLiminfFrom h σ i + ε
    rw [payoff_permanent _ _ _ hl, payoff_permanent _ _ _ hl]
    linarith

/-- A fixed ordinary quitting game and positive tolerance rule out stationary
approximate ordinary Nash equilibrium at the live initial state, under each
of the six evaluations. No subgame condition is assumed here. -/
theorem ordinary_stationary_counterexample_of_no_path (hno : NoPathProfile) :
    ∃ (r : (Fin 5 → Bool) → Fin 5 → ℝ) (ε : ℝ), 0 < ε ∧
      ∀ (e : EvaluationCriterion) (σ : (ordinaryQuittingGame r).Profile),
        (ordinaryQuittingGame r).WitnessKind .stationary σ →
        ¬ (ordinaryQuittingGame r).IncentivesAt e
          (Game.History.initial (fun _ ↦ false)) σ ε := by
  refine ⟨prize, tolerance/2, half_tolerance_pos, ?_⟩
  intro e σ hs hr
  change game.WitnessKind .stationary σ at hs
  change game.IncentivesAt e (Game.History.initial live) σ (tolerance/2) at hr
  exact hno σ
    (stationary_path_of_initial hs half_tolerance_pos.le (path_of_criterion e hr))

/-- Universal stationary ordinary Nash payoff existence fails from a
prescribed initial state for each of the six criteria. -/
theorem ordinary_stationary_existence_false_of_no_path (hno : NoPathProfile)
    (e : EvaluationCriterion) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S) (s : S),
      ∃ v : I → ℝ, ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile,
        G.WitnessKind .stationary σ ∧ G.ApproximationAt e s σ v ε ∧
          G.IncentivesAt e (Game.History.initial s) σ ε) := by
  intro hex
  obtain ⟨r, ε, hε, hno⟩ := ordinary_stationary_counterexample_of_no_path hno
  let G := ordinaryQuittingGame r
  obtain ⟨v, hv⟩ := hex (Fin 5) (Fin 5 → Bool) G (fun _ ↦ false)
  obtain ⟨σ, hs, _, hr⟩ := hv ε hε
  exact hno e σ hs hr

#print axioms stationary_path_of_initial
#print axioms ordinary_stationary_counterexample_of_no_path
#print axioms ordinary_stationary_existence_false_of_no_path

end
end Cardozo
