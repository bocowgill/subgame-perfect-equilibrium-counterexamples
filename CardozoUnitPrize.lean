module

public import CardozoDiscountBridge
public import CardozoUnitPrizePaths

@[expose] public section

/-! The one-prize block construction applied to Cardozo's rational table.
The source action is chosen at the first slot. The remaining slots have forced
actions, and record the state and action already observed at that decision. -/

open StochasticGame DeterministicGame MeasureTheory Filter
open scoped Classical Topology

namespace Cardozo

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] game

private def bitZ (s : State) (i : Player) : ℤ := if s i then 1 else 0

/-- Integer entitlement before translation into the nonnegative simplex. -/
private def prizeZ (s : State) (i : Player) : ℤ :=
  if s = live then
    if i = 0 then 200 else -200
  else if i = 0 then
    if ∀ j : Player, j ≠ 0 → s j = false then 0
    else 200 - (if s 3 && s 4 then 200000000 else 0) + 2 * bitZ s 0
  else if s 0 then
    if s i then 200
    else if i = 1 then 400
    else if i = 2 then (if ∀ j : Player, j ≠ 0 → s j = false then 201 else 200)
    else if i = 3 then 4000
    else 400
  else if i = 1 then
    if s 1 then 0 else 800 * bitZ s 2 + 400 * bitZ s 3 - 200 * bitZ s 4
  else if i = 2 then 50 * (bitZ s 1 + bitZ s 4) - 200 * bitZ s 3
  else if i = 3 then
    if s 3 then 1600 * bitZ s 4 else -200 * bitZ s 1 - 200 * bitZ s 2 + 800 * bitZ s 4
  else
    if s 4 then 0 else 400 * bitZ s 1 - 200 * bitZ s 2 + 800 * bitZ s 3

private theorem cast_bitZ (s : State) (i : Player) :
    (bitZ s i : ℝ) = (bits s i : ℝ) := by
  unfold bitZ bits
  split <;> norm_num

set_option maxHeartbeats 2000000 in
private theorem cast_prizeZ (s : State) (i : Player) :
    (prizeZ s i : ℝ) = 200 * prize s i := by
  unfold prizeZ prize prizeQ
  split_ifs <;> push_cast <;> (try simp only [cast_bitZ]) <;> ring

private def blockD : ℕ := 2000000000

private def ticketCount (z : game.Stage) (i : Player) : ℕ :=
  (prizeZ z.1 i + 200000000).toNat

private theorem ticket_cast (z : game.Stage) (i : Player) :
    (ticketCount z i : ℝ) = 200 * (prize z.1 i + 1000000) := by
  have h := (abs_le.mp (prize_abs_bound z.1 i)).1
  have hz := cast_prizeZ z.1 i
  have hp : 0 ≤ prizeZ z.1 i + 200000000 := by
    have hreal : 0 ≤ ((prizeZ z.1 i + 200000000 : ℤ) : ℝ) := by
      push_cast
      linarith only [h,hz]
    exact_mod_cast hreal
  unfold ticketCount
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]
  push_cast
  linarith only [hz]

private theorem tickets_le (z : game.Stage) : ∑ i, ticketCount z i ≤ blockD := by
  have hi (i : Player) : ticketCount z i ≤ 400000000 := by
    have h := (abs_le.mp (prize_abs_bound z.1 i)).2
    have hc := ticket_cast z i
    exact_mod_cast (show (ticketCount z i : ℝ) ≤ 400000000 by linarith only [h,hc])
  calc
    _ ≤ ∑ _i : Player, 400000000 := Finset.sum_le_sum fun i _ ↦ hi i
    _ = blockD := by simp [blockD]

private def count (z : game.Stage) : Option Player → ℕ :=
  withResidual blockD (ticketCount z)

private theorem count_total (z : game.Stage) : ∑ i, count z i = blockD :=
  withResidual_total _ _ (tickets_le z)

private def d : ℕ := blockD - 1

private theorem d_add_one : d + 1 = blockD := by rfl

private def next (z : game.Stage) : State := nextState z.1 z.2

private theorem hnext (z : game.Stage) :
    game.transition z.1 z.2 = PMF.pure (next z) := rfl

private def schedule (z : game.Stage) := scheduleOf (count z) (d + 1)
  (d_add_one.symm ▸ count_total z)

private abbrev E := encoded game next d schedule

private abbrev enc := encodeHistory game next d schedule hnext

private abbrev proj := projectProfile game next d schedule hnext

private theorem block_average (π : E.Profile) (h : game.History) (i : Player)
    (N : ℕ) (hN : 0 < N) :
    E.expectedAverageFrom (enc h).val π (some i) (N * (d + 1)) =
      (game.expectedAverageFrom h (proj π) i N + 1000000) / 10000000 := by
  have heq := complete_block_payoffs_from game next d hnext count
    (fun z ↦ d_add_one.symm ▸ count_total z) h (some i) N π
  change E.expectedAverageFrom (enc h).val π (some i) _ =
    ((N * (d + 1) : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ∫ x : game.Turn, (count x.stage (some i) : ℝ) ∂marginal game h (proj π) k at heq
  rw [heq, expectedAverage_eq_marginals]
  have inner (k : ℕ) :
      (∫ x : game.Turn, (count x.stage (some i) : ℝ) ∂marginal game h (proj π) k) =
      200 * (∫ x : game.Turn, game.stageReward i x ∂marginal game h (proj π) k) +
      200000000 := by
    have hcount (x : game.Turn) : (count x.stage (some i) : ℝ) =
        200 * game.stageReward i x + 200000000 := by
      change (ticketCount x.stage i : ℝ) = 200 * prize x.1.current i + 200000000
      rw [ticket_cast]
      change 200 * (prize x.1.current i + 1000000) = _
      ring
    simp_rw [hcount]
    have hi : Integrable (game.stageReward i) (marginal game h (proj π) k) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable game.rewardBound
        (Eventually.of_forall (game.norm_stageReward_le i))
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul]
    simp
  simp_rw [inner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, d_add_one]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  norm_num [blockD]
  field_simp
  ring

private def unitLimit (π : E.Profile) (h : game.History) (i : Player) : ℝ :=
  (game.expectedPathLiminfFrom h (proj π) i + 1000000) / 10000000

/-- The complete-block averages tend to the affine transform of the source
terminal payoff. This applies to every behavioral profile, including deviations. -/
private theorem block_limit (π : E.Profile) (h : game.History) (i : Player) :
    Tendsto (fun N : ℕ ↦ E.expectedAverageFrom (enc h).val π (some i) (N * (d + 1)))
      atTop (𝓝 (unitLimit π h i)) := by
  have H := ((expected_converges h (proj π) i).add_const 1000000).div_const 10000000
  exact H.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦
    (block_average π h i n hn).symm)

/-- Once the full-horizon and Abel limits have been identified, each of
the six continuation tests implies the same terminal incentive inequality. -/
private theorem unit_limit_regret (e : EvaluationCriterion) (π : E.Profile)
    (h : game.History) (i : Player) (τ : E.Strategy (some i)) (ε : ℝ)
    (hs : E.IncentivesAt e (enc h).val π ε)
    (hc : ∀ ρ : E.Profile, Tendsto (E.expectedAverageFrom (enc h).val ρ (some i))
      atTop (𝓝 (unitLimit ρ h i)))
    (hp : ∀ ρ : E.Profile, E.expectedPathLiminfFrom (enc h).val ρ (some i) = unitLimit ρ h i)
    (hd : ∀ (ρ : E.Profile) (δ : ℝ), 0 < δ →
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ‖E.expectedDiscountedFrom (enc h).val ρ (some i) r - unitLimit ρ h i‖ ≤ δ) :
    unitLimit (E.revise π (some i) τ) h i ≤ unitLimit π h i + ε := by
  let ρ := E.revise π (some i) τ
  have cesaro (hs : E.CesaroAt (enc h).val π ε) : unitLimit ρ h i ≤ unitLimit π h i + ε := by
    obtain ⟨N,_,hN⟩ := hs
    exact le_of_tendsto_of_tendsto (hc ρ) ((hc π).add_const ε)
      ((eventually_ge_atTop N).mono fun n hn ↦ hN n hn (some i) τ)
  have discounted (hs : E.DiscountedAt (enc h).val π ε) :
      unitLimit ρ h i ≤ unitLimit π h i + ε := by
    by_contra! hbad
    let δ := (unitLimit ρ h i - unitLimit π h i - ε)/3
    have hδ : 0 < δ := by dsimp [δ]; linarith only [hbad]
    obtain ⟨r₀,hr₀,_,hreg⟩ := hs
    obtain ⟨r₁,hr₁,_,hdev⟩ := hd ρ δ hδ
    obtain ⟨r₂,hr₂,_,hhon⟩ := hd π δ hδ
    let r := min r₀ (min r₁ r₂)
    have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
    have hdevnorm := hdev r hr ((min_le_right _ _).trans (min_le_left _ _))
    have hhonnorm := hhon r hr ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.norm_eq_abs] at hdevnorm hhonnorm
    have hdev' := abs_le.mp hdevnorm
    have hhon' := abs_le.mp hhonnorm
    have hreg' := hreg r hr (min_le_left _ _) (some i) τ
    change E.expectedDiscountedFrom (enc h).val ρ (some i) r ≤ _ at hreg'
    dsimp [δ] at hδ hdev' hhon'
    linarith only [hδ,hdev'.1,hhon'.2,hreg']
  cases e with
  | cesaro => exact cesaro hs
  | discounted => exact discounted hs
  | joint => exact cesaro hs.1
  | pathLiminf =>
    have hh := hs (some i) τ
    change E.expectedPathLiminfFrom (enc h).val ρ (some i) ≤
      E.expectedPathLiminfFrom (enc h).val π (some i) + ε at hh
    simpa only [hp] using hh
  | expectedLiminf =>
    have hh := hs (some i) τ
    change E.liminfExpectedFrom (enc h).val ρ (some i) ≤
      E.liminfExpectedFrom (enc h).val π (some i) + ε at hh
    rw [show E.liminfExpectedFrom (enc h).val ρ (some i) = unitLimit ρ h i from (hc ρ).liminf_eq,
      show E.liminfExpectedFrom (enc h).val π (some i) = unitLimit π h i from (hc π).liminf_eq] at hh
    exact hh
  | mean =>
    obtain ⟨L,hL,hreg⟩ := hs (some i)
    have he := tendsto_nhds_unique hL (hc π)
    have hh := hreg τ
    change E.limsupExpectedFrom (enc h).val ρ (some i) ≤ L + ε at hh
    rw [show E.limsupExpectedFrom (enc h).val ρ (some i) = unitLimit ρ h i from (hc ρ).limsup_eq, he] at hh
    exact hh

private theorem count_state_only (s : State) (a b : game.JointAction s) (i : Option Player) :
    count ⟨s,a⟩ i = count ⟨s,b⟩ i := rfl

private theorem unit_path_convergence (π : E.Profile) (h : game.History) (i : Player) :
    Tendsto (E.expectedAverageFrom (enc h).val π (some i)) atTop
      (𝓝 (E.expectedPathLiminfFrom (enc h).val π (some i))) :=
  unit_prize_expected_converges d count (fun z ↦ d_add_one.symm ▸ count_total z)
    count_state_only π h (some i)

private theorem unit_path_eq (π : E.Profile) (h : game.History) (i : Player) :
    E.expectedPathLiminfFrom (enc h).val π (some i) = unitLimit π h i := by
  have hm : Tendsto (fun N : ℕ ↦ N * (d+1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b,fun a ha ↦
      ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩
  exact tendsto_nhds_unique ((unit_path_convergence π h i).comp hm) (block_limit π h i)

private theorem unit_expected_limit (π : E.Profile) (h : game.History) (i : Player) :
    Tendsto (E.expectedAverageFrom (enc h).val π (some i)) atTop (𝓝 (unitLimit π h i)) := by
  rw [← unit_path_eq]
  exact unit_path_convergence π h i

private theorem unit_discount_limit (π : E.Profile) (h : game.History) (i : Player)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ‖E.expectedDiscountedFrom (enc h).val π (some i) r - unitLimit π h i‖ ≤ δ :=
  discounted_close_of_expected_convergence (E.rewardProcess (some i))
    (E.lawFrom (enc h).val π) (unit_expected_limit π h i) hδ

/-- No profile in the same six-player game can pass any of the six
subgame-perfect tests at the specified positive tolerance. -/
private theorem unit_no_criterion (hno : NoPathProfile) (e : EvaluationCriterion)
    (π : E.Profile) :
    ¬ (∀ h, E.IncentivesAt e h π (tolerance / (2 * 10000000))) := by
  intro hs
  apply hno (proj π)
  intro h i τ
  let τ' := liftPolicy game next d schedule hnext i (π (some i)) τ
  have hg := unit_limit_regret e π h i τ' _ (hs (enc h).val)
    (fun ρ ↦ unit_expected_limit ρ h i) (fun ρ ↦ unit_path_eq ρ h i)
    (fun ρ δ hδ ↦ unit_discount_limit ρ h i δ hδ)
  unfold unitLimit at hg
  rw [show proj (E.revise π (some i) τ') = game.revise (proj π) i τ from
    project_revise game next d schedule hnext π i τ] at hg
  change game.expectedPathLiminfFrom h (game.revise (proj π) i τ) i ≤
    game.expectedPathLiminfFrom h (proj π) i + tolerance / 2
  linarith only [hg]

/-- Nonexistence under each evaluation, even when deterministic transitions and
exactly one unit prize per stage are imposed. The profile may use arbitrary
behavioral strategies, and deviations are unrestricted. -/
theorem unit_prize_all_criteria_false_of_no_path (hno : NoPathProfile)
    (e : EvaluationCriterion) (kind : ProfileKind) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S), HasDeterministicTransitions G → HasUnitPrize G →
      G.HasEvaluationPayoffs e kind) := by
  intro h
  have hh := h (Option Player) (BlockState game d) E
    (encoded_deterministic game next d schedule) (encoded_unit_prize game next d schedule)
  obtain ⟨v,hv⟩ := hh
  obtain ⟨π,_,_,hr⟩ := hv (tolerance / (2 * 10000000))
    (div_pos tolerance_pos (by norm_num))
  exact unit_no_criterion hno e π hr

#print axioms unit_prize_all_criteria_false_of_no_path

/-- A uniform subgame-perfect profile of the prize game would induce an
excluded profile of the original game. The horizon cutoff is allowed to
depend on the full encoded source history. -/
private theorem unit_no_uniform (hno : NoPathProfile) (π : E.Profile) :
    ¬ E.SubgameUniform π (tolerance / (2 * 10000000)) := by
  intro hπ
  apply hno (proj π)
  apply path_of_uniform
  intro h
  obtain ⟨K,hK,hreg⟩ := hπ (enc h).val
  refine ⟨K,hK,fun N hN i τ ↦ ?_⟩
  have hN' : 0 < N := by omega
  have hmul : K ≤ N * (d + 1) := hN.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let τ' := liftPolicy game next d schedule hnext i (π (some i)) τ
  have hh := hreg (N * (d + 1)) hmul (some i) τ'
  rw [block_average _ h i N hN', block_average _ h i N hN'] at hh
  rw [show proj (E.revise π (some i) τ') = game.revise (proj π) i τ from
    project_revise game next d schedule hnext π i τ] at hh
  linarith only [hh]

/-- The unrestricted uniform subgame-perfect payoff assertion fails even
with deterministic transitions and exactly one unit prize per stage. -/
theorem unit_prize_uniform_false_of_no_path (hno : NoPathProfile) :
    ¬ (∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S]
      (G : Game I S), HasDeterministicTransitions G → HasUnitPrize G →
      G.HasEvaluationPayoffs .cesaro .unrestricted) := by
  intro h
  have hh := h (Option Player) (BlockState game d) E
    (encoded_deterministic game next d schedule) (encoded_unit_prize game next d schedule)
  obtain ⟨v,hv⟩ := hh
  obtain ⟨π,_,_,hr⟩ := hv (tolerance / (2 * 10000000))
    (div_pos tolerance_pos (by norm_num))
  exact unit_no_uniform hno π hr

#print axioms unit_prize_uniform_false_of_no_path

end
end Cardozo
