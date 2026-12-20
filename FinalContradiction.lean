module

public import QuittingProbabilities
public import TerminalPayoffRecursion

@[expose] public section

namespace Cardozo

open Filter
open scoped BigOperators Topology Classical

noncomputable section

def singletonMark (a : State) (i : Player) : ℝ := if a = soloState i then 1 else 0

def union013 (a : State) : ℝ := if a 0 || a 1 || a 3 then 1 else 0

def union03 (a : State) : ℝ := if a 0 || a 3 then 1 else 0

namespace ExitLaw

variable (d : ExitLaw)

def moment (f : State → ℝ) : ℝ := ∑ a : State, d.mass a * f a

theorem moment_mono (f g : State → ℝ) (h : ∀ a, a ≠ live → f a ≤ g a) :
    d.moment f ≤ d.moment g := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a = live
  · simp [ha, d.no_live]
  · exact mul_le_mul_of_nonneg_left (h a ha) (d.nonneg a)

theorem moment_const (c : ℝ) : d.moment (fun _ ↦ c) = c := by
  unfold moment
  rw [← Finset.sum_mul, d.total, one_mul]

theorem moment_add (f g : State → ℝ) :
    d.moment (fun a ↦ f a + g a) = d.moment f + d.moment g := by
  simp [moment, Finset.sum_add_distrib, mul_add]

theorem moment_sub (f g : State → ℝ) :
    d.moment (fun a ↦ f a - g a) = d.moment f - d.moment g := by
  simp [moment, Finset.sum_sub_distrib, mul_sub]

theorem moment_scale (f : State → ℝ) (k : ℝ) :
    d.moment (fun a ↦ k*f a) = k*d.moment f := by
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem moment_single (i : Player) : d.moment (fun a ↦ singletonMark a i) = d.mass (soloState i) := by
  simp [moment, singletonMark, mul_ite]

theorem singleton_payoff_upper (i j : Player) (M z : ℝ) (hM : ∀ a, a ≠ live → prize a i ≤ M)
    (hj : prize (soloState j) i = z) :
    d.payoff i ≤ M - (M-z)*d.mass (soloState j) := by
  have h := d.moment_mono (fun a ↦ prize a i) (fun a ↦ M - (M-z)*singletonMark a j) (by
    intro a ha
    by_cases he : a = soloState j
    · simp [he, singletonMark, hj]
    · simpa [singletonMark, he] using hM a ha)
  rw [d.moment_sub, d.moment_const, d.moment_scale, d.moment_single] at h
  exact h

theorem solo0_payoff_lower (i : Player) (hi : i ≠ 0) :
    3*d.mass (soloState 0) - 2 ≤ d.payoff i := by
  have h := d.moment_mono (fun a ↦ 3*singletonMark a 0 - 2) (fun a ↦ prize a i) (by
    intro a ha
    by_cases he : a = soloState 0
    · simp [he, singletonMark]
      linarith [solo_zero_core_ge_one i hi]
    · simpa [singletonMark, he] using core_prize_ge_neg_two a hi)
  rw [d.moment_sub, d.moment_scale, d.moment_single, d.moment_const] at h
  exact h

private theorem tuple_eq (a : State) : a = ![a 0,a 1,a 2,a 3,a 4] := by
  funext i
  fin_cases i <;> rfl

theorem cover_four (a : State) (ha : a ≠ live) :
    1 ≤ union013 a + marks a 2 + singletonMark a 4 := by
  rw [tuple_eq a] at ha ⊢
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [h0,h1,h2,h3,h4,union013, marks, singletonMark, soloState, live,
      funext_iff, Fin.forall_fin_succ, -Fin.val_eq_zero_iff] at *

theorem cover_one (a : State) (ha : a ≠ live) :
    1 ≤ union03 a + marks a 2 + marks a 4 + singletonMark a 1 := by
  rw [tuple_eq a] at ha ⊢
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [h0,h1,h2,h3,h4,union03, marks, singletonMark, soloState, live,
      funext_iff, Fin.forall_fin_succ, -Fin.val_eq_zero_iff] at *

theorem cover_zero (a : State) (ha : a ≠ live) :
    1 ≤ singletonMark a 0 + marks a 1 + marks a 2 + marks a 3 + marks a 4 := by
  rw [tuple_eq a] at ha ⊢
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [h0,h1,h2,h3,h4, marks, singletonMark, soloState, live,
      funext_iff, Fin.forall_fin_succ, -Fin.val_eq_zero_iff] at *
  all_goals norm_num [Fin.ext_iff] at *

theorem cover_four_mean :
    1 ≤ d.moment union013 + d.participation 2 + d.mass (soloState 4) := by
  have h := d.moment_mono (fun _ ↦ 1) (fun a ↦ union013 a + marks a 2 + singletonMark a 4) cover_four
  rw [d.moment_const, d.moment_add, d.moment_add, d.moment_single] at h
  exact h

theorem cover_one_mean :
    1 ≤ d.moment union03 + d.participation 2 + d.participation 4 + d.mass (soloState 1) := by
  have h := d.moment_mono (fun _ ↦ 1) (fun a ↦ union03 a + marks a 2 + marks a 4 + singletonMark a 1) cover_one
  rw [d.moment_const, d.moment_add, d.moment_add, d.moment_add, d.moment_single] at h
  exact h

theorem cover_zero_mean :
    1 ≤ d.mass (soloState 0) + d.participation 1 + d.participation 2 + d.participation 3 + d.participation 4 := by
  have h := d.moment_mono (fun _ ↦ 1) (fun a ↦ singletonMark a 0 + marks a 1 + marks a 2 + marks a 3 + marks a 4) cover_zero
  rw [d.moment_const, d.moment_add, d.moment_add, d.moment_add, d.moment_add, d.moment_single] at h
  exact h

end ExitLaw

theorem event013_weight (p : ProbVector) :
    (∑ a : State, exitWeight p a * union013 a) =
      p 0 + (1-p 0)*(p 1 + p 3 - p 1*p 3) := by
  have h (a : State) : exitWeight p a * union013 a = weight p a * union013 a := by
    by_cases he : a = live <;> simp [he, exitWeight, union013, live]
  simp_rw [h]
  simp [sum_states, weight, union013, Fin.prod_univ_five, Fintype.univ_bool]
  ring

theorem event03_weight (p : ProbVector) :
    (∑ a : State, exitWeight p a * union03 a) =
      p 0 + (1-p 0)*p 3 := by
  have h (a : State) : exitWeight p a * union03 a = weight p a * union03 a := by
    by_cases he : a = live <;> simp [he, exitWeight, union03, live]
  simp_rw [h]
  simp [sum_states, weight, union03, Fin.prod_univ_five, Fintype.univ_bool]
  ring

namespace Calendar

variable (C : Calendar)

theorem moment_limit (n : ℕ) (proper : Tendsto (C.reach n) atTop (𝓝 0)) (f : State → ℝ) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range k,
      C.reach n j * ∑ a : State, exitWeight (C.p (n+j)) a * f a) atTop
      (𝓝 ((C.exitLaw n proper).moment f)) := by
  have hm := tendsto_finsetSum (Finset.univ : Finset State)
    (fun a _ ↦ (C.mass_limit n a).mul_const (f a))
  simp_rw [C.partial_moment n _ f] at hm
  exact hm

theorem participation_of_premium (n : ℕ) (proper : Tendsto (C.reach n) atTop (𝓝 0))
    (i : Player) (c : ℝ)
    (hprem : ∀ t, c ≤ waitValue (C.p t) i (C.u (t+1) i) - quitValue (C.p t) i) :
    c * (C.exitLaw n proper).participation i ≤ tolerance := by
  have hfinite (k : ℕ) : c * ∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) i ≤ tolerance := by
    rw [Finset.mul_sum]
    apply le_trans _ (C.weighted_loss n k i)
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left ((hprem (n+j)).trans (le_max_left _ 0))
      (C.unit (n+j) i).1
    have hw := mul_le_mul_of_nonneg_left h (C.reach_nonneg n j)
    unfold loss
    nlinarith only [hw]
  exact le_of_tendsto' ((C.participation_limit n proper i).const_mul c) hfinite

theorem premium_of_honest_gap (n : ℕ) (i : Player) (c : ℝ) (hc : 0 < c)
    (hy : c ≤ C.u n i - quitValue (C.p n) i) :
    c ≤ waitValue (C.p n) i (C.u (n+1) i) - quitValue (C.p n) i := by
  rw [C.honest n i, oneDate_mix] at hy
  have h : c ≤ (1-C.p n i) * (waitValue (C.p n) i (C.u (n+1) i) -
      quitValue (C.p n) i) := by nlinarith only [hy]
  have hz : 0 ≤ waitValue (C.p n) i (C.u (n+1) i) - quitValue (C.p n) i := by
    by_contra! hn
    have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (C.unit n i).2) hn.le
    linarith only [h,he,hc]
  exact h.trans (mul_le_of_le_one_left hz (by linarith [(C.unit n i).1]))

theorem opposing_four_eq (p : ProbVector) :
    opponentsSurvival p 4 = (1-p 0) * coreOpposing p 4 := by
  simp [opponentsSurvival, jointSurvival, weight, live, Fin.prod_univ_five,
    coreOpposing, coreSurvival, Function.update]
  ring

theorem opposing_one_eq (p : ProbVector) :
    opponentsSurvival p 1 = (1-p 0) * coreOpposing p 1 := by
  simp [opponentsSurvival, jointSurvival, weight, live, Fin.prod_univ_five,
    coreOpposing, coreSurvival, Function.update]
  ring

theorem local_four_lower (n : ℕ) (h : -2*tolerance ≤ C.u (n+1) 4) :
    2*(∑ a : State, exitWeight (C.p n) a * union013 a) - C.p n 2
      - 2*tolerance*C.p n 4 - C.loss n 4
      ≤ C.u n 4 - jointSurvival (C.p n) * C.u (n+1) 4 := by
  have hg : 0 ≤ 1-C.p n 0 := sub_nonneg.mpr (C.unit n 0).2
  have hcoef := C.opposing_unit n 4
  have ht : opponentsSurvival (C.p n) 4 * C.u (n+1) 4 ≥ -2*tolerance := by
    calc
      _ ≥ opponentsSurvival (C.p n) 4 * (-2*tolerance) :=
        mul_le_mul_of_nonneg_left h hcoef.1
      _ ≥ _ := le_mul_of_le_one_left (by linarith [tolerance_pos]) hcoef.2
  have htail := mul_le_mul_of_nonneg_right ht (C.unit n 4).1
  have he : -C.loss n 4 ≤ C.error n 4 := by
    rw [C.loss_eq]
    linarith only [le_max_left (-C.error n 4) 0]
  have hw := C.error_eq n 4
  rw [wait_four] at hw
  rw [event013_weight, survival_factor (C.p n) 4, opposing_four_eq] at *
  nlinarith only [htail, he, hw, mul_nonneg hg (C.unit n 3).1,
    mul_nonneg hg (mul_nonneg (C.unit n 1).1 (C.unit n 3).1),
    mul_nonneg (C.unit n 0).1 (C.unit n 2).1]

theorem local_one_lower (n : ℕ) (h : -2*tolerance ≤ C.u (n+1) 1) :
    2*(∑ a : State, exitWeight (C.p n) a * union03 a) - C.p n 4
      - 2*tolerance*C.p n 1 - C.loss n 1
      ≤ C.u n 1 - jointSurvival (C.p n) * C.u (n+1) 1 := by
  have hg : 0 ≤ 1-C.p n 0 := sub_nonneg.mpr (C.unit n 0).2
  have hcoef := C.opposing_unit n 1
  have ht : opponentsSurvival (C.p n) 1 * C.u (n+1) 1 ≥ -2*tolerance := by
    calc
      _ ≥ opponentsSurvival (C.p n) 1 * (-2*tolerance) :=
        mul_le_mul_of_nonneg_left h hcoef.1
      _ ≥ _ := le_mul_of_le_one_left (by linarith [tolerance_pos]) hcoef.2
  have htail := mul_le_mul_of_nonneg_right ht (C.unit n 1).1
  have he : -C.loss n 1 ≤ C.error n 1 := by
    rw [C.loss_eq]
    linarith only [le_max_left (-C.error n 1) 0]
  have hw := C.error_eq n 1
  rw [wait_one] at hw
  rw [event03_weight, survival_factor (C.p n) 1, opposing_one_eq] at *
  nlinarith only [htail, he, hw, mul_nonneg hg (C.unit n 2).1,
    mul_nonneg (C.unit n 0).1 (C.unit n 4).1]

/-- Sum a flow bound over any suffix, then take the limit of its exit law. -/
theorem moment_lower_from_flow (n : ℕ) (proper : Tendsto (C.reach n) atTop (𝓝 0))
    (i j : Player) (f : State → ℝ) (B : ℝ) (hb : ∀ t, |C.u t i| ≤ B)
    (hflow : ∀ t, 2*(∑ a : State, exitWeight (C.p t) a * f a) - C.p t j
      - 2*tolerance*C.p t i - C.loss t i
        ≤ C.u t i - jointSurvival (C.p t) * C.u (t+1) i) :
    2*(C.exitLaw n proper).moment f - (C.exitLaw n proper).participation j - 3*tolerance ≤ C.u n i := by
  let flow (t : ℕ) := C.u t i - jointSurvival (C.p t) * C.u (t+1) i
  have hstep (t : ℕ) : C.u t i = jointSurvival (C.p t) * C.u (t+1) i + flow t := by
    dsimp [flow]
    ring
  have hfin (k : ℕ) :
      2*(∑ l ∈ Finset.range k, C.reach n l * ∑ a : State, exitWeight (C.p (n+l)) a * f a)
        - (∑ l ∈ Finset.range k, C.reach n l * C.p (n+l) j) - 3*tolerance +
          C.reach n k*C.u (n+k) i ≤ C.u n i := by
    -- Isolate the two scalar factors before summing.
    have hsumA : (∑ l ∈ Finset.range k, C.reach n l *
        (2*(∑ a : State, exitWeight (C.p (n+l)) a * f a))) =
        2*(∑ l ∈ Finset.range k, C.reach n l *
          ∑ a : State, exitWeight (C.p (n+l)) a * f a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hsumB : (∑ l ∈ Finset.range k, C.reach n l * (2*tolerance*C.p (n+l) i)) =
        2*tolerance*(∑ l ∈ Finset.range k, C.reach n l * C.p (n+l) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have ht := C.telescope (fun t ↦ C.u t i) flow hstep n k
    have hs' := Finset.sum_le_sum (s := Finset.range k) fun l _ ↦
      mul_le_mul_of_nonneg_left (hflow (n+l)) (C.reach_nonneg n l)
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hs'
    rw [hsumA, hsumB] at hs'
    have hR := mul_le_mul_of_nonneg_left (C.participation_le n k i)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) tolerance_pos.le)
    have hL := C.weighted_loss n k i
    simp_rw [flow, mul_sub, Finset.sum_sub_distrib] at ht
    nlinarith only [hs', ht, hR, hL]
  have ht : Tendsto (fun k ↦ C.reach n k*C.u (n+k) i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun k ↦ C.reach n k*C.u (n+k) i)
      (g := fun k ↦ C.reach n k*(-B)) (h := fun k ↦ C.reach n k*B)
    · simpa using proper.mul_const (-B)
    · simpa using proper.mul_const B
    · intro k
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hb (n+k))).1 (C.reach_nonneg n k)
    · intro k
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hb (n+k))).2 (C.reach_nonneg n k)
  have hlimit := (((C.moment_limit n proper f).const_mul 2).sub
    (C.participation_limit n proper j)).sub_const (3*tolerance)
  simpa using le_of_tendsto' (hlimit.add ht) hfin

/-- Final coalition and row-comparison step of the periodic obstruction. -/
theorem final_contradiction
    (proper : ∀ n, Tendsto (C.reach n) atTop (𝓝 0))
    (B : ℝ) (bound : ∀ n i, |C.u n i| ≤ B)
    (hsmall : ∀ n, C.u n 1 < 0.00003 ∨ C.u n 2 < 0.00003 ∨
      C.u n 3 < 0.00003 ∨ C.u n 4 < 0.00003)
    (low : ∀ n, -2*tolerance ≤ C.u n 1 ∧ -2*tolerance ≤ C.u n 3 ∧ -2*tolerance ≤ C.u n 4)
    (hh : ∀ n, C.p n 0 < 0.0001)
    (hm : ∀ n, (1:ℝ)/300 ≤ coreSurvival (C.p n))
    (r3 : ∀ n, (C.exitLaw n (proper n)).participation 3 < 0.07) : False := by
  let d (n : ℕ) := C.exitLaw n (proper n)
  have pay (n : ℕ) (i : Player) : (d n).payoff i = C.u n i :=
    C.payoff_eq n (proper n) i B (fun t ↦ bound t i)
  have ht : tolerance = (0.00000000000001 : ℝ) := by norm_num [tolerance]
  have positiveTwo (n : ℕ) : 0.015 < C.u n 2 := by
    have h := (d n).payoff_coalition
    rw [pay n 2, pay n 3, pay n 4] at h
    linarith only [h, r3 n, (low n).2.1, (low n).2.2, ht]
  have r2 (n : ℕ) : (d n).participation 2 < 0.001 := by
    have hprem (t : ℕ) :
        0.00004 ≤ waitValue (C.p t) 2 (C.u (t+1) 2) - quitValue (C.p t) 2 := by
      rw [wait_two, quit_two]
      have ho : (1:ℝ)/300 ≤ coreOpposing (C.p t) 2 :=
        (hm t).trans (core_le_opposing _ (C.unit t) 2 (by decide))
      have hg : 0 ≤ 1-C.p t 0 := sub_nonneg.mpr (C.unit t 0).2
      have h1 := mul_le_mul_of_nonneg_left (positiveTwo (t+1)).le hg
      have h2 := mul_le_mul_of_nonneg_right (show 0.9999 ≤ 1-C.p t 0 by linarith [hh t])
        (by norm_num : (0:ℝ) ≤ 0.015)
      have h3 : 0.0149985 ≤ (1-C.p t 0)*C.u (t+1) 2 := by linarith only [h1,h2]
      have h4 := mul_le_mul_of_nonneg_left h3 (coreOpposing_unit _ (C.unit t) 2).1
      have h5 := mul_le_mul_of_nonneg_right ho (by norm_num : (0:ℝ) ≤ 0.0149985)
      nlinarith only [h4,h5,
        mul_nonneg (C.unit t 0).1 (coreOpposing_unit _ (C.unit t) 2).1]
    have h := C.participation_of_premium n (proper n) 2 (0.00004 : ℝ) hprem
    linarith only [h, ht]
  have positiveFour (n : ℕ) : 0.28 < C.u n 4 := by
    have hmass := (d n).singleton_payoff_upper 1 4 6 (-1) (fun a _ ↦ prize_one_le_six a) solo_four_prize_one
    rw [pay n 1] at hmass
    have hflow := C.moment_lower_from_flow n (proper n) 4 2 union013 B (fun t ↦ bound t 4)
      (fun t ↦ C.local_four_lower t (low (t+1)).2.2)
    have hcover := (d n).cover_four_mean
    linarith only [hmass, hflow, hcover, (low n).1, r2 n, ht]
  have r4 (n : ℕ) : (d n).participation 4 < 0.001 := by
    have hprem (t : ℕ) :
        0.27 ≤ waitValue (C.p t) 4 (C.u (t+1) 4) - quitValue (C.p t) 4 := by
      apply C.premium_of_honest_gap t 4 0.27 (by norm_num)
      rw [quit_four]
      linarith only [positiveFour t, hh t]
    have h := C.participation_of_premium n (proper n) 4 (0.27 : ℝ) hprem
    linarith only [h, ht]
  have positiveOne (n : ℕ) : 0.09 < C.u n 1 := by
    have hmass := (d n).singleton_payoff_upper 3 1 20 (-1) (fun a _ ↦ prize_three_le_twenty a) solo_one_prize_three
    rw [pay n 3] at hmass
    have hflow := C.moment_lower_from_flow n (proper n) 1 4 union03 B (fun t ↦ bound t 1)
      (fun t ↦ C.local_one_lower t (low (t+1)).1)
    have hcover := (d n).cover_one_mean
    linarith only [hmass, hflow, hcover, (low n).2.1, r2 n, r4 n, ht]
  have r1 (n : ℕ) : (d n).participation 1 < 0.001 := by
    have hprem (t : ℕ) :
        0.08 ≤ waitValue (C.p t) 1 (C.u (t+1) 1) - quitValue (C.p t) 1 := by
      apply C.premium_of_honest_gap t 1 0.08 (by norm_num)
      rw [quit_one]
      linarith only [positiveOne t, hh t]
    have h := C.participation_of_premium n (proper n) 1 (0.08 : ℝ) hprem
    linarith only [h, ht]
  have hp0 : 0.927 < (d 0).mass (soloState 0) := by
    linarith only [(d 0).cover_zero_mean, r1 0, r2 0, r3 0, r4 0]
  have high (i : Player) (hi : i ≠ 0) : 0.5 < C.u 0 i := by
    have h := (d 0).solo0_payoff_lower i hi
    rw [pay 0 i] at h
    linarith only [h,hp0]
  rcases hsmall 0 with h|h|h|h
  · linarith only [h,high 1 (by decide)]
  · linarith only [h,high 2 (by decide)]
  · linarith only [h,high 3 (by decide)]
  · linarith only [h,high 4 (by decide)]

#print axioms final_contradiction

end Calendar

end

end Cardozo
