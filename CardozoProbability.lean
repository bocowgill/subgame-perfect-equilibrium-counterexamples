module

public import CardozoExitLaw

@[expose] public section

namespace Cardozo

open Filter
open scoped BigOperators Topology Classical

noncomputable section

def coreHazard (p : ProbVector) : ℝ := 1 - coreSurvival p

theorem opponent_zero (p : ProbVector) : opponentsSurvival p 0 = coreSurvival p := by
  simp [opponentsSurvival, jointSurvival, weight, live, Fin.prod_univ_five,
    Function.update, coreSurvival]

theorem core_unit (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ coreSurvival p ∧ coreSurvival p ≤ 1 := by
  rw [← opponent_zero]
  apply survival_unit
  intro j
  by_cases hj : j = 0
  · subst j
    simp
  · simpa [Function.update_of_ne hj] using hp j

theorem coreOpposing_unit (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (i : Player) : 0 ≤ coreOpposing p i ∧ coreOpposing p i ≤ 1 := by
  apply core_unit
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · simpa [Function.update_of_ne hj] using hp j

theorem core_factor (p : ProbVector) (i : Player) (hi : i ≠ 0) :
    coreSurvival p = (1-p i) * coreOpposing p i := by
  fin_cases i <;> simp_all [coreOpposing, coreSurvival, Function.update] <;> ring

theorem core_le_opposing (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (i : Player) (hi : i ≠ 0) : coreSurvival p ≤ coreOpposing p i := by
  rw [core_factor p i hi]
  exact mul_le_of_le_one_left (coreOpposing_unit p hp i).1 (by linarith [(hp i).1])

theorem coreHazard_nonneg (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ coreHazard p := by
  exact sub_nonneg.mpr (core_unit p hp).2

theorem p_le_coreHazard (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (i : Player) (hi : i ≠ 0) : p i ≤ coreHazard p := by
  unfold coreHazard
  rw [core_factor p i hi]
  have h := mul_le_mul_of_nonneg_left (coreOpposing_unit p hp i).2 (sub_nonneg.mpr (hp i).2)
  linarith

private theorem union_pair {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    1 - (1-a)*(1-b) ≤ a+b := by
  nlinarith [mul_nonneg ha.1 hb.1]

theorem union_four {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    1 - (1-a)*(1-b)*(1-c)*(1-d) ≤ a+b+c+d := by
  have h0 : (1-a)*(1-b) ≤ 1 :=
    mul_le_unit (by linarith [ha.1]) (by linarith [hb.2]) (by linarith [hb.1])
  have h1 : (1-a)*(1-b)*(1-c) ≤ 1 :=
    mul_le_unit h0 (by linarith [hc.2]) (by linarith [hc.1])
  nlinarith only [union_pair ha hb, mul_le_mul_of_nonneg_right h0 hc.1,
    mul_le_mul_of_nonneg_right h1 hd.1]

theorem core_union (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    coreHazard p ≤ p 1 + p 2 + p 3 + p 4 :=
  union_four (hp 1) (hp 2) (hp 3) (hp 4)

theorem coreOpposing_union (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (i : Player) (hi : i ≠ 0) :
    1 - coreOpposing p i ≤ p 1 + p 2 + p 3 + p 4 - p i := by
  fin_cases i
  · contradiction
  all_goals
    simp [coreOpposing, coreSurvival, Function.update]
    first
    | linarith only [union_four (show (0:ℝ) ≤ 0 ∧ 0 ≤ 1 by norm_num) (hp 2) (hp 3) (hp 4)]
    | linarith only [union_four (hp 1) (show (0:ℝ) ≤ 0 ∧ 0 ≤ 1 by norm_num) (hp 3) (hp 4)]
    | linarith only [union_four (hp 1) (hp 2) (show (0:ℝ) ≤ 0 ∧ 0 ≤ 1 by norm_num) (hp 4)]
    | linarith only [union_four (hp 1) (hp 2) (hp 3) (show (0:ℝ) ≤ 0 ∧ 0 ≤ 1 by norm_num)]

theorem joint_le_core (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    jointSurvival p ≤ coreSurvival p := by
  rw [survival_factor p 0, opponent_zero]
  exact mul_le_of_le_one_left (core_unit p hp).1 (by linarith [(hp 0).1])

#print axioms core_union
#print axioms coreOpposing_union

end

end Cardozo
