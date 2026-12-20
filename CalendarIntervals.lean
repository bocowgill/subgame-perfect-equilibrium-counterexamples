module

public import CalendarRegret

@[expose] public section

namespace Cardozo

open scoped BigOperators Classical

noncomputable section

namespace Calendar

variable (C : Calendar)

theorem opposing_unit (n : ℕ) (i : Player) :
    0 ≤ opponentsSurvival (C.p n) i ∧ opponentsSurvival (C.p n) i ≤ 1 := by
  apply survival_unit
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · simpa [Function.update_of_ne hj] using C.unit n j

theorem quit_le (n : ℕ) (i : Player) :
    quitValue (C.p n) i ≤ C.u n i + tolerance := by
  have h := le_max_left (quitValue (C.p n) i) (waitValue (C.p n) i (C.b (n+1) i))
  rw [← C.best n i] at h
  linarith only [h, C.small_regret n i]

theorem wait_le (n : ℕ) (i : Player) :
    waitValue (C.p n) i (C.u (n+1) i) ≤ C.u n i + tolerance := by
  have h := le_max_right (quitValue (C.p n) i) (waitValue (C.p n) i (C.b (n+1) i))
  rw [← C.best n i] at h
  have hm : waitValue (C.p n) i (C.u (n+1) i) ≤
      waitValue (C.p n) i (C.b (n+1) i) := by
    rw [linear_wait (C.p n) i (C.u (n+1) i), linear_wait (C.p n) i (C.b (n+1) i)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (C.nonneg_regret (n+1) i)
      (C.opposing_unit n i).1) _
  linarith only [hm,h,C.small_regret n i]

def error (n : ℕ) (i : Player) : ℝ :=
  C.p n i * (quitValue (C.p n) i - waitValue (C.p n) i (C.u (n+1) i))

theorem error_eq (n : ℕ) (i : Player) :
    C.u n i = waitValue (C.p n) i (C.u (n+1) i) + C.error n i := by
  rw [C.honest n i, oneDate_mix, error]
  ring

theorem loss_eq (n : ℕ) (i : Player) :
    C.loss n i = max (-C.error n i) 0 := by
  unfold loss error
  rw [mul_max_of_nonneg _ _ (C.unit n i).1, mul_zero]
  congr 1
  ring

theorem wait_gap (n : ℕ) (i : Player) :
    C.p n i * (waitValue (C.p n) i (C.u (n+1) i) - quitValue (C.p n) i)
      ≤ tolerance := by
  have hx := C.wait_le n i
  rw [C.error_eq n i] at hx
  unfold error at hx
  linarith only [hx]

theorem quit_gap (n : ℕ) (i : Player) :
    (1 - C.p n i) * (quitValue (C.p n) i - waitValue (C.p n) i (C.u (n+1) i))
      ≤ tolerance := by
  have hx := C.quit_le n i
  rw [C.error_eq n i] at hx
  unfold error at hx
  linarith only [hx]

theorem p_le_hazard (n : ℕ) (i : Player) : C.p n i ≤ 1 - jointSurvival (C.p n) := by
  rw [survival_factor (C.p n) i]
  have h := mul_le_mul_of_nonneg_left (C.opposing_unit n i).2 (sub_nonneg.mpr (C.unit n i).2)
  linarith

/-- Reaching a cut has the joint survival-product law. -/
theorem reach_split (n k l : ℕ) : C.reach n (k+l) = C.reach n k * C.reach (n+k) l := by
  induction l with
  | zero => simp [reach]
  | succ l ih =>
    rw [Nat.add_succ, reach, reach, ih, Nat.add_assoc]
    ring

/-- The sum of first-exit probabilities plus final survival is one. -/
theorem first_exit_mass (n k : ℕ) :
    (∑ j ∈ Finset.range k, C.reach n j * (1 - jointSurvival (C.p (n+j)))) +
      C.reach n k = 1 := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [Finset.sum_range_succ, reach]
    linear_combination ih

/-- Participation at first exit has mass at most one on every interval. -/
theorem participation_le (n k : ℕ) (i : Player) :
    (∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) i) ≤ 1 := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, C.reach n j * (1 - jointSurvival (C.p (n+j))) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (C.p_le_hazard (n+j) i) (C.reach_nonneg n j)
    _ ≤ 1 := by linarith only [C.first_exit_mass n k, C.reach_nonneg n k]

/-- Any flow identity with joint-survival multiplier telescopes exactly. -/
theorem telescope (x flow : ℕ → ℝ)
    (hf : ∀ t, x t = jointSurvival (C.p t) * x (t+1) + flow t)
    (n k : ℕ) :
    x n = (∑ j ∈ Finset.range k, C.reach n j * flow (n+j)) + C.reach n k * x (n+k) := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [Finset.sum_range_succ, reach, Nat.add_succ]
    rw [ih, hf (n+k)]
    ring

#print axioms first_exit_mass
#print axioms participation_le
#print axioms telescope

end Calendar

end

end Cardozo
