module

public import QuittingIncentiveRows

@[expose] public section

/-! Bellman loss accumulation for the unrestricted stopping-response supremum. -/

namespace Cardozo

open scoped BigOperators Classical

noncomputable section

/-- Multiplication by a factor in `[0,1]` preserves a unit upper bound. -/
theorem mul_le_unit {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

structure Calendar where
  p : ℕ → ProbVector
  unit : ∀ n i, 0 ≤ p n i ∧ p n i ≤ 1
  u : ℕ → Player → ℝ
  b : ℕ → Player → ℝ
  honest : ∀ n i, u n i = oneDate (p n) i (u (n + 1) i)
  best : ∀ n i, b n i = max (quitValue (p n) i) (waitValue (p n) i (b (n + 1) i))
  nonneg_regret : ∀ n i, u n i ≤ b n i
  small_regret : ∀ n i, b n i - u n i ≤ tolerance

namespace Calendar

variable (C : Calendar)

def loss (n : ℕ) (i : Player) : ℝ :=
  C.p n i * max (waitValue (C.p n) i (C.u (n + 1) i) - quitValue (C.p n) i) 0

theorem loss_nonneg (n : ℕ) (i : Player) : 0 ≤ C.loss n i := by
  exact mul_nonneg (C.unit n i).1 (le_max_right _ _)

/-- Exact additive Bellman decomposition with joint survival on the tail. -/
theorem decomposition (n : ℕ) (i : Player) :
    C.b n i - C.u n i =
      (1 - C.p n i) * (C.b n i - waitValue (C.p n) i (C.b (n+1) i)) +
      C.p n i * (C.b n i - quitValue (C.p n) i) +
      jointSurvival (C.p n) * (C.b (n+1) i - C.u (n+1) i) := by
  conv_lhs => rw [C.honest n i, oneDate_mix]
  rw [survival_factor (C.p n) i, linear_wait (C.p n) i (C.u (n+1) i),
    linear_wait (C.p n) i (C.b (n+1) i)]
  ring

theorem step (n : ℕ) (i : Player) :
    C.loss n i + jointSurvival (C.p n) * (C.b (n+1) i - C.u (n+1) i)
      ≤ C.b n i - C.u n i := by
  have hq := le_max_left (quitValue (C.p n) i) (waitValue (C.p n) i (C.b (n+1) i))
  have hw := le_max_right (quitValue (C.p n) i) (waitValue (C.p n) i (C.b (n+1) i))
  rw [← C.best n i] at hq hw
  have hwu : waitValue (C.p n) i (C.u (n+1) i) ≤ C.b n i := by
    apply le_trans _ hw
    rw [linear_wait (C.p n) i (C.u (n+1) i), linear_wait (C.p n) i (C.b (n+1) i)]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (C.nonneg_regret (n+1) i)
        (opposing_nonneg (C.p n) (C.unit n) i)) _
  have hm : C.loss n i ≤ C.p n i * (C.b n i - quitValue (C.p n) i) := by
    apply mul_le_mul_of_nonneg_left _ (C.unit n i).1
    exact max_le (sub_le_sub_right hwu _) (sub_nonneg.mpr hq)
  have hpos := mul_nonneg (sub_nonneg.mpr (C.unit n i).2) (sub_nonneg.mpr hw)
  rw [C.decomposition n i]
  linarith

def reach (cal : Calendar) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => reach cal n k * jointSurvival (cal.p (n+k))

theorem reach_nonneg (n k : ℕ) : 0 ≤ C.reach n k := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    exact mul_nonneg ih (survival_unit _ (C.unit (n+k))).1

theorem interval_bound (n k : ℕ) (i : Player) :
    (∑ j ∈ Finset.range k, C.reach n j * C.loss (n+j) i) +
      C.reach n k * (C.b (n+k) i - C.u (n+k) i) ≤ C.b n i - C.u n i := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left (C.step (n+k) i) (C.reach_nonneg n k)
    rw [Finset.sum_range_succ, reach, Nat.add_succ]
    nlinarith only [ih, h]

theorem weighted_loss (n k : ℕ) (i : Player) :
    (∑ j ∈ Finset.range k, C.reach n j * C.loss (n+j) i) ≤ tolerance := by
  have h := C.interval_bound n k i
  have hz := mul_nonneg (C.reach_nonneg n k) (sub_nonneg.mpr (C.nonneg_regret (n+k) i))
  exact (by linarith only [h,hz] : _ ≤ C.b n i - C.u n i).trans (C.small_regret n i)

#print axioms step
#print axioms weighted_loss

end Calendar

end

end Cardozo
