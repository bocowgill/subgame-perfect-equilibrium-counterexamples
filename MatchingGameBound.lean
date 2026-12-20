module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Enforcement of an approximate uniform modular lottery by a finite
matching/mismatching stage game. The two players independently randomize;
pure unilateral deviations bound the distribution of the mismatching player.
The induced probability of each modular initial segment is close to its
uniform probability, even when the matching player's distribution is arbitrary. -/

@[expose] public section

open scoped BigOperators Classical

namespace Cardozo

/-- The expected match when the first player uses a specified action. -/
theorem matching_pure_first {m : ℕ} (q : Fin m → ℝ) (a : Fin m) :
    (∑ b, q b * (if a = b then (1 : ℝ) else 0)) = q a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The expected match when the second player uses a specified action. -/
theorem matching_pure_second {m : ℕ} (p : Fin m → ℝ) (b : Fin m) :
    (∑ a, p a * (if a = b then (1 : ℝ) else 0)) = p b := by
  classical
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- Bilinear match probability for independent distributions. -/
theorem matching_sum {m : ℕ} (p q : Fin m → ℝ) :
    (∑ a, ∑ b, p a * q b * (if a = b then (1 : ℝ) else 0)) = ∑ j, p j * q j := by
  calc
    _ = ∑ a, p a * (∑ b, q b * (if a = b then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    _ = _ := by simp only [matching_pure_first]

/-- The pure deviations in the matching game bound each mass of the
second player's distribution, with no support assumption. -/
theorem matching_q_upper {m : ℕ} (hm : 0 < m) (p q : Fin m → ℝ) (ε : ℝ)
    (hp : ∑ j, p j = 1)
    (hqdev : ∀ j, q j ≤ (∑ l, p l * q l) + ε)
    (hpdev : ∀ j, (∑ l, p l * q l) ≤ p j + ε) :
    ∀ b, q b ≤ 1/(m : ℝ)+2*ε := by
  let u := ∑ l, p l * q l
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs : (m : ℝ) * u ≤ 1 + (m : ℝ) * ε := calc
    _ = ∑ _j : Fin m, u := by simp
    _ ≤ ∑ j, (p j + ε) := Finset.sum_le_sum fun j _ ↦ hpdev j
    _ = _ := by rw [Finset.sum_add_distrib, hp]; simp
  have hu : u - ε ≤ 1/(m : ℝ) := (le_div_iff₀ hm').2 (by nlinarith only [hs])
  intro b
  have hb := hqdev b
  change q b ≤ u + ε at hb
  linarith only [hb,hu]

/-- Translation by a fixed element of `Fin m` permutes the cyclic space.
Exactly `K` shifted elements lie in its initial segment of length `K`. -/
theorem modular_initial_segment_sum {m : ℕ} (hm : 0 < m) (K : ℕ) (hK : K ≤ m)
    (a : Fin m) :
    (∑ b : Fin m, if (a+b : Fin m).val < K then (1 : ℝ) else 0) = (K : ℝ) := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let e : Fin m ≃ Fin m := Equiv.addLeft a
  calc
    _ = ∑ b : Fin m, if (e b).val < K then (1 : ℝ) else 0 := rfl
    _ = ∑ b : Fin m, if b.val < K then (1 : ℝ) else 0 :=
      e.sum_comp (fun b : Fin m ↦ if b.val < K then (1 : ℝ) else 0)
    _ = (K : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun b : ℕ ↦ if b < K then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter]
      have hr : (Finset.range m).filter (· < K) = Finset.range K := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨And.right, fun hj ↦ ⟨hj.trans_le hK, hj⟩⟩
      rw [hr]
      simp

private theorem weighted_binary_bound {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hq : ∑ j, q j = 1)
    (hupper : ∀ b, q b ≤ 1/(m : ℝ)+2*ε) (hit : Fin m → ℝ)
    (hbin : ∀ b, hit b = 0 ∨ hit b = 1) :
    |(∑ b, q b * hit b) - (∑ b, hit b)/(m : ℝ)| ≤ 2*(m : ℝ)*ε := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  let v (b : Fin m) := q b - 1/(m : ℝ)
  have hv (b : Fin m) : v b ≤ 2*ε := by dsimp [v]; linarith only [hupper b]
  have hzero : ∑ b, v b = 0 := by
    simp only [v, Finset.sum_sub_distrib, hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
    field_simp
    ring
  have hpos : (∑ b, v b * hit b) ≤ 2*(m : ℝ)*ε := calc
    _ ≤ ∑ _b : Fin m, (2*ε) := by
      apply Finset.sum_le_sum
      intro b _
      rcases hbin b with h | h
      · rw [h,mul_zero]; linarith only [hε]
      · rw [h,mul_one]; exact hv b
    _ = _ := by simp; ring
  have hneg : (∑ b, v b * (1-hit b)) ≤ 2*(m : ℝ)*ε := calc
    _ ≤ ∑ _b : Fin m, (2*ε) := by
      apply Finset.sum_le_sum
      intro b _
      rcases hbin b with h | h
      · rw [h,sub_zero,mul_one]; exact hv b
      · rw [h,sub_self,mul_zero]; linarith only [hε]
    _ = _ := by simp; ring
  have hsplit : (∑ b, v b * hit b) + (∑ b, v b * (1-hit b)) = 0 := by
    rw [← Finset.sum_add_distrib, ← hzero]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have he : (∑ b, v b*hit b) = (∑ b, q b*hit b) - (∑ b, hit b)/(m : ℝ) := by
    simp only [v, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    ring
  rw [← he, abs_le]
  exact ⟨by linarith only [hneg,hsplit], hpos⟩

/-- At any approximate equilibrium of the matching gadget, an indicator
determined by the sum of the two independent cyclic actions has expectation
close to the uniform initial-segment probability. -/
theorem matching_modular_event_bound {m : ℕ} (hm : 0 < m) (p q : Fin m → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hp0 : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1)
    (hqdev : ∀ j, q j ≤ (∑ l, p l*q l)+ε)
    (hpdev : ∀ j, (∑ l, p l*q l) ≤ p j+ε) (K : ℕ) (hK : K ≤ m) :
    |(∑ a, ∑ b, p a*q b * (if (a+b : Fin m).val < K then (1 : ℝ) else 0)) -
      (K : ℝ)/(m : ℝ)| ≤ 2*(m : ℝ)*ε := by
  let hit (a b : Fin m) : ℝ := if (a+b : Fin m).val < K then 1 else 0
  let row (a : Fin m) : ℝ := ∑ b, q b * hit a b
  let B : ℝ := 2*(m : ℝ)*ε
  let C : ℝ := (K : ℝ)/(m : ℝ)
  have hupper := matching_q_upper hm p q ε hp hqdev hpdev
  have hrow (a : Fin m) : |row a - C| ≤ B := by
    have hh := weighted_binary_bound hm q ε hε hq hupper (hit a)
      (fun b ↦ by unfold hit; split <;> simp)
    rw [show (∑ b, hit a b) = (K : ℝ) from modular_initial_segment_sum hm K hK a] at hh
    exact hh
  have hall : (∑ a, ∑ b, p a*q b * hit a b) - C = ∑ a, p a*(row a-C) := by
    have hs : (∑ a, ∑ b, p a*q b*hit a b) = ∑ a, p a*row a := by
      apply Finset.sum_congr rfl
      intro a _
      unfold row
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    rw [hs]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  change |(∑ a, ∑ b, p a*q b*hit a b)-C| ≤ B
  rw [hall, abs_le]
  constructor
  · calc
      -B = ∑ a, p a * (-B) := by rw [← Finset.sum_mul, hp, one_mul]
      _ ≤ ∑ a, p a * (row a-C) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hrow a)).1 (hp0 a)
  · calc
      _ ≤ ∑ a, p a * B :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hrow a)).2 (hp0 a)
      _ = B := by rw [← Finset.sum_mul, hp, one_mul]

#print axioms matching_q_upper
#print axioms matching_modular_event_bound

end Cardozo
