module

public import CalendarIntervals
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Cardozo

open Filter
open scoped BigOperators Topology Classical

noncomputable section

def exitWeight (p : ProbVector) (a : State) : ℝ :=
  if a = live then 0 else weight p a

def marks (a : State) (i : Player) : ℝ := if a i then 1 else 0

theorem exitWeight_marks (p : ProbVector) (i : Player) :
    (∑ a : State, exitWeight p a * marks a i) = p i := by
  have h (a : State) : exitWeight p a * marks a i = weight p a * marks a i := by
    by_cases ha : a = live <;> simp [ha, marks, exitWeight, live]
  simp_rw [h]
  fin_cases i <;> simp [sum_states, weight, marks, Fin.prod_univ_five, Fintype.univ_bool] <;>
    ring

theorem exitWeight_nonneg (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (a : State) : 0 ≤ exitWeight p a := by
  unfold exitWeight
  split_ifs
  · rfl
  · exact weight_nonneg p hp a

theorem exitWeight_sum (p : ProbVector) : (∑ a : State, exitWeight p a) = 1 - jointSurvival p := by
  have h : (∑ a : State, exitWeight p a) + jointSurvival p = ∑ a : State, weight p a := by
    calc
      _ = ∑ a : State, (exitWeight p a + if a = live then weight p live else 0) := by
        simp [Finset.sum_add_distrib, jointSurvival]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = live <;> simp [ha, exitWeight]
  linarith only [h, weight_sum p]

theorem oneDate_exit (p : ProbVector) (i : Player) (x : ℝ) :
    oneDate p i x = jointSurvival p * x + ∑ a : State, exitWeight p a * prize a i := by
  rw [linear_oneDate]
  have h : oneDate p i 0 = ∑ a : State, exitWeight p a * prize a i := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a = live <;> simp [ha, exitWeight]
  rw [h, add_comm]

/-- A probability law on nonempty first-quitter sets. -/
structure ExitLaw where
  mass : State → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  no_live : mass live = 0
  total : ∑ a : State, mass a = 1

namespace ExitLaw

variable (d : ExitLaw)

def payoff (i : Player) : ℝ := ∑ a : State, d.mass a * prize a i

def participation (i : Player) : ℝ := ∑ a : State, d.mass a * marks a i

theorem payoff_coalition :
    7 ≤ 60 * d.payoff 2 - 2 * d.payoff 3 - 5 * d.payoff 4 + 87 * d.participation 3 := by
  have h (a : State) : 7 * d.mass a ≤ d.mass a *
      (60 * prize a 2 - 2 * prize a 3 - 5 * prize a 4 + 87 * marks a 3) := by
    by_cases ha : a = live
    · simp [ha, d.no_live]
    · have hb : ((bits a 3 : ℚ) : ℝ) = marks a 3 := by
        unfold bits marks
        split_ifs <;> norm_num
      have hr : (7 : ℝ) ≤ 60 * prize a 2 - 2 * prize a 3 - 5 * prize a 4 + 87 * marks a 3 := by
        rw [← hb]
        unfold prize
        exact_mod_cast coalition_bound_rat a ha
      rw [mul_comm 7 (d.mass a)]
      exact mul_le_mul_of_nonneg_left hr (d.nonneg a)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ h a
  have hl : (∑ a : State, 7 * d.mass a) = 7 := by rw [← Finset.mul_sum, d.total, mul_one]
  have hr : (∑ a : State, d.mass a *
      (60 * prize a 2 - 2 * prize a 3 - 5 * prize a 4 + 87 * marks a 3)) =
      60 * d.payoff 2 - 2 * d.payoff 3 - 5 * d.payoff 4 + 87 * d.participation 3 := by
    unfold payoff participation
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hl,hr] at hsum
  exact hsum

end ExitLaw

namespace Calendar

variable (C : Calendar)

def partialMass (n k : ℕ) (a : State) : ℝ :=
  ∑ j ∈ Finset.range k, C.reach n j * exitWeight (C.p (n+j)) a

theorem partialMass_nonneg (n k : ℕ) (a : State) : 0 ≤ C.partialMass n k a := by
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (C.reach_nonneg n j) (exitWeight_nonneg _ (C.unit (n+j)) a)

theorem partialMass_sum (n k : ℕ) : (∑ a : State, C.partialMass n k a) = 1 - C.reach n k := by
  unfold partialMass
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, exitWeight_sum]
  linarith only [C.first_exit_mass n k]

theorem partialMass_le (n k : ℕ) (a : State) : C.partialMass n k a ≤ 1 := by
  calc
    _ ≤ ∑ a : State, C.partialMass n k a := Finset.single_le_sum
      (fun b _ ↦ C.partialMass_nonneg n k b) (Finset.mem_univ a)
    _ ≤ 1 := by
      rw [C.partialMass_sum]
      exact sub_le_self _ (C.reach_nonneg n k)

def mass (n : ℕ) (a : State) : ℝ := ⨆ k : ℕ, C.partialMass n k a

theorem mass_limit (n : ℕ) (a : State) :
    Tendsto (fun k ↦ C.partialMass n k a) atTop (𝓝 (C.mass n a)) := by
  unfold mass
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro k
    unfold partialMass
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (C.reach_nonneg n k)
      (exitWeight_nonneg _ (C.unit (n+k)) a))
  · exact ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸ C.partialMass_le n k a⟩

theorem mass_live (n : ℕ) : C.mass n live = 0 := by
  unfold mass partialMass exitWeight
  simp

/-- A genuine law after proving that joint survival vanishes. -/
def exitLaw (n : ℕ) (proper : Tendsto (C.reach n) atTop (𝓝 0)) : ExitLaw where
  mass := C.mass n
  nonneg a := ge_of_tendsto' (C.mass_limit n a) (fun k ↦ C.partialMass_nonneg n k a)
  no_live := C.mass_live n
  total := by
    have hm := tendsto_finsetSum (Finset.univ : Finset State)
      (fun a _ ↦ C.mass_limit n a)
    have ht : Tendsto (fun k ↦ 1 - C.reach n k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub proper
    simp_rw [← C.partialMass_sum n] at ht
    exact tendsto_nhds_unique hm ht

theorem partial_moment (n k : ℕ) (f : State → ℝ) :
    (∑ a : State, C.partialMass n k a * f a) =
      ∑ j ∈ Finset.range k, C.reach n j * ∑ a : State, exitWeight (C.p (n+j)) a * f a := by
  unfold partialMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem participation_limit (n : ℕ) (proper : Tendsto (C.reach n) atTop (𝓝 0)) (i : Player) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) i) atTop
      (𝓝 ((C.exitLaw n proper).participation i)) := by
  have hm := tendsto_finsetSum (Finset.univ : Finset State)
    (fun a _ ↦ (C.mass_limit n a).mul_const (marks a i))
  simp_rw [C.partial_moment n _ (fun a ↦ marks a i), exitWeight_marks] at hm
  exact hm

theorem payoff_eq (n : ℕ) (proper : Tendsto (C.reach n) atTop (𝓝 0)) (i : Player)
    (M : ℝ) (hM : ∀ t, |C.u t i| ≤ M) :
    (C.exitLaw n proper).payoff i = C.u n i := by
  have htail : Tendsto (fun k ↦ C.reach n k * C.u (n+k) i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun k ↦ C.reach n k * C.u (n+k) i)
      (g := fun k ↦ C.reach n k * (-M)) (h := fun k ↦ C.reach n k * M)
    · simpa using proper.mul_const (-M)
    · simpa using proper.mul_const M
    · intro k
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hM (n+k))).1 (C.reach_nonneg n k)
    · intro k
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hM (n+k))).2 (C.reach_nonneg n k)
  let flow (t : ℕ) := ∑ a : State, exitWeight (C.p t) a * prize a i
  have hf (t : ℕ) : C.u t i = jointSurvival (C.p t) * C.u (t+1) i + flow t := by
    rw [C.honest, oneDate_exit]
  have heq (k : ℕ) : (∑ a : State, C.partialMass n k a * prize a i) +
      C.reach n k * C.u (n+k) i = C.u n i := by
    rw [C.partial_moment n k]
    exact (C.telescope (fun t ↦ C.u t i) flow hf n k).symm
  have hm := tendsto_finsetSum (Finset.univ : Finset State)
    (fun a _ ↦ (C.mass_limit n a).mul_const (prize a i))
  have ht := hm.add htail
  simp_rw [heq] at ht
  have he := tendsto_nhds_unique ht tendsto_const_nhds
  simpa [ExitLaw.payoff, exitLaw] using he

#print axioms ExitLaw.payoff_coalition
#print axioms exitLaw
#print axioms payoff_eq
#print axioms participation_limit

end Calendar

end

end Cardozo
