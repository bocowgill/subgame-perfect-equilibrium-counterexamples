module

public import QuittingPayoffArithmetic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Cardozo

open scoped BigOperators
open scoped Classical

noncomputable section

abbrev ProbVector := Player → ℝ

def weight (p : ProbVector) (a : State) : ℝ :=
  ∏ i, if a i then p i else 1 - p i

def oneDate (p : ProbVector) (i : Player) (x : ℝ) : ℝ :=
  ∑ a : State, weight p a * (if a = live then x else prize a i)

def quitValue (p : ProbVector) (i : Player) : ℝ :=
  oneDate (Function.update p i 1) i 0

def waitValue (p : ProbVector) (i : Player) (x : ℝ) : ℝ :=
  oneDate (Function.update p i 0) i x

def stateEquiv : State ≃ Bool × Bool × Bool × Bool × Bool where
  toFun a := (a 0, a 1, a 2, a 3, a 4)
  invFun a := ![a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]
  left_inv a := by
    funext i
    fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨a0,a1,a2,a3,a4⟩
    rfl

theorem sum_states (f : State → ℝ) :
    (∑ a : State, f a) =
      ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool,
        f ![a0,a1,a2,a3,a4] := by
  calc
    _ = ∑ b : Bool × Bool × Bool × Bool × Bool, f (stateEquiv.symm b) :=
      Fintype.sum_equiv stateEquiv _ _ (by simp)
    _ = _ := by simp only [Fintype.sum_prod_type, stateEquiv, Equiv.coe_fn_symm_mk]

theorem weight_sum (p : ProbVector) : (∑ a : State, weight p a) = 1 := by
  rw [sum_states]
  simp [weight, Fin.prod_univ_five, Fintype.univ_bool]
  ring

private theorem tuple_live (a b c d e : Bool) :
    (![a,b,c,d,e] : State) = live ↔
      a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false := by
  simp [funext_iff, Fin.forall_fin_succ, live]

private theorem tuple_others (a b c d e : Bool) :
    (∀ j : Player, j ≠ 0 → (![a,b,c,d,e] : State) j = false) ↔
      b = false ∧ c = false ∧ d = false ∧ e = false := by
  constructor
  · intro h
    exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
  · intro h j hj
    fin_cases j <;> simp_all

theorem quit_one (p : ProbVector) : quitValue p 1 = p 0 := by
  simp [quitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, prize, prizeQ, bits, Function.update, Fin.ext_iff]
  ring

def coreSurvival (p : ProbVector) : ℝ :=
  (1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4)

def coreOpposing (p : ProbVector) (i : Player) : ℝ :=
  coreSurvival (Function.update p i 0)

set_option linter.unusedSimpArgs false in
theorem wait_zero (p : ProbVector) (x : ℝ) :
    waitValue p 0 x = coreSurvival p * x + (1 - coreSurvival p) -
      1000000 * p 3 * p 4 := by
  simp [waitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival]
  ring

set_option linter.unusedSimpArgs false in
theorem quit_zero (p : ProbVector) :
    quitValue p 0 = (101 / 100) * (1 - coreSurvival p) - 1000000 * p 3 * p 4 := by
  simp [quitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival]
  ring

set_option linter.unusedSimpArgs false in
theorem wait_one (p : ProbVector) (x : ℝ) :
    waitValue p 1 x = (1 - p 0) * (coreOpposing p 1 * x + 4*p 2 + 2*p 3 - p 4) + 2*p 0 := by
  simp [waitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival, coreOpposing]
  ring

set_option linter.unusedSimpArgs false in
theorem wait_two (p : ProbVector) (x : ℝ) :
    waitValue p 2 x = (1 - p 0) * (coreOpposing p 2 * x + (p 1 + p 4)/4 - p 3) + p 0 * (1 + coreOpposing p 2 / 200) := by
  simp [waitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival, coreOpposing]
  ring

set_option linter.unusedSimpArgs false in
theorem wait_three (p : ProbVector) (x : ℝ) :
    waitValue p 3 x = (1 - p 0) * (coreOpposing p 3 * x - p 1 - p 2 + 4*p 4) + 20*p 0 := by
  simp [waitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival, coreOpposing]
  ring

set_option linter.unusedSimpArgs false in
theorem wait_four (p : ProbVector) (x : ℝ) :
    waitValue p 4 x = (1 - p 0) * (coreOpposing p 4 * x + 2*p 1 - p 2 + 4*p 3) + 2*p 0 := by
  simp [waitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival, coreOpposing]
  ring

set_option linter.unusedSimpArgs false in
theorem quit_two (p : ProbVector) :
    quitValue p 2 = p 0 + (1 - p 0) * ((p 1 + p 4)/4 - p 3) := by
  simp [quitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival, coreOpposing]
  ring

set_option linter.unusedSimpArgs false in
theorem quit_three (p : ProbVector) :
    quitValue p 3 = p 0 + 8 * (1 - p 0) * p 4 := by
  simp [quitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival, coreOpposing]
  ring

set_option linter.unusedSimpArgs false in
theorem quit_four (p : ProbVector) :
    quitValue p 4 = p 0 := by
  simp [quitValue, oneDate, sum_states, Fintype.univ_bool, weight, Fin.prod_univ_five,
    tuple_live, tuple_others, prize, prizeQ, bits, Function.update, coreSurvival, coreOpposing]
  ring

def jointSurvival (p : ProbVector) : ℝ := weight p live

def opponentsSurvival (p : ProbVector) (i : Player) : ℝ :=
  jointSurvival (Function.update p i 0)

theorem linear_oneDate (p : ProbVector) (i : Player) (x : ℝ) :
    oneDate p i x = oneDate p i 0 + jointSurvival p * x := by
  classical
  unfold oneDate jointSurvival
  calc
    _ = ∑ a : State, (weight p a * (if a = live then 0 else prize a i) +
          if a = live then weight p live * x else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = live <;> simp [h]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem linear_wait (p : ProbVector) (i : Player) (x : ℝ) :
    waitValue p i x = waitValue p i 0 + opponentsSurvival p i * x :=
  linear_oneDate _ _ _

theorem survival_factor (p : ProbVector) (i : Player) :
    jointSurvival p = (1 - p i) * opponentsSurvival p i := by
  fin_cases i <;> simp [jointSurvival, opponentsSurvival, weight, live,
    Fin.prod_univ_five, Function.update] <;> ring

theorem weight_nonneg (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (a : State) : 0 ≤ weight p a := by
  unfold weight
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [(hp i).1, (hp i).2]

theorem survival_unit (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ jointSurvival p ∧ jointSurvival p ≤ 1 := by
  constructor
  · exact weight_nonneg p hp live
  · unfold jointSurvival
    rw [← weight_sum p]
    exact Finset.single_le_sum (fun a _ ↦ weight_nonneg p hp a) (Finset.mem_univ live)

theorem opposing_nonneg (p : ProbVector) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (i : Player) : 0 ≤ opponentsSurvival p i := by
  apply (survival_unit _ ?_).1
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simpa [Function.update_of_ne h] using hp j

set_option linter.unusedSimpArgs false in
theorem oneDate_mix (p : ProbVector) (i : Player) (x : ℝ) :
    oneDate p i x = p i * quitValue p i + (1 - p i) * waitValue p i x := by
  fin_cases i <;>
    simp [quitValue, waitValue, oneDate, sum_states, Fintype.univ_bool, weight,
      Fin.prod_univ_five, tuple_live, tuple_others, prize, prizeQ, bits, Function.update] <;>
    ring

#print axioms wait_zero
#print axioms wait_two
#print axioms oneDate_mix
#print axioms linear_wait

end

end Cardozo
