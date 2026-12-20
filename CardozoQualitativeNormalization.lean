module

public import CardozoTerminalQuitting

@[expose] public section

/-! Positive affine normalization of the rational terminal receipts, with the
perpetual receipt at player 0's upper endpoint and every rival's lower endpoint.
The normalization preserves the stopping-time incentive comparison under a
common smaller positive tolerance. -/

open Filter StochasticGame
open scoped BigOperators Classical Topology

namespace Cardozo

noncomputable section

/-- Distance between the two verified terminal endpoints for each player. -/
def qualitativeRange (i : Player) : ℝ := (upperQ i : ℝ) - (lowerQ i : ℝ)

theorem qualitativeRange_pos (i : Player) : 0 < qualitativeRange i := by
  fin_cases i <;> norm_num [qualitativeRange, upperQ, lowerQ]

theorem qualitativeRange_le (i : Player) : qualitativeRange i ≤ 1000001 := by
  fin_cases i <;> norm_num [qualitativeRange, upperQ, lowerQ]

/-- The normalized terminal table is rational. The live receipt becomes
one for player 0 and zero for each of the four rivals. -/
def normalizedPrizeQ (s : State) (i : Player) : ℚ :=
  if s = live then if i = 0 then 1 else 0
  else (prizeQ s i - lowerQ i) / (upperQ i - lowerQ i)

def normalizedPrize (s : State) (i : Player) : ℝ := (normalizedPrizeQ s i : ℝ)

@[simp] theorem normalizedPrize_live (i : Player) :
    normalizedPrize live i = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0 <;> simp [normalizedPrize, normalizedPrizeQ, hi]

theorem normalizedPrize_exit (s : State) (i : Player) (hs : s ≠ live) :
    normalizedPrize s i = (prize s i - (lowerQ i : ℝ)) / qualitativeRange i := by
  simp [normalizedPrize, normalizedPrizeQ, hs, qualitativeRange, prize]

theorem normalizedPrize_bounds (s : State) (i : Player) :
    0 ≤ normalizedPrize s i ∧ normalizedPrize s i ≤ 1 := by
  by_cases hs : s = live
  · subst s
    rw [normalizedPrize_live]
    split <;> norm_num
  · rw [normalizedPrize_exit s i hs]
    obtain ⟨hl, hu⟩ := prize_bounds s i
    exact ⟨div_nonneg (sub_nonneg.mpr hl) (qualitativeRange_pos i).le,
      (div_le_one (qualitativeRange_pos i)).mpr (sub_le_sub_right hu _)⟩

/-- Nonempty quitter sets realizing the lower endpoints. -/
def lowerWitness (i : Player) : State :=
  ![![false,false,false,true,true], ![false,false,false,false,true],
    ![false,false,false,true,false], ![false,true,true,false,false],
    ![false,false,true,false,false]] i

/-- Nonempty quitter sets realizing the upper endpoints. -/
def upperWitness (i : Player) : State :=
  ![![true,false,false,false,true], ![false,false,true,true,false],
    ![true,false,false,false,false], ![true,false,false,false,false],
    ![false,true,false,true,false]] i

private theorem lowerWitness_ne (i : Player) : lowerWitness i ≠ live := by
  intro h
  fin_cases i
  · simpa [lowerWitness, live] using congrFun h 3
  · simpa [lowerWitness, live] using congrFun h 4
  · simpa [lowerWitness, live] using congrFun h 3
  · simpa [lowerWitness, live] using congrFun h 1
  · simpa [lowerWitness, live] using congrFun h 2

private theorem upperWitness_ne (i : Player) : upperWitness i ≠ live := by
  intro h
  fin_cases i
  · simpa [upperWitness, live] using congrFun h 0
  · simpa [upperWitness, live] using congrFun h 2
  · simpa [upperWitness, live] using congrFun h 0
  · simpa [upperWitness, live] using congrFun h 0
  · simpa [upperWitness, live] using congrFun h 1

private theorem allRivalsWait_iff (s : State) :
    (∀ j : Player, j ≠ 0 → s j = false) ↔
    s 1 = false ∧ s 2 = false ∧ s 3 = false ∧ s 4 = false := by
  constructor
  · intro h
    exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
  · intro h j hj
    fin_cases j <;> simp_all

/-- Both bounds are actual extrema of the nonempty terminal receipt table. -/
theorem terminal_extrema_rat (i : Player) :
    (∃ a : State, a ≠ live ∧ prizeQ a i = lowerQ i) ∧
    (∃ a : State, a ≠ live ∧ prizeQ a i = upperQ i) := by
  constructor
  · refine ⟨lowerWitness i, lowerWitness_ne i, ?_⟩
    rw [prizeQ, ite_eq_right (lowerWitness_ne i)]
    simp only [allRivalsWait_iff]
    fin_cases i <;> norm_num [lowerWitness, lowerQ, bits, Fin.ext_iff]
  · refine ⟨upperWitness i, upperWitness_ne i, ?_⟩
    rw [prizeQ, ite_eq_right (upperWitness_ne i)]
    simp only [allRivalsWait_iff]
    fin_cases i <;> norm_num [upperWitness, upperQ, bits, Fin.ext_iff]

/-- A common positive approximation tolerance after normalization. -/
def qualitativeTolerance : ℝ := (tolerance / 2) / 1000001

theorem qualitativeTolerance_pos : 0 < qualitativeTolerance := by
  exact div_pos (div_pos tolerance_pos (by norm_num)) (by norm_num)

theorem qualitativeTolerance_mul (i : Player) :
    qualitativeRange i * qualitativeTolerance ≤ tolerance / 2 := by
  calc
    _ ≤ 1000001 * qualitativeTolerance :=
      mul_le_mul_of_nonneg_right (qualitativeRange_le i) qualitativeTolerance_pos.le
    _ = tolerance / 2 := by unfold qualitativeTolerance; ring

/-- Inverse normalization, for every reward table with the same finite-exit
receipts and the indicated extremal perpetual vector. -/
theorem normalizedPrize_inverse (r : State → Player → ℝ)
    (hLive : ∀ i, r live i = if i = 0 then (upperQ i : ℝ) else (lowerQ i : ℝ))
    (hExit : ∀ s, s ≠ live → ∀ i, r s i = prize s i)
    (s : State) (i : Player) :
    r s i = qualitativeRange i * normalizedPrize s i + (lowerQ i : ℝ) := by
  by_cases hs : s = live
  · subst s
    rw [hLive, normalizedPrize_live]
    by_cases hi : i = 0 <;> simp [hi, qualitativeRange]
  · rw [hExit s hs i, normalizedPrize_exit s i hs]
    have hd := (qualitativeRange_pos i).ne'
    field_simp
    ring

/-- The expected stopping-time payoff is transformed by the same positive
affine map. The residual survival mass is included; no almost-sure absorption
hypothesis is needed for this identity. -/
theorem normalizedTerminal_inverse (r : State → Player → ℝ)
    (hLive : ∀ i, r live i = if i = 0 then (upperQ i : ℝ) else (lowerQ i : ℝ))
    (hExit : ∀ s, s ≠ live → ∀ i, r s i = prize s i)
    (p : QuittingCalendar 5) (n : ℕ) (i : Player) :
    quittingTerminalPayoff r p n i = qualitativeRange i *
      quittingTerminalPayoff normalizedPrize p n i + (lowerQ i : ℝ) := by
  have hterm (a : State) := normalizedPrize_inverse r hLive hExit a i
  let d := qualitativeRange i
  let l : ℝ := lowerQ i
  have hsum : (∑ a : State, quittingMass p n a * (d * normalizedPrize a i + l)) =
      d * (∑ a : State, quittingMass p n a * normalizedPrize a i) +
        l * (∑ a : State, quittingMass p n a) := by
    calc
      _ = ∑ a : State, (d * (quittingMass p n a * normalizedPrize a i) +
          l * quittingMass p n a) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold quittingTerminalPayoff
  simp_rw [hterm]
  change (∑ a : State, quittingMass p n a * (d * normalizedPrize a i + l)) +
      (1 - ∑ a : State, quittingMass p n a) * (d * normalizedPrize live i + l) =
    d * ((∑ a : State, quittingMass p n a * normalizedPrize a i) +
      (1 - ∑ a : State, quittingMass p n a) * normalizedPrize live i) + l
  rw [hsum]
  ring

/-- Every normalized stopping-time SPE would give an SPE of the original
table with the modified perpetual payoff. -/
theorem normalized_terminal_false_of_modified
    (r : State → Player → ℝ)
    (hLive : ∀ i, r live i = if i = 0 then (upperQ i : ℝ) else (lowerQ i : ℝ))
    (hExit : ∀ s, s ≠ live → ∀ i, r s i = prize s i)
    (hno : ∀ p : QuittingCalendar 5, ¬ QuittingTerminalSPE r p (tolerance / 2))
    (p : QuittingCalendar 5) : ¬ QuittingTerminalSPE normalizedPrize p qualitativeTolerance := by
  intro h
  apply hno p
  intro n i q
  have hs := h n i q
  rw [normalizedTerminal_inverse r hLive hExit, normalizedTerminal_inverse r hLive hExit]
  have hd := mul_le_mul_of_nonneg_left hs (qualitativeRange_pos i).le
  have hm := qualitativeTolerance_mul i
  linarith

#print axioms terminal_extrema_rat
#print axioms normalizedPrize_bounds
#print axioms normalizedTerminal_inverse
#print axioms normalized_terminal_false_of_modified

end

end Cardozo
