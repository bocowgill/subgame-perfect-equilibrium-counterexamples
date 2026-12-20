module

public import QuittingProbabilities
public import PeriodicCalendar

@[expose] public section

namespace Cardozo

open scoped BigOperators Classical Topology
open Filter

noncomputable section

/-- One if at least one of the four core players quits. -/
def coreMarkQ (a : State) : ℚ := if ∀ j : Player, j ≠ 0 → a j = false then 0 else 1

def coreMark (a : State) : ℝ := coreMarkQ a

private theorem all_false_iff (a : State) :
    a = live ↔ a 0 = false ∧ a 1 = false ∧ a 2 = false ∧ a 3 = false ∧ a 4 = false := by
  constructor
  · intro h
    simp [h,live]
  · intro h
    funext j
    fin_cases j <;> tauto

private theorem others_false_iff (a : State) :
    (∀ j : Player, j ≠ 0 → a j = false) ↔
      a 1 = false ∧ a 2 = false ∧ a 3 = false ∧ a 4 = false := by
  constructor
  · intro h
    exact ⟨h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩
  · intro h j hj
    fin_cases j <;> simp_all

set_option maxHeartbeats 800000 in
private theorem core_table_rat (a : State) (ha : a ≠ live) :
    prizeQ a 0 ≤ 101/100 * coreMarkQ a ∧
      1 - 2 * coreMarkQ a ≤ prizeQ a 2 ∧
      prizeQ a 4 ≤ 2 + 4 * coreMarkQ a ∧
      ∀ i : Player, i ≠ 0 → 1 - 3 * coreMarkQ a ≤ prizeQ a i := by
  have hl := all_false_iff a
  have hs := others_false_iff a
  refine ⟨?_,?_,?_,fun i hi ↦ ?_⟩
  · simp only [prizeQ, coreMarkQ, bits, ite_eq_right ha, hs]
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      cases h3 : a 3 <;> cases h4 : a 4 <;> norm_num [h0,h1,h2,h3,h4]
  · simp only [prizeQ, coreMarkQ, bits, ite_eq_right ha, hs]
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      cases h3 : a 3 <;> cases h4 : a 4 <;> norm_num [h0,h1,h2,h3,h4]
    exact ha (hl.mpr ⟨h0,h1,h2,h3,h4⟩)
  · simp only [prizeQ, coreMarkQ, bits, ite_eq_right ha, hs]
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      cases h3 : a 3 <;> cases h4 : a 4 <;> norm_num [h0,h1,h2,h3,h4]
  · fin_cases i
    · exact (hi rfl).elim
    all_goals
      simp only [prizeQ,coreMarkQ,bits,ite_eq_right ha,hs]
      cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
        cases h3 : a 3 <;> cases h4 : a 4 <;> norm_num [h0,h1,h2,h3,h4]
      exact ha (hl.mpr ⟨h0,h1,h2,h3,h4⟩)

theorem core_table (a : State) (ha : a ≠ live) :
    prize a 0 ≤ 101/100 * coreMark a ∧
      1 - 2 * coreMark a ≤ prize a 2 ∧
      prize a 4 ≤ 2 + 4 * coreMark a ∧
      ∀ i : Player, i ≠ 0 → 1 - 3 * coreMark a ≤ prize a i := by
  have h := core_table_rat a ha
  unfold prize coreMark
  refine ⟨?_, by exact_mod_cast h.2.1,
    by exact_mod_cast h.2.2.1, fun i hi ↦ by exact_mod_cast h.2.2.2 i hi⟩
  have h0 : (prizeQ a 0 : ℝ) ≤ ((101/100 * coreMarkQ a : ℚ) : ℝ) := by exact_mod_cast h.1
  push_cast at h0
  exact h0

theorem exitWeight_coreMark (p : ProbVector) :
    (∑ a : State, exitWeight p a * coreMark a) = coreHazard p := by
  have he (a : State) : exitWeight p a * coreMark a = weight p a * coreMark a := by
    by_cases ha : a = live
    · simp [ha,exitWeight,coreMark,coreMarkQ,live]
    · simp [ha,exitWeight]
  simp_rw [he]
  simp [sum_states, weight, coreMark, coreMarkQ, others_false_iff,
    Fin.prod_univ_five, Fintype.univ_bool, coreHazard, coreSurvival]
  ring

namespace Calendar

variable (C : Calendar)

def coreExit (n k : ℕ) : ℝ := ∑ j ∈ Finset.range k, C.reach n j * coreHazard (C.p (n+j))

theorem coreExit_nonneg (n k : ℕ) : 0 ≤ C.coreExit n k := by
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (C.reach_nonneg n j)
    (coreHazard_nonneg _ (C.unit (n+j)))

theorem coreExit_le_participation (n k : ℕ) :
    C.coreExit n k ≤
      (∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) 1) +
      (∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) 2) +
      (∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) 3) +
      (∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) 4) := by
  unfold coreExit
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (core_union _ (C.unit (n+j))) (C.reach_nonneg n j)
  linarith only [h]

theorem reach_le_one_boot (n k : ℕ) : C.reach n k ≤ 1 :=
  (C.reach_le_opposingReach n 0 k).trans (C.opposingReach_le_one n 0 k)

private theorem receipt_core (n k : ℕ) (i : Player) (hi : i ≠ 0) :
    C.reach n k * C.u (n+k) i + (1 - C.reach n k) - 3*C.coreExit n k ≤ C.u n i := by
  let f (t : ℕ) := ∑ a : State, exitWeight (C.p t) a * prize a i
  have hf (t : ℕ) : C.u t i = jointSurvival (C.p t) * C.u (t+1) i + f t := by
    rw [C.honest,oneDate_exit]
  have h := C.telescope (fun t ↦ C.u t i) f hf n k
  have hlocal (t : ℕ) : 1 - jointSurvival (C.p t) - 3*coreHazard (C.p t) ≤ f t := by
    rw [← exitWeight_sum, ← exitWeight_coreMark, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a = live
    · simp [ha,exitWeight]
    · have h := mul_le_mul_of_nonneg_left ((core_table a ha).2.2.2 i hi)
        (exitWeight_nonneg _ (C.unit t) a)
      linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.range k)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hlocal (n+j)) (C.reach_nonneg n j))
  have he : (∑ j ∈ Finset.range k,
      C.reach n j * (1 - jointSurvival (C.p (n+j)) - 3*coreHazard (C.p (n+j)))) =
      (∑ j ∈ Finset.range k, C.reach n j * (1-jointSurvival (C.p (n+j)))) -
        3*C.coreExit n k := by
    calc
      _ = ∑ j ∈ Finset.range k,
          (C.reach n j*(1-jointSurvival (C.p (n+j))) -
            3*(C.reach n j*coreHazard (C.p (n+j)))) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [coreExit,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [he] at hs
  linarith only [hs,h,C.first_exit_mass n k]

private theorem receipt_zero_upper (n k : ℕ) :
    C.u n 0 ≤ C.reach n k * C.u (n+k) 0 + 1.01 * C.coreExit n k := by
  let f (t : ℕ) := ∑ a : State, exitWeight (C.p t) a * prize a 0
  have hf (t : ℕ) : C.u t 0 = jointSurvival (C.p t) * C.u (t+1) 0 + f t := by
    rw [C.honest,oneDate_exit]
  have h := C.telescope (fun t ↦ C.u t 0) f hf n k
  have hs (t : ℕ) : f t ≤ 1.01*coreHazard (C.p t) := by
    rw [← exitWeight_coreMark,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a = live
    · simp [ha,exitWeight]
    · have h := mul_le_mul_of_nonneg_left (core_table a ha).1
        (exitWeight_nonneg _ (C.unit t) a)
      linarith only [h]
  have ht := Finset.sum_le_sum (s := Finset.range k)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hs (n+j)) (C.reach_nonneg n j))
  have he : (∑ j ∈ Finset.range k, C.reach n j * (1.01*coreHazard (C.p (n+j)))) =
      1.01*C.coreExit n k := by
    rw [coreExit,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at ht
  linarith only [h,ht]

def HighInput (t : ℕ) : Prop :=
  ∀ i : Player, i ≠ 0 → 0.000015 ≤ C.u (t+1) i

/-- The local premium lemmas at high-input dates. -/
def HighPremium : Prop :=
  ∀ t, C.HighInput t → ∀ i : Player, i ≠ 0 →
    (if i = 2 then 0.00000005 else 0.00001) ≤
      waitValue (C.p t) i (C.u (t+1) i) - quitValue (C.p t) i

theorem high_participation (hprem : C.HighPremium) (n k : ℕ)
    (high : ∀ j<k, C.HighInput (n+j)) (i : Player) (hi : i ≠ 0) :
    (if i = 2 then 0.00000005 else 0.00001) *
      (∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) i) ≤ tolerance := by
  let r : ℝ := if i = 2 then 0.00000005 else 0.00001
  have hl (j : ℕ) (hj : j<k) :
      r * C.p (n+j) i ≤ C.loss (n+j) i := by
    apply (mul_le_mul_of_nonneg_right (hprem _ (high _ hj) _ hi) (C.unit (n+j) i).1).trans
    apply mul_le_mul_of_nonneg_right (le_max_left _ _) (C.unit (n+j) i).1 |>.trans_eq
    unfold loss
    ring
  have hs := Finset.sum_le_sum (s := Finset.range k)
    (fun j hj ↦ mul_le_mul_of_nonneg_left (hl j (Finset.mem_range.mp hj)) (C.reach_nonneg n j))
  have he : (∑ j ∈ Finset.range k, C.reach n j * (r * C.p (n+j) i)) =
      r * (∑ j ∈ Finset.range k, C.reach n j * C.p (n+j) i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hs
  exact hs.trans (C.weighted_loss n k i)

theorem high_core_exit (hprem : C.HighPremium) (n k : ℕ)
    (high : ∀ j<k, C.HighInput (n+j)) :
    C.coreExit n k ≤ 0.0000005 := by
  have h1 := C.high_participation hprem n k high 1 (by decide)
  have h2 := C.high_participation hprem n k high 2 (by decide)
  have h3 := C.high_participation hprem n k high 3 (by decide)
  have h4 := C.high_participation hprem n k high 4 (by decide)
  norm_num [tolerance, Fin.ext_iff] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4,C.coreExit_le_participation n k]

theorem high_backward (hprem : C.HighPremium) (n : ℕ)
    (hend : ∀ i : Player, i ≠ 0 → 0.00003 ≤ C.u n i) :
    ∀ l≤n, ∀ i : Player, i ≠ 0 → 0.000015 ≤ C.u (n-l) i := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl i hi
    by_cases h0 : l = 0
    · subst l
      simp only [Nat.sub_zero]
      linarith only [hend i hi]
    have hh : ∀ j<l, C.HighInput (n-l+j) := by
      intro j hj
      unfold HighInput
      intro k hk
      have h := ih (l-(j+1)) (by omega) (by omega) k hk
      rwa [show n-(l-(j+1)) = n-l+j+1 by omega] at h
    have h := C.receipt_core (n-l) l i hi
    rw [Nat.sub_add_cancel hl] at h
    have hprod := mul_le_mul_of_nonneg_left (hend i hi) (C.reach_nonneg (n-l) l)
    have hreach := C.reach_le_one_boot (n-l) l
    have hexit := C.high_core_exit hprem (n-l) l hh
    linarith only [hprod,hreach,hexit,h]

theorem high_everywhere (hprem : C.HighPremium) {k : ℕ} (hk : 0 < k)
    (hperiod : ∀ t, C.u (t+k) = C.u t) (n : ℕ)
    (hend : ∀ i : Player, i ≠ 0 → 0.00003 ≤ C.u n i) :
    ∀ t, C.HighInput t := by
  have hper (j : ℕ) : C.u (n+k*j) = C.u n := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,hperiod,ih]
  intro t i hi
  have ht : t+1 ≤ n+k*(t+1) := by
    have h0 := Nat.mul_le_mul_right (t+1) (show 1 ≤ k by omega)
    omega
  have h := C.high_backward hprem (n+k*(t+1)) (by rw [hper]; exact hend)
    (n+k*(t+1)-(t+1)) (Nat.sub_le _ _) i hi
  rwa [show n+k*(t+1)-(n+k*(t+1)-(t+1))=t+1 by omega] at h

/-- A pure wait over a finite block yields at least r when core opponents quit,
provided that on each date the 3--4 tie penalty is at most (1-r) times
the probability of a core exit. -/
theorem wait_zero_prefix (n k : ℕ) (r : ℝ)
    (hl : ∀ j<k, 1000000*C.p (n+j) 4 ≤ 1-r) :
    r*(1-C.opposingReach n 0 k) + C.opposingReach n 0 k*C.b (n+k) 0 ≤ C.b n 0 := by
  induction k with
  | zero => simp [opposingReach]
  | succ k ih =>
    have hbest : waitValue (C.p (n+k)) 0 (C.b (n+k+1) 0) ≤ C.b (n+k) 0 := by
      rw [C.best (n+k) 0]
      exact le_max_right _ _
    rw [wait_zero] at hbest
    have hp := p_le_coreHazard _ (C.unit (n+k)) 3 (by decide)
    have hcol := mul_le_mul_of_nonneg_right hp
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000000) (C.unit (n+k) 4).1)
    have hc := mul_le_mul_of_nonneg_right (hl k (by omega))
      (coreHazard_nonneg _ (C.unit (n+k)))
    unfold coreHazard at hcol hc
    have hs : r*(1-opponentsSurvival (C.p (n+k)) 0) +
        opponentsSurvival (C.p (n+k)) 0*C.b (n+k+1) 0 ≤ C.b (n+k) 0 := by
      rw [opponent_zero]
      linarith only [hcol,hc,hbest]
    have hmul := mul_le_mul_of_nonneg_left hs (C.opposingReach_nonneg n 0 k)
    rw [opposingReach,show n+(k+1)=n+k+1 by omega]
    nlinarith only [ih (fun j hj ↦ hl j (by omega)),hmul]

private theorem high_p4 (hprem : C.HighPremium) (high : ∀ t, C.HighInput t) (t : ℕ) :
    1000000*C.p t 4 ≤ 0.001 := by
  have h := hprem t (high t) 4 (by decide)
  norm_num [Fin.ext_iff] at h
  have hm := mul_le_mul_of_nonneg_left h (C.unit t 4).1
  have hw := C.wait_gap t 4
  norm_num [tolerance] at hw
  linarith only [hm,hw]

theorem no_high_cut (hprem : C.HighPremium) {k : ℕ} (hk : 0 < k)
    (hperiod : ∀ t, C.u (t+k) = C.u t)
    (hproper : ∀ n, Tendsto (C.reach n) atTop (𝓝 0))
    (hopposing : ∀ n i, Tendsto (C.opposingReach n i) atTop (𝓝 0))
    (M : ℝ) (hM : ∀ t, |C.u t 0| ≤ M ∧ |C.b t 0| ≤ M) (n : ℕ) :
    ∃ i : Player, i ≠ 0 ∧ C.u n i < 0.00003 := by
  by_contra! hn
  have hhigh := C.high_everywhere hprem hk hperiod n hn
  have hu0 : C.u n 0 ≤ 1.01*0.0000005 := by
    have hu (j : ℕ) := C.receipt_zero_upper n j
    have hh (j : ℕ) := C.high_core_exit hprem n j (fun a _ ↦ hhigh (n+a))
    have he (j : ℕ) : C.u n 0 ≤ C.reach n j * M + 1.01*0.0000005 := by
      have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hM (n+j)).1).2
        (C.reach_nonneg n j)
      linarith only [hu j,hh j,hm]
    have ht : Tendsto (fun j ↦ C.reach n j*M+1.01*0.0000005) atTop
        (𝓝 (1.01*0.0000005)) := by
      simpa using ((hproper n).mul_const M).add_const (1.01*0.0000005)
    exact ge_of_tendsto' ht he
  have hb0 : 0.999 ≤ C.b n 0 := by
    have he (j : ℕ) :
        0.999*(1-C.opposingReach n 0 j)+C.opposingReach n 0 j*(-M) ≤ C.b n 0 := by
      have h := C.wait_zero_prefix n j 0.999 (fun a _ ↦ by
        have ha := C.high_p4 hprem hhigh (n+a)
        norm_num
        norm_num at ha
        exact ha)
      have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hM (n+j)).2).1
        (C.opposingReach_nonneg n 0 j)
      linarith only [h,hm]
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub (hopposing n 0)
    have ht : Tendsto (fun j ↦ 0.999*(1-C.opposingReach n 0 j)+C.opposingReach n 0 j*(-M))
        atTop (𝓝 0.999) := by
      simpa using ((h1.const_mul (0.999:ℝ)).add ((hopposing n 0).mul_const (-M)))
    exact le_of_tendsto' ht he
  norm_num [tolerance] at hu0 hb0 ⊢
  have hg := C.small_regret n 0
  norm_num [tolerance] at hg
  linarith only [hu0,hb0,hg]

private theorem opposing_exit_mass (n k : ℕ) :
    (∑ j ∈ Finset.range k, C.opposingReach n 0 j * coreHazard (C.p (n+j))) +
       C.opposingReach n 0 k = 1 := by
  induction k with
  | zero => simp [opposingReach]
  | succ k ih =>
    rw [Finset.sum_range_succ,opposingReach,opponent_zero,coreHazard]
    linarith only [ih]

theorem coreExit_le_opp_exit (n k : ℕ) :
    C.coreExit n k ≤ 1-C.opposingReach n 0 k := by
  have h := Finset.sum_le_sum (s := Finset.range k) (fun j _ ↦
    mul_le_mul_of_nonneg_right (C.reach_le_opposingReach n 0 j)
      (coreHazard_nonneg _ (C.unit (n+j))))
  unfold coreExit
  linarith only [h,C.opposing_exit_mass n k]

private theorem receipt_difference (n k : ℕ) :
    C.u n 4 - 2*C.u n 2 ≤ C.reach n k*(C.u (n+k) 4 - 2*C.u (n+k) 2) +
      8*C.coreExit n k := by
  let f (t : ℕ) := ∑ a : State, exitWeight (C.p t) a * (prize a 4 - 2*prize a 2)
  have hf (t : ℕ) : C.u t 4-2*C.u t 2 =
      jointSurvival (C.p t)*(C.u (t+1) 4-2*C.u (t+1) 2) + f t := by
    have hs : f t = (∑ a : State, exitWeight (C.p t) a * prize a 4) -
        2*(∑ a : State, exitWeight (C.p t) a * prize a 2) := by
      calc
        f t = ∑ a : State, (exitWeight (C.p t) a * prize a 4 -
            2*(exitWeight (C.p t) a * prize a 2)) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by simp only [Finset.sum_sub_distrib,Finset.mul_sum]
    rw [C.honest t 4,C.honest t 2,oneDate_exit,oneDate_exit,hs]
    ring
  have h := C.telescope (fun t ↦ C.u t 4-2*C.u t 2) f hf n k
  have hlocal (t : ℕ) : f t ≤ 8*coreHazard (C.p t) := by
    rw [← exitWeight_coreMark,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a = live
    · simp [ha,exitWeight]
    · have ht := core_table a ha
      have h1 : prize a 4-2*prize a 2 ≤ 8*coreMark a := by
        linarith only [ht.2.1,ht.2.2.1]
      have hw := mul_le_mul_of_nonneg_left h1 (exitWeight_nonneg _ (C.unit t) a)
      linarith only [hw]
  have hs := Finset.sum_le_sum (s := Finset.range k)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hlocal (n+j)) (C.reach_nonneg n j))
  have he : (∑ j ∈ Finset.range k, C.reach n j * (8*coreHazard (C.p (n+j)))) =
      8*C.coreExit n k := by
    rw [coreExit,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hs
  linarith only [hs,h]

private theorem zero_lower_from_prefix (n k : ℕ) (hl : ∀ j<k, C.p (n+j) 4 ≤ 1/3000000)
    (hlow : -1200*(2*tolerance) ≤ C.u (n+k) 0) :
    (2/3)*C.coreExit n k-1201*(2*tolerance) ≤ C.u n 0 := by
  have hw := C.wait_zero_prefix n k (2/3) (fun j hj ↦ by
    have hh := hl j hj
    linarith only [hh])
  have hb := mul_le_mul_of_nonneg_left ((hlow.trans (C.nonneg_regret (n+k) 0)))
    (C.opposingReach_nonneg n 0 k)
  have hm := mul_le_mul_of_nonpos_right (C.opposingReach_le_one n 0 k)
    (show -1200*(2*tolerance) ≤ 0 by norm_num [tolerance])
  have hc := C.coreExit_le_opp_exit n k
  have hr := C.small_regret n 0
  norm_num [tolerance] at hb hm hr ⊢
  linarith only [hw,hb,hm,hc,hr]

private theorem four_upper_at_large (t : ℕ) (h : 1/3000000 ≤ C.p t 4) :
    C.u t 4 ≤ C.p t 0 + 3000000*tolerance := by
  have hg := C.wait_gap t 4
  rw [quit_four] at hg
  have he := C.error_eq t 4
  rw [error,quit_four] at he
  have hmul := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr (C.unit t 4).2)
  have hunit := mul_le_mul_of_nonneg_right (C.unit t 4).1 tolerance_pos.le
  have hp : C.p t 4*(C.u t 4-C.p t 0) ≤ tolerance := by
    calc
      _ = (1-C.p t 4)*(C.p t 4*(waitValue (C.p t) 4 (C.u (t+1) 4)-C.p t 0)) := by
        rw [he]
        ring
      _ ≤ _ := by linarith only [hmul,hunit]
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ C.u t 4-C.p t 0 by
    linarith only [hn,tolerance_pos])
  linarith only [hm,hp,hn]

/-- The chronological first-large-fourth cut controls the fourth continuation
payoff by the weighted price of core exits. -/
theorem fourth_price_bound (H beta M : ℝ) (hH : 0 ≤ H) (hbeta : 0 ≤ beta)
    (hzero : ∀ t, -1200*(2*tolerance) ≤ C.u t 0)
    (htwo : ∀ t, -beta ≤ C.u t 2)
    (hHupper : ∀ t, C.p t 0 ≤ H)
    (hM : ∀ t, C.u t 4 ≤ M)
    (hproper : ∀ n, Tendsto (C.reach n) atTop (𝓝 0)) (n : ℕ) :
    C.u n 4 ≤ 12*C.u n 0 + 2*C.u n 2 + H + 2*beta + 0.0000001 := by
  by_cases hex : ∃ k : ℕ, 1/3000000 ≤ C.p (n+k) 4
  · let k := Nat.find hex
    have hlarge := Nat.find_spec hex
    change 1/3000000 ≤ C.p (n+k) 4 at hlarge
    have hsmall (j : ℕ) (hj : j<k) : C.p (n+j) 4 ≤ 1/3000000 := by
      exact (not_le.mp (Nat.find_min hex hj)).le
    have hzero' := C.zero_lower_from_prefix n k hsmall (hzero (n+k))
    have hfour := C.four_upper_at_large _ hlarge
    have hterminal : C.u (n+k) 4-2*C.u (n+k) 2 ≤ H+2*beta+3000000*tolerance := by
      linarith only [hfour,hHupper (n+k),htwo (n+k)]
    have hm := mul_le_mul_of_nonneg_left hterminal (C.reach_nonneg n k)
    have hr := mul_le_mul_of_nonneg_right (C.reach_le_one_boot n k)
      (show 0 ≤ H+2*beta+3000000*tolerance by linarith only [hH,hbeta,tolerance_pos])
    have hd := C.receipt_difference n k
    norm_num [tolerance] at hzero' hm hr
    linarith only [hd, hzero', hm, hr]
  · push Not at hex
    have hle (k : ℕ) : C.u n 4 - 2*C.u n 2 -12*C.u n 0 ≤
        C.reach n k * (M+2*beta) + 12*1201*(2*tolerance) := by
      have hzero' := C.zero_lower_from_prefix n k (fun j _ ↦ (hex j).le) (hzero (n+k))
      have hm := mul_le_mul_of_nonneg_left
        (show C.u (n+k) 4 - 2*C.u (n+k) 2 ≤ M+2*beta by
          linarith only [hM (n+k),htwo (n+k)]) (C.reach_nonneg n k)
      linarith only [hzero',hm,C.receipt_difference n k]
    have ht : Tendsto (fun k ↦ C.reach n k*(M+2*beta) + 12*1201*(2*tolerance)) atTop
        (𝓝 (12*1201*(2*tolerance))) := by
      simpa using ((hproper n).mul_const (M+2*beta)).add_const (12*1201*(2*tolerance))
    have hh := ge_of_tendsto' ht hle
    norm_num [tolerance] at hh
    linarith only [hh,hH,hbeta]

#print axioms no_high_cut
#print axioms fourth_price_bound

end Calendar

end

end Cardozo
