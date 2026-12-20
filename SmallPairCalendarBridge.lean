module

public import QuittingProbabilities
public import PeriodicCalendar
public import SmallPairIntervals

@[expose] public section

/-! Connection of the concrete periodic calendar to the finite backward
interval used in Lemma 10. -/

namespace Cardozo

open scoped BigOperators Classical Topology
open Filter Finset

noncomputable section

namespace Calendar

variable (C : Calendar)

def dateActivity (t : ℕ) : ℝ := ∑ i : Player, C.p t i

def blockActivity (n k : ℕ) : ℝ := ∑ j ∈ range k, C.dateActivity (n+j)

theorem dateActivity_eq (t : ℕ) : C.dateActivity t =
    C.p t 0+C.p t 1+C.p t 2+C.p t 3+C.p t 4 := by
  simp [dateActivity, Fin.sum_univ_five]

theorem dateActivity_nonneg (t : ℕ) : 0 ≤ C.dateActivity t :=
  sum_nonneg fun i _ ↦ (C.unit t i).1

theorem dateActivity_le_five (t : ℕ) : C.dateActivity t ≤ 5 := by
  rw [dateActivity_eq]
  linarith only [(C.unit t 0).2,(C.unit t 1).2,(C.unit t 2).2,(C.unit t 3).2,(C.unit t 4).2]

theorem blockActivity_nonneg (n k : ℕ) : 0 ≤ C.blockActivity n k :=
  sum_nonneg fun j _ ↦ C.dateActivity_nonneg (n+j)

theorem blockActivity_split (n a b : ℕ) : C.blockActivity n (a+b) =
    C.blockActivity n a + C.blockActivity (n+a) b := by
  induction b with
  | zero => simp [blockActivity]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [blockActivity, sum_range_succ]
    change C.blockActivity n (a+b)+C.dateActivity (n+(a+b)) =
      C.blockActivity n a+(C.blockActivity (n+a) b+C.dateActivity (n+a+b))
    rw [ih, Nat.add_assoc]
    ring

theorem blockActivity_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    C.blockActivity n a ≤ C.blockActivity n b := by
  unfold blockActivity
  exact sum_le_sum_of_subset_of_nonneg (range_mono hab)
    fun _ _ _ ↦ C.dateActivity_nonneg _

theorem dateHazard_le_activity (t : ℕ) :
    1-jointSurvival (C.p t) ≤ C.dateActivity t := by
  rw [survival_factor _ 0, opponent_zero, dateActivity_eq]
  have hh := core_union (C.p t) (C.unit t)
  have hs := core_unit (C.p t) (C.unit t)
  have hm := mul_le_mul_of_nonneg_left hs.2 (C.unit t 0).1
  unfold coreHazard at hh
  nlinarith only [hh,hm]

theorem reach_le_one_smallPair (n k : ℕ) : C.reach n k ≤ 1 := by
  exact le_trans (C.reach_le_opposingReach n 0 k) (C.opposingReach_le_one n 0 k)

theorem reach_lower_activity (n k : ℕ) :
    1-C.blockActivity n k ≤ C.reach n k := by
  induction k with
  | zero => simp [reach,blockActivity]
  | succ k ih =>
    have hhaz := C.dateHazard_le_activity (n+k)
    have hmul := mul_le_mul_of_nonneg_left hhaz (C.reach_nonneg n k)
    have hmul' := mul_le_mul_of_nonneg_right (C.reach_le_one_smallPair n k)
      (C.dateActivity_nonneg (n+k))
    unfold blockActivity at ih ⊢
    rw [sum_range_succ,reach]
    nlinarith only [ih,hmul,hmul']

theorem unweighted_block_loss (n k : ℕ) (i : Player)
    (hreach : ∀ j < k, 1/2 ≤ C.reach n j) :
    (∑ j ∈ range k, C.loss (n+j) i) ≤ 2*tolerance := by
  have hh : (1/2:ℝ)*(∑ j ∈ range k, C.loss (n+j) i) ≤
      ∑ j ∈ range k, C.reach n j*C.loss (n+j) i := by
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
      (hreach j (mem_range.mp hj)) (C.loss_nonneg _ _)
  linarith only [hh, C.weighted_loss n k i]

/-- A greedy partition of a finite interval, keeping every proper prefix of
each piece below activity one half, controls the unweighted loss. No bound
on the number of dates is imposed. -/
theorem unweighted_loss (n k : ℕ) (i : Player) :
    (∑ j ∈ range k, C.loss (n+j) i) ≤
      (4*C.blockActivity n k+2)*tolerance := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hsmall : C.blockActivity n k < 1/2
    · have hreach : ∀ j < k, 1/2 ≤ C.reach n j := by
        intro j hj
        have hact := C.blockActivity_mono n hj.le
        linarith only [hact,hsmall,C.reach_lower_activity n j]
      have hb := C.unweighted_block_loss n k i hreach
      have hpos := mul_nonneg (C.blockActivity_nonneg n k) tolerance_pos.le
      nlinarith only [hb,hpos]
    · have hex : ∃ j, 1/2 ≤ C.blockActivity n j := ⟨k,le_of_not_gt hsmall⟩
      let a := Nat.find hex
      have ha := Nat.find_spec hex
      change 1/2 ≤ C.blockActivity n a at ha
      have hak : a ≤ k := Nat.find_min' hex (le_of_not_gt hsmall)
      have haz : 0 < a := by
        by_contra! hn
        have hz : a=0 := by omega
        rw [hz] at ha
        norm_num [blockActivity] at ha
      have hreach : ∀ j < a, 1/2 ≤ C.reach n j := by
        intro j hj
        have hn := Nat.find_min hex hj
        linarith only [lt_of_not_ge hn, C.reach_lower_activity n j]
      have hb := C.unweighted_block_loss n a i hreach
      have htail := ih (k-a) (by omega) (n+a)
      have hka : a + (k-a) = k := by omega
      have hact := C.blockActivity_split n a (k-a)
      rw [hka] at hact
      have hsplit :
          (∑ j ∈ range k, C.loss (n+j) i) =
            (∑ j ∈ range a, C.loss (n+j) i)+∑ j ∈ range (k-a), C.loss (n+a+j) i := by
        calc
          _ = ∑ j ∈ range (a+(k-a)), C.loss (n+j) i := by rw [hka]
          _ = _ := by
            rw [sum_range_add]
            congr 1
            apply sum_congr rfl
            intro j _
            rw [Nat.add_assoc]
      rw [hsplit]
      have hm := mul_le_mul_of_nonneg_right ha tolerance_pos.le
      have hact' := congrArg (fun z : ℝ ↦ z*tolerance) hact
      norm_num [tolerance] at hact' hb htail hm ⊢
      linarith only [hact',hb,htail,hm]

theorem unweighted_loss_small (n k : ℕ) (i : Player) (hact : C.blockActivity n k ≤ 7) :
    (∑ j ∈ range k, max (-C.error (n+j) i) 0) ≤ 60*smallE := by
  have hb := C.unweighted_loss n k i
  simp only [C.loss_eq] at hb
  have hmul := mul_le_mul_of_nonneg_right hact tolerance_pos.le
  norm_num [smallE,highError,tolerance] at *
  linarith only [hb,hmul]

theorem unweighted_abs_small (n k : ℕ) (i : Player)
    (hact : C.blockActivity n k ≤ 7)
    (hgap : ∀ t, quitValue (C.p t) i-waitValue (C.p t) i (C.u (t+1) i)
      ≤ 300*smallE) :
    (∑ j ∈ range k, |C.error (n+j) i|) ≤ 3000*smallE := by
  have hneg := C.unweighted_loss_small n k i hact
  have hrows : ∀ j ∈ range k, |C.error (n+j) i| ≤
      max (-C.error (n+j) i) 0 + 300*smallE*C.dateActivity (n+j) := by
    intro j _
    have hpi : C.p (n+j) i ≤ C.dateActivity (n+j) := by
      unfold dateActivity
      exact single_le_sum (fun l _ ↦ (C.unit (n+j) l).1) (mem_univ i)
    have hh := mul_le_mul_of_nonneg_left (hgap (n+j)) (C.unit (n+j) i).1
    have hmul := mul_le_mul_of_nonneg_left hpi
      (show 0 ≤ 300*smallE by norm_num [smallE,highError])
    have hz := mul_nonneg (by norm_num [smallE,highError] : 0 ≤ 300*smallE)
      (C.dateActivity_nonneg (n+j))
    rw [Calendar.error]
    by_cases hsign : 0 ≤ C.p (n+j) i*(quitValue (C.p (n+j)) i-
      waitValue (C.p (n+j)) i (C.u (n+j+1) i))
    · rw [abs_of_nonneg hsign, max_eq_right (neg_nonpos.mpr hsign)]
      nlinarith only [hh,hmul]
    · rw [abs_of_neg (lt_of_not_ge hsign), max_eq_left (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hsign)))]
      linarith only [hz]
  have hh := sum_le_sum hrows
  simp only [sum_add_distrib, ← mul_sum] at hh
  change _ ≤ (∑ j ∈ range k, max (-C.error (n+j) i) 0) + 300*smallE*C.blockActivity n k at hh
  have hmul := mul_le_mul_of_nonneg_left hact (by norm_num [smallE,highError] : 0 ≤ 300*smallE)
  norm_num [smallE,highError] at hneg hh hmul ⊢
  linarith only [hh,hneg,hmul]

#print axioms unweighted_loss
#print axioms unweighted_abs_small


private theorem period_iter {α : Type} (f : ℕ → α) {period : ℕ}
    (hper : ∀ t, f (t+period) = f t) (a j : ℕ) :
    f (a+j*period) = f a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]

theorem activity_period_iter {period : ℕ} (hp : ∀ t, C.p (t+period) = C.p t)
    (a j k : ℕ) : C.blockActivity (a+j*period) k = C.blockActivity a k := by
  unfold blockActivity
  apply sum_congr rfl
  intro t _
  have hh : a+j*period+t=a+t+j*period := by omega
  rw [hh]
  unfold dateActivity
  rw [period_iter C.p hp (a+t) j]

theorem activity_repeat {period : ℕ} (hp : ∀ t, C.p (t+period) = C.p t)
    (a j : ℕ) : C.blockActivity a (j*period) = j*C.blockActivity a period := by
  induction j with
  | zero => simp [blockActivity]
  | succ j ih =>
    rw [Nat.succ_mul, C.blockActivity_split, C.activity_period_iter hp a j period, ih]
    push_cast
    ring

/-- Every phase of a periodic proper calendar has an equivalent future cut
from which a finite backward segment has activity between two and seven. -/
theorem finite_backward_segment {period : ℕ} (hp0 : 0 < period)
    (hp : ∀ t, C.p (t+period) = C.p t)
    (hproper : ∀ a, Tendsto (C.reach a) atTop (𝓝 0))
    (a : ℕ) :
    ∃ j k : ℕ, k ≤ a+j*period ∧
      2 ≤ C.blockActivity (a+j*period-k) k ∧
      C.blockActivity (a+j*period-k) k ≤ 7 := by
  obtain ⟨l, hl⟩ := Metric.tendsto_atTop.mp (hproper a) (1/2) (by norm_num : (0:ℝ) < 1/2)
  have hs := hl l le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (C.reach_nonneg a l)] at hs
  have ha : 1/2 ≤ C.blockActivity a l := by linarith only [hs, C.reach_lower_activity a l]
  let K := (l+1)*period
  have hlK : l ≤ K := by
    have hh := Nat.mul_le_mul_left (l+1) (Nat.succ_le_of_lt hp0)
    dsimp [K]
    omega
  have hK := ha.trans (C.blockActivity_mono a hlK)
  have hpK : ∀ t, C.p (t+K) = C.p t := fun t ↦ period_iter C.p hp t (l+1)
  let j := 4*(l+1)
  let endCut := a+j*period
  have htotal : 2 ≤ C.blockActivity a (j*period) := by
    change 2 ≤ C.blockActivity a ((4*(l+1))*period)
    rw [Nat.mul_assoc]
    change 2 ≤ C.blockActivity a (4*K)
    rw [C.activity_repeat hpK]
    norm_num
    linarith only [hK]
  have hex : ∃ k, k ≤ endCut ∧ 2 ≤ C.blockActivity (endCut-k) k := by
    refine ⟨j*period, by dsimp [endCut]; omega, ?_⟩
    rw [show endCut-j*period = a by dsimp [endCut]; omega]
    exact htotal
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  change k ≤ endCut ∧ 2 ≤ C.blockActivity (endCut-k) k at hk
  have hkpos : 0 < k := by
    by_contra! hn
    have hz : k=0 := by omega
    rw [hz] at hk
    norm_num [blockActivity] at hk
  have hprev : C.blockActivity (endCut-(k-1)) (k-1) < 2 := by
    have hh := Nat.find_min hex (show k-1<k by omega)
    exact lt_of_not_ge (fun h ↦ hh ⟨by omega,h⟩)
  have hsplit := C.blockActivity_split (endCut-k) 1 (k-1)
  rw [show 1+(k-1)=k by omega, show endCut-k+1=endCut-(k-1) by omega] at hsplit
  have hump : C.blockActivity (endCut-k) 1 = C.dateActivity (endCut-k) := by simp [blockActivity]
  rw [hump] at hsplit
  refine ⟨j,k,hk.1,hk.2,?_⟩
  change C.blockActivity (endCut-k) k ≤ 7
  linarith only [hsplit,hprev,C.dateActivity_le_five (endCut-k)]

/-- Reversal of the order of the dates in a finite block preserves its sum. -/
private theorem backward_sum (endCut k : ℕ) (hk : k ≤ endCut) (f : ℕ → ℝ) :
    (∑ t ∈ Ico 0 k, f (endCut-(t+1))) =
      ∑ j ∈ range k, f (endCut-k+j) := by
  rw [Nat.Ico_zero_eq_range]
  calc
    _ = ∑ j ∈ range k, f (endCut-k+(k-1-j)) := by
      apply sum_congr rfl
      intro j hj
      congr 1
      have h := mem_range.mp hj
      omega
    _ = _ := sum_range_reflect (fun j ↦ f (endCut-k+j)) k

/-- The concrete one-date hypotheses from the preceding sections of the
counterexample proof, sufficient for the local Lemma 10 algebra. -/
theorem smallPair_date (t : ℕ)
    (hH : C.p t 0 < 0.0001)
    (hsurv : 1/300 ≤ coreSurvival (C.p t))
    (hgap : ∀ i, i ≠ 0 → quitValue (C.p t) i - waitValue (C.p t) i (C.u (t+1) i)
      ≤ 300*smallE)
    (hx2 : -0.000102 ≤ C.u (t+1) 2)
    (hx3l : -smallE ≤ C.u (t+1) 3)
    (hy2 : -0.000102 ≤ C.u t 2)
    (hlink : C.u (t+1) 4 ≤ 12*C.u (t+1) 0+2*C.u (t+1) 2+0.0003041)
    (hx3 : C.u (t+1) 3 ≤ 0.002) (hx4 : 0.015/2 ≤ C.u (t+1) 4) :
    SmallPairDateFacts (C.p t) (C.u (t+1)) (C.u t)
      (fun i ↦ waitValue (C.p t) i (C.u (t+1) i)-quitValue (C.p t) i)
      (C.error t) := by
  have h2gap := hgap 2 (by decide)
  have hreg2 := C.wait_gap t 2
  have hxerrlow : -tolerance ≤ C.error t 2 := by
    unfold Calendar.error
    nlinarith only [hreg2]
  have hmul := mul_le_mul_of_nonneg_left h2gap (C.unit t 2).1
  have hmul' := mul_le_mul_of_nonneg_right (C.unit t 2).2
    (show 0 ≤ 300*smallE by norm_num [smallE,highError])
  have hxerrup : C.error t 2 ≤ 300*smallE := by
    unfold Calendar.error
    linarith only [hmul,hmul']
  have habs : |C.error t 2| ≤ 3000*smallE := by
    apply abs_le.mpr
    norm_num [tolerance,smallE,highError] at hxerrlow hxerrup ⊢
    exact ⟨by linarith only [hxerrlow], by linarith only [hxerrup]⟩
  apply small_pair_date_facts
    (w := fun i ↦ waitValue (C.p t) i (C.u (t+1) i))
    (q := fun i ↦ quitValue (C.p t) i)
    (o := coreOpposing (C.p t)) (m := coreHazard (C.p t))
    (C.unit t) hH (coreOpposing_unit _ (C.unit t)) ?_ ?_ ?_ ?_ ?_
    (core_union _ (C.unit t)) hx2 hx3l hy2 hx3 hx4 hlink
    (wait_one _ _) ?_ (wait_three _ _) (wait_four _ _)
    (quit_one _) (quit_three _) (quit_four _) ?_ ?_ (fun _ ↦ rfl)
    (C.error_eq t) ?_ ?_ ?_ habs
  · exact hsurv.trans (core_le_opposing _ (C.unit t) 2 (by decide))
  · linarith only [coreOpposing_union _ (C.unit t) 1 (by decide)]
  · linarith only [coreOpposing_union _ (C.unit t) 2 (by decide)]
  · linarith only [coreOpposing_union _ (C.unit t) 3 (by decide)]
  · linarith only [coreOpposing_union _ (C.unit t) 4 (by decide)]
  · rw [wait_two]
    ring
  · rw [wait_zero,quit_zero]
    unfold coreHazard
    ring
  · rw [wait_two,quit_two]
    ring
  · intro i
    unfold Calendar.error
    ring
  · intro i
    have hh := C.wait_gap t i
    norm_num [tolerance,smallE,highError] at hh ⊢
    exact hh.trans (by norm_num)
  · have hh := hgap 3 (by decide)
    linarith only [hh]

/-- Assemble the finite backward interval and apply the two-coordinate
contradiction to every phase of the concrete periodic calendar. -/
theorem small_pair_of_periodic {period : ℕ} (hp0 : 0 < period)
    (hp : ∀ t, C.p (t+period) = C.p t ∧ C.u (t+period) = C.u t)
    (hproper : ∀ a, Tendsto (C.reach a) atTop (𝓝 0))
    (hH : ∀ t, C.p t 0 < 0.0001)
    (hsurv : ∀ t, 1/300 ≤ coreSurvival (C.p t))
    (hgap : ∀ t i, i ≠ 0 → quitValue (C.p t) i-waitValue (C.p t) i (C.u (t+1) i) ≤ 300*smallE)
    (hx1l : ∀ t, -smallE ≤ C.u t 1)
    (hx3l : ∀ t, -smallE ≤ C.u t 3)
    (hx2l : ∀ t, -0.000102 ≤ C.u t 2)
    (hx2u : ∀ t, C.u t 2 ≤ 1.005)
    (hsmall : ∀ t, C.u t 1 < 0.00003 ∨ C.u t 2 < 0.00003 ∨
      C.u t 3 < 0.00003 ∨ C.u t 4 < 0.00003)
    (hlink : ∀ t, C.u t 4 ≤ 12*C.u t 0+2*C.u t 2+0.0003041) (a : ℕ)
    (hx3 : C.u a 3 ≤ 0.001) : C.u a 4 < 0.015 := by
  by_contra! hx4
  obtain ⟨j,k,hk,hactlo,hacthi⟩ :=
    C.finite_backward_segment hp0 (fun t ↦ (hp t).1) hproper a
  let endCut := a+j*period
  change k ≤ endCut at hk
  have hdate (t : ℕ) (ht : t < k) : endCut-(t+1)+1=endCut-t := by omega
  let d : SmallPairInterval k := {
    p := fun t ↦ C.p (endCut-(t+1))
    x := fun t ↦ C.u (endCut-t)
    adv := fun t i ↦ waitValue (C.p (endCut-(t+1))) i (C.u (endCut-(t+1)+1) i) -
      quitValue (C.p (endCut-(t+1))) i
    err := fun t ↦ C.error (endCut-(t+1))
    pNonneg := fun t _ i ↦ (C.unit _ i).1
    hUpper := fun _ _ ↦ hH _
    x1Lower := fun _ _ ↦ hx1l _
    x3Lower := fun _ _ ↦ hx3l _
    x2Lower := fun _ _ ↦ hx2l _
    x2Upper := fun _ _ ↦ hx2u _
    smallCore := fun _ _ ↦ hsmall _
    mixErr := by
      intro t _ i
      unfold Calendar.error
      ring
    negBudget := by
      intro i
      rw [backward_sum endCut k hk (fun t ↦ max (-C.error t i) 0)]
      exact C.unweighted_loss_small _ k i hacthi
    absBudget := by
      intro i hi
      rw [backward_sum endCut k hk (fun t ↦ |C.error t i|)]
      exact C.unweighted_abs_small _ k i hacthi (fun t ↦ hgap t i hi)
    activityUpper := by
      rw [backward_sum endCut k hk (fun t ↦
        C.p t 0+C.p t 1+C.p t 2+C.p t 3+C.p t 4)]
      simp only [← dateActivity_eq]
      exact hacthi
    activityLower := by
      rw [backward_sum endCut k hk (fun t ↦
        C.p t 0+C.p t 1+C.p t 2+C.p t 3+C.p t 4)]
      simp only [← dateActivity_eq]
      exact hactlo
    dateFacts := by
      intro t ht h3 h4
      have hseq := hdate t ht
      have hseq' : endCut-(t+1)+1=endCut-t := hseq
      simpa only [hseq'] using C.smallPair_date (endCut-(t+1)) (hH _) (hsurv _)
        (fun i hi ↦ hgap _ i hi) (hx2l _) (hx3l _) (hx2l _) (hlink _)
        (by simpa only [hseq'] using h3) (by simpa only [hseq'] using h4)
  }
  have hperU : C.u endCut = C.u a := period_iter C.u (fun t ↦ (hp t).2) a j
  exact d.contradiction (by change C.u (endCut-0) 3 ≤ _; simpa [hperU] using hx3)
    (by change _ ≤ C.u (endCut-0) 4; simpa [hperU] using hx4)

#print axioms finite_backward_segment
#print axioms small_pair_of_periodic
end Calendar
end
end Cardozo
