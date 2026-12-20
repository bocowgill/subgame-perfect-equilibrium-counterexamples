module

public import CardozoExitLaw
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The marked-interval estimates in Appendix C.7 of Cardozo's five-player
counterexample, with the parameters specialized to the displayed table. -/

namespace Cardozo

open scoped BigOperators Classical
open Finset

noncomputable section

/-- The three summed inequalities in the shortened marked interval
imply the bound on player three's participation. The scale is the reach
of the initial date, so this can also be used inside a longer interval. -/
theorem marked_linear_bound {r0 r2 r3 r4 B w : ℝ}
    (h0 : 0 ≤ r0) (h4 : 0 ≤ r4) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (h30 : 0.999 * r3 ≤ 0.35 * 0.015 * w + B + 0.25 * r4 + 1.01 * r0)
    (h31 : 3.99 * r4 + 20 * r0 ≤ 0.07 * 0.015 * w + r2)
    (h32 : 0.999 * r2 ≤ 1.01 * 0.015 * w + 1.01 * r4 + 4 * r3 + 2 * r0) :
    r3 ≤ 0.7 * 0.015 * w + 1.6 * B := by
  have hc : 2.97 * r4 + 17.9 * r0 ≤ 1.08 * 0.015 * w + 4 * r3 := by
    linarith only [h31, h32, h0, h4, hw]
  linarith only [hc, h30, h0, h4, hB, hw]

/-- Data of one chronological calendar. Reaches refer to one fixed start;
the label at date `t` includes date `t`. The first-player payoff bound
is the result of telescoping the one-date receipt bound by six. -/
structure MarkedFlow where
  p : ℕ → Player → ℝ
  u : ℕ → Player → ℝ
  w : ℕ → ℝ
  pNonneg : ∀ t i, 0 ≤ p t i
  wNonneg : ∀ t, 0 ≤ w t
  wStart : w 0 = 1
  wMono : ∀ a b, a ≤ b → w b ≤ w a
  receiptOne : ∀ a b, a ≤ b →
    w a * u a 1 ≤ 6 * (w a - w b) + w b * u b 1
  markOne : ∀ t, u t 3 ≤ 0.001 → 1.88 < u t 1
  markThree : ∀ t, u t 3 ≤ 0.001 → p t 3 ≤ 0.3 * 0.015

namespace MarkedFlow

variable (d : MarkedFlow)

def R (a b : ℕ) (i : Player) : ℝ := ∑ t ∈ Ico a b, d.w t * d.p t i

def B (a b : ℕ) : ℝ :=
  ∑ t ∈ Ico a b, if d.u t 3 ≤ 0.001 then 0 else d.w t * d.p t 3

theorem R_nonneg (a b : ℕ) (i : Player) : 0 ≤ d.R a b i := by
  exact sum_nonneg (fun t _ ↦ mul_nonneg (d.wNonneg t) (d.pNonneg t i))

theorem B_nonneg (a b : ℕ) : 0 ≤ d.B a b := by
  exact sum_nonneg (fun t _ ↦ by split <;> simp [mul_nonneg (d.wNonneg t) (d.pNonneg t 3)])

theorem R_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : Player) :
    d.R a c i = d.R a b i + d.R b c i := by
  unfold R
  rw [sum_Ico_consecutive _ hab hbc]

theorem B_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    d.B a c = d.B a b + d.B b c := by
  unfold B
  rw [sum_Ico_consecutive _ hab hbc]

theorem R_succ (a : ℕ) (i : Player) : d.R a (a+1) i = d.w a * d.p a i := by
  simp [R]

theorem B_succ (a : ℕ) : d.B a (a+1) =
    if d.u a 3 ≤ 0.001 then 0 else d.w a * d.p a 3 := by
  simp [B]

theorem unmarked (a b : ℕ) (hm : ∀ t ∈ Ico a b, ¬d.u t 3 ≤ 0.001) :
    d.R a b 3 = d.B a b := by
  unfold R B
  apply sum_congr rfl
  intro t ht
  rw [ite_eq_right (hm t ht)]

/-- The fall of player one's continuation payoff between groups consumes
at least 31 percent of the reach at the first mark of the earlier group. -/
theorem contraction {a b : ℕ} (hab : a ≤ b) (ha : d.u a 3 ≤ 0.001)
    (hb : d.u b 1 < 0.01) : d.w b ≤ 0.69 * d.w a := by
  have h1 := mul_le_mul_of_nonneg_left (d.markOne a ha).le (d.wNonneg a)
  have h2 := mul_le_mul_of_nonneg_left hb.le (d.wNonneg b)
  have h3 := d.receiptOne a b hab
  linarith only [h1, h2, h3, d.wNonneg a]

/-- The linear inequalities (30)--(32), or the final high-payoff subblock
bound in the alternative case, on a shortened interval from mark a up to
but excluding mark b. -/
def ShortenedTest (a b : ℕ) : Prop :=
  d.R a b 3 ≤ 0.26 * 0.015 * d.w a + d.B a b ∨
    (0.999 * d.R a b 3 ≤ 0.35 * 0.015 * d.w a + d.B a b +
      0.25 * d.R a b 4 + 1.01 * d.R a b 0 ∧
     3.99 * d.R a b 4 + 20 * d.R a b 0 ≤ 0.07 * 0.015 * d.w a + d.R a b 2 ∧
     0.999 * d.R a b 2 ≤ 1.01 * 0.015 * d.w a +
       1.01 * d.R a b 4 + 4 * d.R a b 3 + 2 * d.R a b 0)

/-- Lemma 11, from the two alternatives for the shortened interval. -/
theorem marked_block {a b : ℕ} (hab : a ≤ b) (hb : d.u b 3 ≤ 0.001)
    (h : d.ShortenedTest a b) :
    d.R a (b+1) 3 ≤ 0.015 * d.w a + 1.6 * d.B a (b+1) := by
  have hshort : d.R a b 3 ≤ 0.7 * 0.015 * d.w a + 1.6 * d.B a b := by
    rcases h with h | ⟨h30,h31,h32⟩
    · linarith only [h, d.B_nonneg a b, d.wNonneg a]
    · exact marked_linear_bound (d.R_nonneg a b 0) (d.R_nonneg a b 4)
        (d.B_nonneg a b) (d.wNonneg a) h30 h31 h32
  have htail := mul_le_mul_of_nonneg_left (d.markThree b hb) (d.wNonneg b)
  have hw := mul_le_mul_of_nonneg_left (d.wMono a b hab)
    (show (0 : ℝ) ≤ 0.3 * 0.015 by norm_num)
  rw [d.R_split hab (Nat.le_succ b), d.R_succ, d.B_split hab (Nat.le_succ b),
    d.B_succ, ite_eq_left hb]
  linarith only [hshort, htail, hw]

/-- From a marked date a, find the first low value for player one, or
use the final cut b if there is none. -/
private theorem find_cut {a b : ℕ} (hab : a < b) (ha : d.u a 3 ≤ 0.001) :
    ∃ c, a < c ∧ c ≤ b ∧ (∀ t ∈ Ico a c, 0.01 ≤ d.u t 1) ∧
      (c = b ∨ d.u c 1 < 0.01) := by
  let low := (Ico a b).filter (fun t ↦ d.u t 1 < 0.01)
  by_cases hn : low.Nonempty
  · let c := low.min' hn
    have hc := mem_filter.mp (low.min'_mem hn)
    have hc' := mem_Ico.mp hc.1
    have hca : a < c := by
      by_contra! h
      have heq : c = a := Nat.le_antisymm h hc'.1
      have hmark := d.markOne a ha
      have hlow : d.u c 1 < 0.01 := hc.2
      rw [heq] at hlow
      linarith only [hmark, hlow]
    refine ⟨c, hca, hc'.2.le, ?_, Or.inr hc.2⟩
    intro t ht
    by_contra! h
    have htc := mem_Ico.mp ht
    have hmem : t ∈ low := mem_filter.mpr
      ⟨mem_Ico.mpr ⟨htc.1, htc.2.trans hc'.2⟩, h⟩
    have hh := low.min'_le t hmem
    exact (not_le_of_gt htc.2) hh
  · refine ⟨b, hab, le_rfl, ?_, Or.inl rfl⟩
    intro t ht
    by_contra! h
    exact hn ⟨t, mem_filter.mpr ⟨ht,h⟩⟩

/-- Find the last mark in a nonempty half-open interval starting at a mark. -/
private theorem last_mark {a b : ℕ} (hab : a < b) (ha : d.u a 3 ≤ 0.001) :
    ∃ t, a ≤ t ∧ t < b ∧ d.u t 3 ≤ 0.001 ∧
      (∀ s ∈ Ico (t+1) b, ¬d.u s 3 ≤ 0.001) := by
  let marks := (Ico a b).filter (fun t ↦ d.u t 3 ≤ 0.001)
  have hn : marks.Nonempty := ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,hab⟩,ha⟩⟩
  let t := marks.max' hn
  have ht := mem_filter.mp (marks.max'_mem hn)
  have ht' := mem_Ico.mp ht.1
  refine ⟨t, ht'.1, ht'.2, ht.2, ?_⟩
  intro s hs h
  have hsi := mem_Ico.mp hs
  have hmem : s ∈ marks := mem_filter.mpr
    ⟨mem_Ico.mpr ⟨ht'.1.trans (Nat.le_of_succ_le hsi.1),hsi.2⟩,h⟩
  have hst := marks.le_max' s hmem
  exact (not_le_of_gt (Nat.lt_of_succ_le hsi.1)) hst

/-- Greedy covering by marked groups (Lemma 12).
The bound 0.05 is a credit on the current reach. Spending 0.015 at a
group leaves a credit 0.05 times the reduced reach of the next group. -/
theorem cover (hblock : ∀ a b, a ≤ b → d.u a 3 ≤ 0.001 → d.u b 3 ≤ 0.001 →
    (∀ t ∈ Ico a (b+1), 0.01 ≤ d.u t 1) → d.ShortenedTest a b)
    (a b : ℕ) (hab : a ≤ b) : d.R a b 3 ≤ 0.05 * d.w a + 1.6 * d.B a b := by
  by_cases hEq : a = b
  · subst b
    simp [R, B, mul_nonneg (show (0 : ℝ) ≤ 0.05 by norm_num) (d.wNonneg a)]
  have ha : a < b := lt_of_le_of_ne hab hEq
  by_cases hm : d.u a 3 ≤ 0.001
  · obtain ⟨c, hac, hcb, hhigh, hcut⟩ := d.find_cut ha hm
    obtain ⟨t, hat, htc, hmark, hnone⟩ := d.last_mark hac hm
    have ht1 : t+1 ≤ c := Nat.succ_le_iff.mpr htc
    have hb1 := d.marked_block hat hmark (hblock a t hat hm hmark
      (fun j hj ↦ hhigh j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1,
        (mem_Ico.mp hj).2.trans_le ht1⟩)))
    have hgap := d.unmarked (t+1) c hnone
    have hbc := d.B_split (Nat.le_of_lt (Nat.lt_succ_of_le hat)) ht1
    have hrc := d.R_split (Nat.le_of_lt (Nat.lt_succ_of_le hat)) ht1 3
    have hgroup : d.R a c 3 ≤ 0.015 * d.w a + 1.6 * d.B a c := by
      linarith only [hb1, hgap, hbc, hrc, d.B_nonneg (t+1) c]
    rcases hcut with heq | hlow
    · rw [heq] at hgroup
      linarith only [hgroup, d.wNonneg a]
    · have hi := cover hblock c b hcb
      have hc := d.contraction hac.le hm hlow
      have hrs := d.R_split hac.le hcb 3
      have hbs := d.B_split hac.le hcb
      linarith only [hgroup, hi, hc, hrs, hbs, d.wNonneg a]
  · have has : a+1 ≤ b := Nat.succ_le_iff.mpr ha
    have hi := cover hblock (a+1) b has
    have hrs := d.R_split (Nat.le_succ a) has 3
    have hbs := d.B_split (Nat.le_succ a) has
    rw [d.R_succ] at hrs
    rw [d.B_succ, ite_eq_right hm] at hbs
    have hp := mul_nonneg (d.wNonneg a) (d.pNonneg a 3)
    linarith only [hi, hrs, hbs, hp, d.wMono a (a+1) (Nat.le_succ a)]
termination_by b-a
decreasing_by all_goals omega

/-- Lemma 12 on each finite prefix, from the independently established
shortened-test bounds and the upper bound on unmarked participation. -/
theorem participation_bound (b : ℕ)
    (hblock : ∀ a b, a ≤ b → d.u a 3 ≤ 0.001 → d.u b 3 ≤ 0.001 →
      (∀ t ∈ Ico a (b+1), 0.01 ≤ d.u t 1) → d.ShortenedTest a b)
    (hB : d.B 0 b ≤ 0.0102) : d.R 0 b 3 < 0.07 := by
  have h := d.cover hblock 0 b (Nat.zero_le b)
  linarith only [h, hB, d.wStart]

#print axioms marked_linear_bound
#print axioms marked_block
#print axioms cover
#print axioms participation_bound

end MarkedFlow

namespace Calendar

variable (C : Calendar)

private theorem prize_one_le (a : State) : prize a 1 ≤ 6 := by
  by_cases hl : a = live
  · norm_num [prize, prizeQ, hl]
  · cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      cases h3 : a 3 <;> cases h4 : a 4 <;>
      norm_num [prize, prizeQ, bits, hl,h0,h1,h2,h3,h4]

private theorem reach_le_one (n k : ℕ) : C.reach n k ≤ 1 := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [reach]
    exact (mul_le_of_le_one_right (C.reach_nonneg n k)
      (survival_unit _ (C.unit (n+k))).2).trans ih

theorem reach_mono' (n a b : ℕ) (hab : a ≤ b) :
    C.reach n b ≤ C.reach n a := by
  have h := C.reach_split n a (b-a)
  rw [Nat.add_sub_of_le hab] at h
  rw [h]
  exact mul_le_of_le_one_right (C.reach_nonneg n a) (C.reach_le_one (n+a) (b-a))

private theorem receipt_one_step (t : ℕ) :
    C.u t 1 ≤ jointSurvival (C.p t) * C.u (t+1) 1 +
      6 * (1 - jointSurvival (C.p t)) := by
  rw [C.honest t 1, oneDate_exit]
  apply add_le_add_right
  rw [← exitWeight_sum (C.p t), mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_comm (6 : ℝ)]
  exact mul_le_mul_of_nonneg_left (prize_one_le a) (exitWeight_nonneg _ (C.unit t) a)

private theorem receipt_one_interval (n k : ℕ) :
    C.u n 1 ≤ C.reach n k * C.u (n+k) 1 + 6 * (1 - C.reach n k) := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    have hs := mul_le_mul_of_nonneg_left (C.receipt_one_step (n+k)) (C.reach_nonneg n k)
    rw [reach, show n + (k+1) = n+k+1 by omega]
    linarith only [ih, hs]

/-- The chronological marked-flow data obtained from the actual calendar
at an arbitrary initial date. Only the two estimates at a marked cut
are supplied by the preceding analytic bounds. -/
def markedFlow (n : ℕ)
    (hm1 : ∀ t, C.u t 3 ≤ 0.001 → 1.88 < C.u t 1)
    (hm3 : ∀ t, C.u t 3 ≤ 0.001 → C.p t 3 ≤ 0.3 * 0.015) : MarkedFlow where
  p t := C.p (n+t)
  u t := C.u (n+t)
  w t := C.reach n t
  pNonneg t i := (C.unit (n+t) i).1
  wNonneg := C.reach_nonneg n
  wStart := rfl
  wMono a b := C.reach_mono' n a b
  receiptOne a b hab := by
    have h1 := mul_le_mul_of_nonneg_left (C.receipt_one_interval (n+a) (b-a)) (C.reach_nonneg n a)
    have h2 := C.reach_split n a (b-a)
    rw [Nat.add_sub_of_le hab] at h2
    have heq : n+a+(b-a) = n+b := by omega
    rw [heq] at h1
    rw [h2]
    linarith only [h1]
  markOne t := hm1 (n+t)
  markThree t := hm3 (n+t)

theorem markedFlow_R (n k : ℕ) (i : Player) (h1 h3) :
    (C.markedFlow n h1 h3).R 0 k i =
      ∑ t ∈ range k, C.reach n t * C.p (n+t) i := by
  simp [markedFlow, MarkedFlow.R, Nat.Ico_zero_eq_range]

/-- Any weighted positive difference between an honest value and the
immediate quit value is paid by the accumulated loss. -/
theorem paid_value_gap (t : ℕ) (i : Player) :
    C.p t i * (C.u t i - quitValue (C.p t) i) ≤ C.loss t i := by
  have hm := C.error_eq t i
  unfold error at hm
  unfold loss
  let p := C.p t i
  let Q := quitValue (C.p t) i
  let W := waitValue (C.p t) i (C.u (t+1) i)
  change C.u t i = W + p * (Q - W) at hm
  change p * (C.u t i - Q) ≤ p * max (W-Q) 0
  have hp : 0 ≤ p := (C.unit t i).1
  have hp1 : p ≤ 1 := (C.unit t i).2
  have hle : C.u t i - Q ≤ max (W-Q) 0 := by
    by_cases h : Q ≤ W
    · have hh := mul_nonneg hp (sub_nonneg.mpr h)
      linarith only [hm, hh, le_max_left (W-Q) 0]
    · have hh := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr (le_of_not_ge h))
      linarith only [hm, hh, le_max_right (W-Q) 0]
  exact mul_le_mul_of_nonneg_left hle hp

private theorem marked_joint_core (p : ProbVector) :
    jointSurvival p = (1 - p 0) * coreSurvival p := by
  simp [jointSurvival, weight, live, coreSurvival, Fin.prod_univ_five]
  ring

private theorem marked_core_unit (t : ℕ) :
    0 ≤ coreSurvival (C.p t) ∧ coreSurvival (C.p t) ≤ 1 := by
  unfold coreSurvival
  have hbound (i : Player) : 0 ≤ 1-C.p t i ∧ 1-C.p t i ≤ 1 := by
    constructor <;> linarith only [(C.unit t i).1, (C.unit t i).2]
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (hbound 1).1 (hbound 2).1) (hbound 3).1) (hbound 4).1, ?_⟩
  exact mul_le_unit
    (mul_le_unit (mul_le_unit (hbound 1).2 (hbound 2).1 (hbound 2).2) (hbound 3).1 (hbound 3).2)
    (hbound 4).1 (hbound 4).2

private def zeroFlow (t : ℕ) : ℝ :=
  (1 + C.p t 0 / 100) * (1-coreSurvival (C.p t)) -
    1000000 * C.p t 3 * C.p t 4

private theorem zeroFlow_eq (t : ℕ) :
    C.u t 0 = jointSurvival (C.p t) * C.u (t+1) 0 + C.zeroFlow t := by
  rw [C.honest t 0, oneDate_mix, wait_zero, quit_zero, marked_joint_core]
  unfold zeroFlow
  ring

/-- The actual collision-loss budget on every finite prefix. The two
endpoint bounds are established by Lemma 8 and by the terminal prize
upper bound. -/
theorem collision_prefix (n k : ℕ)
    (hl : -1200 * (2*tolerance) ≤ C.u n 0)
    (hu : C.u (n+k) 0 ≤ 1.01) :
    1000000 * (∑ t ∈ range k, C.reach n t * (C.p (n+t) 3 * C.p (n+t) 4))
      ≤ 1.01 + 1200 * (2*tolerance) := by
  have htel := C.telescope (fun t ↦ C.u t 0) C.zeroFlow C.zeroFlow_eq n k
  have hs : (∑ t ∈ range k, (C.reach n t * C.zeroFlow (n+t) +
      1000000 * (C.reach n t * (C.p (n+t) 3 * C.p (n+t) 4)))) ≤
      ∑ t ∈ range k, 1.01 * (C.reach n t * (1 - jointSurvival (C.p (n+t)))) := by
    apply sum_le_sum
    intro t _
    let s := n+t
    have hm := C.marked_core_unit s
    have hm' : 0 ≤ 1-coreSurvival (C.p s) := sub_nonneg.mpr hm.2
    have hmj : 1-coreSurvival (C.p s) ≤ 1-jointSurvival (C.p s) := by
      rw [marked_joint_core]
      nlinarith only [mul_nonneg (C.unit s 0).1 hm.1]
    have hp : 1+C.p s 0 / 100 ≤ 1.01 := by linarith only [(C.unit s 0).2]
    have hpre : (1+C.p s 0/100) * (1-coreSurvival (C.p s)) ≤
        1.01 * (1-jointSurvival (C.p s)) :=
      (mul_le_mul_of_nonneg_right hp hm').trans (mul_le_mul_of_nonneg_left hmj (by norm_num))
    have hh := mul_le_mul_of_nonneg_left hpre (C.reach_nonneg n t)
    unfold zeroFlow
    linarith only [hh]
  simp only [sum_add_distrib, ← mul_sum] at hs
  have htail := mul_le_mul_of_nonneg_left hu (C.reach_nonneg n k)
  have hmass := C.first_exit_mass n k
  linarith only [hl, htel, hs, htail, hmass]

/-- On unmarked dates with small fourth hazard the paid loss bounds the
third hazard. On the remaining dates we charge the collision loss. -/
theorem unmarked_date (t : ℕ) (hh : C.p t 0 < 0.0001) :
    (if C.u t 3 ≤ 0.001 then 0 else C.p t 3) ≤
      10000 * (C.loss t 3 + C.p t 3 * C.p t 4) := by
  have hnon := C.loss_nonneg t 3
  have hprod := mul_nonneg (C.unit t 3).1 (C.unit t 4).1
  by_cases hm : C.u t 3 ≤ 0.001
  · rw [ite_eq_left hm]
    linarith only [hnon,hprod]
  rw [ite_eq_right hm]
  by_cases hp : 0.0001 ≤ C.p t 4
  · have hb := mul_le_mul_of_nonneg_left hp (C.unit t 3).1
    linarith only [hb, hnon]
  · have hq : quitValue (C.p t) 3 ≤ 0.0009 := by
      rw [quit_three]
      have h0 := mul_nonneg (C.unit t 0).1 (C.unit t 4).1
      linarith only [h0, hh, lt_of_not_ge hp]
    have hg : 0.0001 ≤ C.u t 3 - quitValue (C.p t) 3 := by linarith only [hq, lt_of_not_ge hm]
    have hpaid := (mul_le_mul_of_nonneg_left hg (C.unit t 3).1).trans (C.paid_value_gap t 3)
    linarith only [hpaid,hprod]

/-- The upper bound on unmarked participation in Lemma 11, in the actual
calendar on an arbitrary finite interval. -/
theorem unmarked_prefix (n k : ℕ)
    (hh : ∀ t, C.p t 0 < 0.0001)
    (hl : -1200 * (2*tolerance) ≤ C.u n 0)
    (hu : C.u (n+k) 0 ≤ 1.01) (h1 h3) :
    (C.markedFlow n h1 h3).B 0 k ≤ 0.0102 := by
  simp only [markedFlow, MarkedFlow.B, Nat.Ico_zero_eq_range]
  have hs : (∑ t ∈ range k, if C.u (n+t) 3 ≤ 0.001 then 0 else
      C.reach n t * C.p (n+t) 3) ≤
      ∑ t ∈ range k, 10000 * (C.reach n t * C.loss (n+t) 3 +
        C.reach n t * (C.p (n+t) 3 * C.p (n+t) 4)) := by
    apply sum_le_sum
    intro t _
    have ht := mul_le_mul_of_nonneg_left (C.unmarked_date (n+t) (hh (n+t))) (C.reach_nonneg n t)
    by_cases hm : C.u (n+t) 3 ≤ 0.001 <;> simp only [hm, ite_true, ite_false] at ht ⊢ <;>
      linarith only [ht]
  simp only [← mul_sum, sum_add_distrib] at hs
  have hcol := C.collision_prefix n k hl hu
  have hloss := C.weighted_loss n k 3
  norm_num [tolerance] at hcol hloss
  linarith only [hs,hcol,hloss]

/-- Estimates already proved on earlier stages of the obstruction.
The properness hypothesis is for all chronological suffixes. -/
structure MarkBounds (C : Calendar) : Prop where
  hUpper : ∀ t, C.p t 0 < 0.0001
  safe : ∀ t, 1/300 ≤ coreSurvival (C.p t)
  low0 : ∀ t, -1200 * (2*tolerance) ≤ C.u t 0
  upper0 : ∀ t, C.u t 0 ≤ 1.01
  low1 : ∀ t, -(2*tolerance) ≤ C.u t 1
  low2 : ∀ t, -0.000102 ≤ C.u t 2
  low3 : ∀ t, -(2*tolerance) ≤ C.u t 3
  low4 : ∀ t, -(2*tolerance) ≤ C.u t 4
  proper : ∀ n, Filter.Tendsto (C.reach n) Filter.atTop (nhds 0)
  smallPair : ∀ t, C.u t 3 ≤ 0.001 → C.u t 4 < 0.015

private theorem marked_factor (p : ProbVector) (i : Player) (hi : i ≠ 0) :
    (1 - p i) * coreOpposing p i = coreSurvival p := by
  fin_cases i
  · contradiction
  all_goals
    simp [coreOpposing, coreSurvival, Function.update, Fin.ext_iff]
    ring

private theorem marked_opposing_unit (t : ℕ) (i : Player) :
    0 ≤ coreOpposing (C.p t) i ∧ coreOpposing (C.p t) i ≤ 1 := by
  have hb (j : Player) : 0 ≤ 1 - Function.update (C.p t) i 0 j ∧
      1 - Function.update (C.p t) i 0 j ≤ 1 := by
    by_cases h : j = i
    · simp [h]
    · simp only [Function.update_of_ne h]
      constructor <;> linarith only [(C.unit t j).1,(C.unit t j).2]
  unfold coreOpposing coreSurvival
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (hb 1).1 (hb 2).1) (hb 3).1) (hb 4).1,
    mul_le_unit (mul_le_unit (mul_le_unit (hb 1).2 (hb 2).1 (hb 2).2) (hb 3).1 (hb 3).2)
      (hb 4).1 (hb 4).2⟩

private theorem marked_safe_opposing (H : MarkBounds C) (t : ℕ) {i : Player} (hi : i ≠ 0) :
    1/300 ≤ coreOpposing (C.p t) i := by
  have hh := mul_le_of_le_one_left (C.marked_opposing_unit t i).1
    (sub_le_self (1 : ℝ) (C.unit t i).1)
  rw [marked_factor _ _ hi] at hh
  exact (H.safe t).trans hh

private theorem marked_safe_player (H : MarkBounds C) (t : ℕ) {i : Player} (hi : i ≠ 0) :
    1/300 ≤ 1 - C.p t i := by
  have hh := mul_le_of_le_one_right (sub_nonneg.mpr (C.unit t i).2) (C.marked_opposing_unit t i).2
  rw [marked_factor _ _ hi] at hh
  exact (H.safe t).trans hh

/-- The upper signed error bound at a core player. -/
theorem core_error_upper (H : MarkBounds C) (t : ℕ) {i : Player} (hi : i ≠ 0) :
    C.error t i ≤ 300 * (2*tolerance) * C.p t i := by
  let adv := quitValue (C.p t) i - waitValue (C.p t) i (C.u (t+1) i)
  have hgap := C.quit_gap t i
  change (1 - C.p t i) * adv ≤ tolerance at hgap
  have hp := C.marked_safe_player H t hi
  have hadv : adv ≤ 300 * (2*tolerance) := by
    by_contra! h
    have hmul := mul_lt_mul_of_pos_left h (lt_of_lt_of_le (by norm_num) hp)
    have hmul' := mul_le_mul_of_nonneg_right hp (show 0 ≤ 300 * (2*tolerance) by norm_num [tolerance])
    norm_num [tolerance] at hgap hmul hmul'
    linarith only [hgap,hmul,hmul']
  unfold error
  change C.p t i * adv ≤ 300 * (2*tolerance) * C.p t i
  rw [mul_comm (C.p t i) adv]
  exact mul_le_mul_of_nonneg_right hadv (C.unit t i).1

private theorem error_lower (t : ℕ) (i : Player) : -C.loss t i ≤ C.error t i := by
  rw [C.loss_eq]
  linarith only [le_max_left (-C.error t i) 0]

/-- A finite sum of signed local terms at core player i is at most
300 ε and at least −ε. -/
theorem weighted_error_bounds (H : MarkBounds C) (n k : ℕ)
    (i : Player) (hi : i ≠ 0) :
    -(2*tolerance) ≤ ∑ t ∈ range k, C.reach n t * C.error (n+t) i ∧
      (∑ t ∈ range k, C.reach n t * C.error (n+t) i) ≤ 300 * (2*tolerance) := by
  have hloss := C.weighted_loss n k i
  have hp := C.participation_le n k i
  constructor
  · have hl : (∑ t ∈ range k, -(C.reach n t * C.loss (n+t) i)) ≤
        ∑ t ∈ range k, C.reach n t * C.error (n+t) i := by
      apply sum_le_sum
      intro t _
      have hh := mul_le_mul_of_nonneg_left (C.error_lower (n+t) i) (C.reach_nonneg n t)
      linarith only [hh]
    rw [sum_neg_distrib] at hl
    linarith only [hl,hloss,tolerance_pos]
  · have hu : (∑ t ∈ range k, C.reach n t * C.error (n+t) i) ≤
        ∑ t ∈ range k, 300 * (2*tolerance) * (C.reach n t * C.p (n+t) i) := by
      apply sum_le_sum
      intro t _
      have hh := mul_le_mul_of_nonneg_left (C.core_error_upper H (n+t) hi) (C.reach_nonneg n t)
      linarith only [hh]
    rw [← mul_sum] at hu
    exact hu.trans (mul_le_of_le_one_right (by norm_num [tolerance]) hp)

private def markedCoeff (t : ℕ) (i : Player) : ℝ :=
  (1-C.p t 0) * coreOpposing (C.p t) i

private theorem markedCoeff_unit (t : ℕ) (i : Player) :
    0 ≤ C.markedCoeff t i ∧ C.markedCoeff t i ≤ 1 := by
  unfold markedCoeff
  have ho := C.marked_opposing_unit t i
  exact ⟨mul_nonneg (sub_nonneg.mpr (C.unit t 0).2) ho.1,
    mul_le_unit (sub_le_self _ (C.unit t 0).1) ho.1 ho.2⟩

private theorem coeff_surv (t : ℕ) (i : Player) (hi : i ≠ 0) :
    jointSurvival (C.p t) + C.markedCoeff t i * C.p t i = C.markedCoeff t i := by
  rw [marked_joint_core, ← marked_factor _ i hi]
  unfold markedCoeff
  ring

private theorem markrow1 (t : ℕ) :
    C.u t 1 = jointSurvival (C.p t) * C.u (t+1) 1 +
      (1-C.p t 0) * (4*C.p t 2+2*C.p t 3-C.p t 4) + 2*C.p t 0 +
      C.markedCoeff t 1 * C.p t 1 * C.u (t+1) 1 + C.error t 1 := by
  conv_lhs => rw [C.error_eq t 1, wait_one]
  rw [marked_joint_core, ← marked_factor _ 1 (by decide)]
  unfold markedCoeff
  ring

private theorem markrow2 (t : ℕ) :
    C.u t 2 = jointSurvival (C.p t) * C.u (t+1) 2 +
      (1-C.p t 0) * ((C.p t 1+C.p t 4)/4-C.p t 3) +
      C.p t 0 * (1+coreOpposing (C.p t) 2/200) +
      C.markedCoeff t 2 * C.p t 2 * C.u (t+1) 2 + C.error t 2 := by
  conv_lhs => rw [C.error_eq t 2, wait_two]
  rw [marked_joint_core, ← marked_factor _ 2 (by decide)]
  unfold markedCoeff
  ring

private theorem markrow3 (t : ℕ) :
    C.u t 3 = jointSurvival (C.p t) * C.u (t+1) 3 +
      (1-C.p t 0) * (-C.p t 1-C.p t 2+4*C.p t 4) + 20*C.p t 0 +
      C.markedCoeff t 3 * C.p t 3 * C.u (t+1) 3 + C.error t 3 := by
  conv_lhs => rw [C.error_eq t 3, wait_three]
  rw [marked_joint_core, ← marked_factor _ 3 (by decide)]
  unfold markedCoeff
  ring

private theorem markrow4 (t : ℕ) :
    C.u t 4 = jointSurvival (C.p t) * C.u (t+1) 4 +
      (1-C.p t 0) * (2*C.p t 1-C.p t 2+4*C.p t 3) + 2*C.p t 0 +
      C.markedCoeff t 4 * C.p t 4 * C.u (t+1) 4 + C.error t 4 := by
  conv_lhs => rw [C.error_eq t 4, wait_four]
  rw [marked_joint_core, ← marked_factor _ 4 (by decide)]
  unfold markedCoeff
  ring

private theorem core_hazard_union (t : ℕ) :
    1-coreSurvival (C.p t) ≤ C.p t 1 + C.p t 2 + C.p t 3 + C.p t 4 := by
  have hb (i : Player) : 0 ≤ 1-C.p t i ∧ 1-C.p t i ≤ 1 := by
    constructor <;> linarith only [(C.unit t i).1,(C.unit t i).2]
  have h1 := mul_le_of_le_one_left (C.unit t 2).1 (hb 1).2
  have h12 := mul_le_unit (hb 1).2 (hb 2).1 (hb 2).2
  have h2 := mul_le_of_le_one_left (C.unit t 3).1 h12
  have h123 := mul_le_unit h12 (hb 3).1 (hb 3).2
  have h3 := mul_le_of_le_one_left (C.unit t 4).1 h123
  unfold coreSurvival
  linarith only [h1,h2,h3]

/-- Exact telescoping of an arbitrary price along a chronological interval. -/
private theorem weighted_drift (x : ℕ → ℝ) (n k : ℕ) :
    (∑ j ∈ range k, C.reach n j *
      (x (n+j) - jointSurvival (C.p (n+j)) * x (n+j+1))) =
      x n - C.reach n k * x (n+k) := by
  have h := C.telescope x (fun t ↦ x t - jointSurvival (C.p t) * x (t+1))
    (fun t ↦ by ring) n k
  linarith only [h]

private theorem term_lower (t : ℕ) (i : Player) (b : ℝ) (hb : 0 ≤ b)
    (hl : -b ≤ C.u (t+1) i) :
    -b * C.p t i ≤ C.markedCoeff t i * C.p t i * C.u (t+1) i := by
  have h1 := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (C.markedCoeff_unit t i).1 (C.unit t i).1)
  have h2 := mul_le_mul_of_nonneg_right (C.markedCoeff_unit t i).2 hb
  have h3 := mul_le_mul_of_nonneg_right h2 (C.unit t i).1
  linarith only [h1,h3]

private theorem term_upper (t : ℕ) (i : Player) :
    C.markedCoeff t i * C.p t i * C.u (t+1) i ≤
      C.p t i * max (C.u (t+1) i) 0 := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (C.u (t+1) i) 0)
    (mul_nonneg (C.markedCoeff_unit t i).1 (C.unit t i).1)
  have h2 := mul_le_mul_of_nonneg_right (C.markedCoeff_unit t i).2 (C.unit t i).1
  have h3 := mul_le_mul_of_nonneg_right h2 (le_max_right (C.u (t+1) i) 0)
  exact h1.trans (by simpa only [one_mul] using h3)

def weightedCorePrice (t : ℕ) : ℝ :=
  C.u t 1 + (3/4) * C.u t 3 + (4/3) * C.u t 4

private theorem weighted_core_step (H : MarkBounds C) (t : ℕ) :
    (23/12) * (1-jointSurvival (C.p t)) -
      2*(2*tolerance)*(C.p t 1+C.p t 3+C.p t 4) -
      C.loss t 1 - (3/4)*C.loss t 3 - (4/3)*C.loss t 4 ≤
      C.weightedCorePrice t - jointSurvival (C.p t)*C.weightedCorePrice (t+1) := by
  have h1 := C.term_lower t 1 (2*tolerance) (by norm_num [tolerance]) (H.low1 _)
  have h3 := C.term_lower t 3 (2*tolerance) (by norm_num [tolerance]) (H.low3 _)
  have h4 := C.term_lower t 4 (2*tolerance) (by norm_num [tolerance]) (H.low4 _)
  have hb : (23/12)*(1-jointSurvival (C.p t)) ≤
      (1-C.p t 0)*((23/12)*C.p t 1+(23/12)*C.p t 2+
        (22/3)*C.p t 3+2*C.p t 4) + (59/3)*C.p t 0 := by
    have hh := mul_le_mul_of_nonneg_left (C.core_hazard_union t) (sub_nonneg.mpr (C.unit t 0).2)
    have hp (i : Player) := mul_nonneg (sub_nonneg.mpr (C.unit t 0).2) (C.unit t i).1
    rw [marked_joint_core]
    linarith only [hh,hp 3,hp 4,(C.unit t 0).1]
  have hb1 (i : Player) := mul_nonneg (show 0 ≤ 2*tolerance by norm_num [tolerance]) (C.unit t i).1
  unfold weightedCorePrice
  linarith only [C.markrow1 t, C.markrow3 t, C.markrow4 t, h1,h3,h4,hb,hb1 1,hb1 3,hb1 4,
    C.error_lower t 1,C.error_lower t 3,C.error_lower t 4]

/-- The aggregate lower bound (27) on every continuation date. -/
theorem weighted_core_lower (H : MarkBounds C) (n : ℕ) :
    1.91 < C.weightedCorePrice n := by
  have he : ∀ᶠ k in Filter.atTop, C.reach n k < 0.001 :=
    (H.proper n).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 0.001))
  obtain ⟨k,hk⟩ := he.exists
  have hs : (∑ t ∈ range k, ((23/12) * (C.reach n t * (1-jointSurvival (C.p (n+t)))) -
      2*(2*tolerance)*(C.reach n t*C.p (n+t) 1+C.reach n t*C.p (n+t) 3+
        C.reach n t*C.p (n+t) 4) -
      C.reach n t*C.loss (n+t) 1 - (3/4)*(C.reach n t*C.loss (n+t) 3) -
      (4/3)*(C.reach n t*C.loss (n+t) 4))) ≤
        ∑ t ∈ range k, C.reach n t * (C.weightedCorePrice (n+t) -
          jointSurvival (C.p (n+t))*C.weightedCorePrice (n+t+1)) := by
    apply sum_le_sum
    intro t _
    have hh := mul_le_mul_of_nonneg_left (C.weighted_core_step H (n+t)) (C.reach_nonneg n t)
    linarith only [hh]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hs
  rw [C.weighted_drift] at hs
  have htail : -(4*(2*tolerance)) ≤ C.weightedCorePrice (n+k) := by
    unfold weightedCorePrice
    linarith only [H.low1 (n+k),H.low3 (n+k),H.low4 (n+k),tolerance_pos]
  have hh := mul_le_mul_of_nonneg_left htail (C.reach_nonneg n k)
  have hh' := mul_le_mul_of_nonneg_left (C.reach_le_one n k)
    (show 0 ≤ 4*(2*tolerance) by norm_num [tolerance])
  have hm := C.first_exit_mass n k
  have h1 := C.participation_le n k 1
  have h3 := C.participation_le n k 3
  have h4 := C.participation_le n k 4
  have hl1 := C.weighted_loss n k 1
  have hl3 := C.weighted_loss n k 3
  have hl4 := C.weighted_loss n k 4
  norm_num [tolerance] at hs hh hh' hl1 hl3 hl4
  linarith only [hs, hh, hh', hm, hk, h1,h3,h4,hl1,hl3,hl4]

theorem marked_one (H : MarkBounds C) (t : ℕ) (hm : C.u t 3 ≤ 0.001) :
    1.88 < C.u t 1 := by
  have hh := C.weighted_core_lower H t
  unfold weightedCorePrice at hh
  linarith only [hh,hm,H.smallPair t hm]

private theorem two_price_step (H : MarkBounds C) (t : ℕ) :
    0.003 * (C.p t 2 * max (C.u (t+1) 2) 0) ≤ C.loss t 2 := by
  by_cases h : C.u (t+1) 2 ≤ 0
  · rw [max_eq_right h, mul_zero, mul_zero]
    exact C.loss_nonneg t 2
  have hx : 0 ≤ C.u (t+1) 2 := (le_of_not_ge h)
  rw [max_eq_left hx]
  have ho := C.marked_safe_opposing H t (show (2 : Player) ≠ 0 by decide)
  have h0 : 0.9999 ≤ 1-C.p t 0 := by linarith only [H.hUpper t]
  have hc := mul_le_mul ho h0 (by norm_num) (C.marked_opposing_unit t 2).1
  have hc' : 0.003 ≤ (1-C.p t 0)*coreOpposing (C.p t) 2 := by
    linarith only [hc]
  have hh := mul_le_mul_of_nonneg_right hc' hx
  have hh' := mul_nonneg (mul_nonneg (C.unit t 0).1 (C.marked_opposing_unit t 2).1)
    (show (0 : ℝ) ≤ 1/200 by norm_num)
  have hd : 0.003 * C.u (t+1) 2 ≤
      waitValue (C.p t) 2 (C.u (t+1) 2) - quitValue (C.p t) 2 := by
    rw [wait_two, quit_two]
    linarith only [hh,hh']
  have hp := mul_le_mul_of_nonneg_left hd (C.unit t 2).1
  unfold loss
  have hmax := mul_le_mul_of_nonneg_left
    (le_max_left (waitValue (C.p t) 2 (C.u (t+1) 2) - quitValue (C.p t) 2) 0)
    (C.unit t 2).1
  linarith only [hp,hmax]

/-- The price-weighted participation bound (29), for the actual
chronological calendar. -/
theorem weighted_two_price (H : MarkBounds C) (n k : ℕ) :
    (∑ t ∈ range k, C.reach n t * (C.p (n+t) 2 * max (C.u (n+t+1) 2) 0))
      ≤ 0.00000000001 := by
  have h : (∑ t ∈ range k, 0.003 * (C.reach n t *
      (C.p (n+t) 2 * max (C.u (n+t+1) 2) 0))) ≤
      ∑ t ∈ range k, C.reach n t * C.loss (n+t) 2 := by
    apply sum_le_sum
    intro t _
    have hh := mul_le_mul_of_nonneg_left (C.two_price_step H (n+t)) (C.reach_nonneg n t)
    linarith only [hh]
  rw [← mul_sum] at h
  have hl := C.weighted_loss n k 2
  norm_num [tolerance] at hl
  linarith only [h,hl]

private theorem one_loss (t : ℕ) (i : Player) : C.loss t i ≤ tolerance := by
  have h := C.weighted_loss t 1 i
  simpa [reach] using h

theorem marked_three (H : MarkBounds C) (t : ℕ) (hm : C.u t 3 ≤ 0.001) :
    C.p t 3 ≤ 0.3 * 0.015 := by
  have h1 := C.marked_one H t hm
  have hp1 := C.paid_value_gap t 1
  rw [quit_one] at hp1
  have hd : 1 ≤ C.u t 1-C.p t 0 := by linarith only [h1,H.hUpper t]
  have hh := mul_le_mul_of_nonneg_left hd (C.unit t 1).1
  have hp1' : C.p t 1 ≤ 2*tolerance := by
    linarith only [hp1,hh,C.one_loss t 1,tolerance_pos]
  have hq := C.quit_le t 3
  rw [quit_three] at hq
  have h0 : 0.9999 ≤ 1-C.p t 0 := by linarith only [H.hUpper t]
  have hh4 := mul_le_mul_of_nonneg_right h0 (C.unit t 4).1
  have hp4 : C.p t 4 < 0.001 := by
    norm_num [tolerance] at hq
    linarith only [hq,hm,hh4,(C.unit t 0).1]
  by_contra! hp3
  by_cases hp2 : 0.001 ≤ C.p t 2
  · have hcost := C.weighted_two_price H t 1
    simp only [sum_range_one, Nat.add_zero, reach, one_mul] at hcost
    have hmul := mul_le_mul_of_nonneg_right hp2 (le_max_right (C.u (t+1) 2) 0)
    have hx : max (C.u (t+1) 2) 0 ≤ 0.00000001 := by linarith only [hcost,hmul]
    have ho := C.marked_opposing_unit t 2
    have hoX : coreOpposing (C.p t) 2 * C.u (t+1) 2 ≤ 0.00000001 := by
      have h := mul_le_mul_of_nonneg_left (le_max_left (C.u (t+1) 2) 0) ho.1
      have hh := mul_le_of_le_one_left (le_max_right (C.u (t+1) 2) 0) ho.2
      exact (h.trans hh).trans hx
    have hinner : coreOpposing (C.p t) 2 * C.u (t+1) 2 +
        (C.p t 1+C.p t 4)/4-C.p t 3 ≤ -0.0042 := by
      norm_num [tolerance] at hp1'
      linarith only [hoX,hp1',hp4,hp3]
    have hm1 := mul_le_mul_of_nonneg_left hinner (sub_nonneg.mpr (C.unit t 0).2)
    have hm2 := mul_le_mul_of_nonpos_right h0 (show (-0.0042 : ℝ) ≤ 0 by norm_num)
    have hh0 : C.p t 0 * (1+coreOpposing (C.p t) 2/200) ≤ 0.0001005 := by
      have hA := mul_le_mul_of_nonneg_left (show 1+coreOpposing (C.p t) 2/200 ≤ 1.005 by linarith only [ho.2])
        (C.unit t 0).1
      have hB := mul_le_mul_of_nonneg_right (H.hUpper t).le (show (0 : ℝ) ≤ 1.005 by norm_num)
      linarith only [hA,hB]
    have he := C.core_error_upper H t (show (2 : Player) ≠ 0 by decide)
    have he' := mul_le_mul_of_nonneg_left (C.unit t 2).2
      (show 0 ≤ 300*(2*tolerance) by norm_num [tolerance])
    have hh := C.error_eq t 2
    rw [wait_two] at hh
    norm_num [tolerance] at he he'
    linarith only [hh,hm1,hm2,hh0,H.low2 t,he,he']
  · have hy := H.smallPair t hm
    have hJ := survival_unit _ (C.unit t)
    have htail := mul_le_mul_of_nonneg_left (H.low4 (t+1)) hJ.1
    have htail' := mul_le_mul_of_nonneg_right hJ.2 (show 0 ≤ 2*tolerance by norm_num [tolerance])
    have hx := C.term_lower t 4 (2*tolerance) (by norm_num [tolerance]) (H.low4 (t+1))
    have hhx := mul_le_mul_of_nonneg_right (C.unit t 4).2
      (show 0 ≤ 2*tolerance by norm_num [tolerance])
    have hh3 := mul_le_mul_of_nonneg_right h0 (C.unit t 3).1
    have hh2 := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) (C.unit t 0).1) (C.unit t 2).1
    have hh1 := mul_nonneg (sub_nonneg.mpr (C.unit t 0).2) (C.unit t 1).1
    have he := C.error_lower t 4
    have he' := C.one_loss t 4
    norm_num [tolerance] at htail htail' hx hhx he'
    linarith only [hy,C.markrow4 t,hp3,lt_of_not_ge hp2,htail,htail',hx,hhx,hh1,hh2,hh3,
      he,he',(C.unit t 0).1]

def markedPart (n k : ℕ) (i : Player) : ℝ :=
  ∑ t ∈ range k, C.reach n t * C.p (n+t) i

theorem markedPart_nonneg (n k : ℕ) (i : Player) : 0 ≤ C.markedPart n k i := by
  exact sum_nonneg (fun t _ ↦ mul_nonneg (C.reach_nonneg n t) (C.unit (n+t) i).1)

theorem markedPart_le (n k : ℕ) (i : Player) : C.markedPart n k i ≤ 1 :=
  C.participation_le n k i

private theorem row2_lower (H : MarkBounds C) (t : ℕ) :
    -C.p t 3-0.000102*C.p t 2-C.loss t 2 ≤
      C.u t 2-jointSurvival (C.p t)*C.u (t+1) 2 := by
  have h1 := C.term_lower t 2 0.000102 (by norm_num) (H.low2 _)
  have h0 := sub_nonneg.mpr (C.unit t 0).2
  have hp := mul_le_of_le_one_left (C.unit t 3).1 (sub_le_self _ (C.unit t 0).1)
  have hp1 := mul_nonneg h0 (C.unit t 1).1
  have hp4 := mul_nonneg h0 (C.unit t 4).1
  have hp0 := mul_nonneg (C.unit t 0).1 (C.marked_opposing_unit t 2).1
  linarith only [C.markrow2 t, h1,hp,hp1,hp4,hp0,(C.unit t 0).1,C.error_lower t 2]

private theorem row2_upper (H : MarkBounds C) (t : ℕ) :
    C.u t 2-jointSurvival (C.p t)*C.u (t+1) 2 ≤
      (C.p t 1+C.p t 4)/4 - 0.9999*C.p t 3 +1.005*C.p t 0+
        C.p t 2*max (C.u (t+1) 2) 0+300*(2*tolerance)*C.p t 2 := by
  have hp (i : Player) := mul_le_of_le_one_left (C.unit t i).1 (sub_le_self _ (C.unit t 0).1)
  have hs : 0.9999 ≤ 1-C.p t 0 := by linarith only [H.hUpper t]
  have h3 := mul_le_mul_of_nonneg_right hs (C.unit t 3).1
  have h0 := mul_le_mul_of_nonneg_left (show 1+coreOpposing (C.p t) 2/200 ≤ 1.005 by
    linarith only [(C.marked_opposing_unit t 2).2]) (C.unit t 0).1
  linarith only [C.markrow2 t,hp 1,hp 4,h3,h0,C.term_upper t 2,
    C.core_error_upper H t (by decide : (2 : Player) ≠ 0)]

private theorem row3_lower (H : MarkBounds C) (t : ℕ) :
    -C.p t 1-C.p t 2+(4*0.9999)*C.p t 4+20*C.p t 0-
      (2*tolerance)*C.p t 3-C.loss t 3 ≤
      C.u t 3-jointSurvival (C.p t)*C.u (t+1) 3 := by
  have hp (i : Player) := mul_le_of_le_one_left (C.unit t i).1 (sub_le_self _ (C.unit t 0).1)
  have hs : 0.9999 ≤ 1-C.p t 0 := by linarith only [H.hUpper t]
  have h4 := mul_le_mul_of_nonneg_right hs (C.unit t 4).1
  linarith only [C.markrow3 t,hp 1,hp 2,h4,C.term_lower t 3 (2*tolerance)
    (by norm_num [tolerance]) (H.low3 _), C.error_lower t 3]

private theorem row4_lower (H : MarkBounds C) (t : ℕ) :
    (4*0.9999)*C.p t 3-C.p t 2-(2*tolerance)*C.p t 4-C.loss t 4 ≤
      C.u t 4-jointSurvival (C.p t)*C.u (t+1) 4 := by
  have hp := mul_le_of_le_one_left (C.unit t 2).1 (sub_le_self _ (C.unit t 0).1)
  have hs : 0.9999 ≤ 1-C.p t 0 := by linarith only [H.hUpper t]
  have h3 := mul_le_mul_of_nonneg_right hs (C.unit t 3).1
  have h1 := mul_nonneg (sub_nonneg.mpr (C.unit t 0).2) (C.unit t 1).1
  linarith only [C.markrow4 t,hp,h1,h3,C.term_lower t 4 (2*tolerance)
    (by norm_num [tolerance]) (H.low4 _), C.error_lower t 4,(C.unit t 0).1]

private theorem row4_upper (H : MarkBounds C) (t : ℕ) :
    C.u t 4-jointSurvival (C.p t)*C.u (t+1) 4 ≤
      2*C.p t 1+4*C.p t 3+2*C.p t 0-0.9999*C.p t 2+
        1.0001*C.p t 4+300*(2*tolerance)*C.p t 4+C.loss t 4 := by
  let h := C.p t 0
  let g := 1-h
  let p4 := C.p t 4
  let f := (1-p4)*g
  have hg : 0 ≤ g := sub_nonneg.mpr (C.unit t 0).2
  have hf : 0 ≤ f := mul_nonneg (sub_nonneg.mpr (C.unit t 4).2) hg
  have hf1 : f ≤ 1 := mul_le_unit (sub_le_self _ (C.unit t 4).1) hg (sub_le_self _ (C.unit t 0).1)
  have hg1 : g ≤ 1 := sub_le_self _ (C.unit t 0).1
  have hsmall : 0.9999 ≤ g := by linarith only [H.hUpper t]
  have hmul (i : Player) := mul_le_of_le_one_left (C.unit t i).1 hf1
  have hgp := mul_le_unit hg1 (C.unit t 2).1 (C.unit t 2).2
  have hmul2 := mul_le_of_le_one_left (C.unit t 4).1 hgp
  have hmul3 := mul_le_mul_of_nonneg_right hsmall (C.unit t 2).1
  have hf2 : 0.9999*C.p t 2-p4 ≤ f*C.p t 2 := by
    dsimp only [f, g, h, p4] at *
    linarith only [hmul2,hmul3]
  have h0 := mul_le_of_le_one_left (C.unit t 0).1 (sub_le_self _ (C.unit t 4).1)
  have he := mul_le_mul_of_nonneg_left
    (C.core_error_upper H t (by decide : (4 : Player) ≠ 0)) (sub_nonneg.mpr (C.unit t 4).2)
  have he' := mul_le_of_le_one_left (C.unit t 4).1 (sub_le_self _ (C.unit t 4).1)
  have he'' := mul_le_mul_of_nonneg_left he' (show 0 ≤ 300*(2*tolerance) by norm_num [tolerance])
  have hy := C.paid_value_gap t 4
  rw [quit_four] at hy
  have hh4 := mul_le_mul_of_nonneg_right (H.hUpper t).le (C.unit t 4).1
  have hx := C.error_eq t 4
  rw [wait_four] at hx
  have hx' := congrArg (fun x ↦ (1-C.p t 4)*x) hx
  have hJ : jointSurvival (C.p t) = (1-C.p t 4)*(1-C.p t 0)*coreOpposing (C.p t) 4 := by
    rw [marked_joint_core, ← marked_factor _ 4 (by decide)]
    ring
  dsimp only [f, g, h, p4] at *
  rw [hJ]
  linarith only [hx',hmul 1,hmul 3,hf2,h0,he,he'',hy,hh4]

/-- The second row on a finite interval, lower bound used to estimate the
terminal label in the final subblock of Lemma 11. -/
theorem row2_prefix_lower (H : MarkBounds C) (n k : ℕ) :
    C.reach n k*C.u (n+k) 2 ≤ C.u n 2 + C.markedPart n k 3 +
      0.000102*C.markedPart n k 2 + 2*tolerance := by
  have hs : (∑ t ∈ range k, (- (C.reach n t*C.p (n+t) 3) -
      0.000102*(C.reach n t*C.p (n+t) 2)-C.reach n t*C.loss (n+t) 2)) ≤
      ∑ t ∈ range k, C.reach n t*(C.u (n+t) 2-
        jointSurvival (C.p (n+t))*C.u (n+t+1) 2) := by
    apply sum_le_sum
    intro t _
    have hh := mul_le_mul_of_nonneg_left (C.row2_lower H (n+t)) (C.reach_nonneg n t)
    linarith only [hh]
  simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at hs
  rw [C.weighted_drift (fun t ↦ C.u t 2) n k] at hs
  unfold markedPart
  linarith only [hs, C.weighted_loss n k 2,tolerance_pos]

theorem row2_prefix_upper (H : MarkBounds C) (n k : ℕ) :
    0.9999*C.markedPart n k 3 ≤
      C.reach n k*C.u (n+k) 2-C.u n 2+(C.markedPart n k 1+C.markedPart n k 4)/4+
        1.005*C.markedPart n k 0+0.00000000001+300*(2*tolerance) := by
  have hs : (∑ t ∈ range k, C.reach n t*(C.u (n+t) 2-
        jointSurvival (C.p (n+t))*C.u (n+t+1) 2)) ≤
      ∑ t ∈ range k, ((1/4 : ℝ)*(C.reach n t*C.p (n+t) 1+C.reach n t*C.p (n+t) 4) -
        0.9999*(C.reach n t*C.p (n+t) 3)+1.005*(C.reach n t*C.p (n+t) 0)+
        C.reach n t*(C.p (n+t) 2*max (C.u (n+t+1) 2) 0)+
        (300*(2*tolerance))*(C.reach n t*C.p (n+t) 2)) := by
    apply sum_le_sum
    intro t _
    have hh := mul_le_mul_of_nonneg_left (C.row2_upper H (n+t)) (C.reach_nonneg n t)
    linarith only [hh]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hs
  rw [C.weighted_drift (fun t ↦ C.u t 2) n k] at hs
  have hh := mul_le_of_le_one_right
    (show 0 ≤ 300*(2*tolerance) by norm_num [tolerance]) (C.participation_le n k 2)
  unfold markedPart
  linarith only [hs,hh,C.weighted_two_price H n k]

theorem row3_prefix_lower (H : MarkBounds C) (n k : ℕ) :
    (4*0.9999)*C.markedPart n k 4 + 20*C.markedPart n k 0 ≤
      C.u n 3 - C.reach n k*C.u (n+k) 3 + C.markedPart n k 1+C.markedPart n k 2+2*(2*tolerance) := by
  have hs : (∑ t ∈ range k, (- (C.reach n t*C.p (n+t) 1) -
      C.reach n t*C.p (n+t) 2+(4*0.9999)*(C.reach n t*C.p (n+t) 4)+20*(C.reach n t*C.p (n+t) 0)-
      (2*tolerance)*(C.reach n t*C.p (n+t) 3)-C.reach n t*C.loss (n+t) 3)) ≤
      ∑ t ∈ range k, C.reach n t*(C.u (n+t) 3-
        jointSurvival (C.p (n+t))*C.u (n+t+1) 3) := by
    apply sum_le_sum
    intro t _
    have hh := mul_le_mul_of_nonneg_left (C.row3_lower H (n+t)) (C.reach_nonneg n t)
    linarith only [hh]
  simp only [sum_sub_distrib,sum_add_distrib,sum_neg_distrib, ← mul_sum] at hs
  rw [C.weighted_drift (fun t ↦ C.u t 3) n k] at hs
  have hh := mul_le_of_le_one_right (show 0≤2*tolerance by norm_num [tolerance]) (C.participation_le n k 3)
  unfold markedPart
  linarith only [hs,hh,C.weighted_loss n k 3,tolerance_pos]

theorem row4_prefix_lower (H : MarkBounds C) (n k : ℕ) :
    (4*0.9999)*C.markedPart n k 3 ≤ C.u n 4-C.reach n k*C.u (n+k) 4+
      C.markedPart n k 2+2*(2*tolerance) := by
  have hs : (∑ t ∈ range k, ((4*0.9999)*(C.reach n t*C.p (n+t) 3)-
      C.reach n t*C.p (n+t) 2-(2*tolerance)*(C.reach n t*C.p (n+t) 4)-
      C.reach n t*C.loss (n+t) 4)) ≤
      ∑ t ∈ range k, C.reach n t*(C.u (n+t) 4-
        jointSurvival (C.p (n+t))*C.u (n+t+1) 4) := by
    apply sum_le_sum
    intro t _
    have hh := mul_le_mul_of_nonneg_left (C.row4_lower H (n+t)) (C.reach_nonneg n t)
    linarith only [hh]
  simp only [sum_sub_distrib, ← mul_sum] at hs
  rw [C.weighted_drift (fun t ↦ C.u t 4) n k] at hs
  have hh := mul_le_of_le_one_right (show 0≤2*tolerance by norm_num [tolerance]) (C.participation_le n k 4)
  unfold markedPart
  linarith only [hs,hh,C.weighted_loss n k 4,tolerance_pos]

theorem row4_prefix_upper (H : MarkBounds C) (n k : ℕ) :
    0.9999*C.markedPart n k 2 ≤
      C.reach n k*C.u (n+k) 4-C.u n 4+2*C.markedPart n k 1+
        4*C.markedPart n k 3+2*C.markedPart n k 0+1.0001*C.markedPart n k 4+301*(2*tolerance) := by
  have hs : (∑ t ∈ range k, C.reach n t*(C.u (n+t) 4-
        jointSurvival (C.p (n+t))*C.u (n+t+1) 4)) ≤
      ∑ t ∈ range k, (2*(C.reach n t*C.p (n+t) 1)+4*(C.reach n t*C.p (n+t) 3)+
        2*(C.reach n t*C.p (n+t) 0)-0.9999*(C.reach n t*C.p (n+t) 2)+
        1.0001*(C.reach n t*C.p (n+t) 4)+300*(2*tolerance)*(C.reach n t*C.p (n+t) 4)+
        C.reach n t*C.loss (n+t) 4) := by
    apply sum_le_sum
    intro t _
    have hh := mul_le_mul_of_nonneg_left (C.row4_upper H (n+t)) (C.reach_nonneg n t)
    linarith only [hh]
  simp only [sum_sub_distrib,sum_add_distrib, ← mul_sum] at hs
  rw [C.weighted_drift (fun t ↦ C.u t 4) n k] at hs
  have hh := mul_le_of_le_one_right (show 0≤300*(2*tolerance) by norm_num [tolerance]) (C.participation_le n k 4)
  unfold markedPart
  linarith only [hs,hh,C.weighted_loss n k 4,tolerance_pos]

/-- Participation of player one on a marked-group interval. -/
theorem high_one_prefix (H : MarkBounds C) (n k : ℕ)
    (hh : ∀ t < k, 0.01 ≤ C.u (n+t) 1) :
    C.markedPart n k 1 ≤ 200*(2*tolerance) := by
  have hs : (∑ t ∈ range k, 0.005 * (C.reach n t*C.p (n+t) 1)) ≤
      ∑ t ∈ range k, C.reach n t*C.loss (n+t) 1 := by
    apply sum_le_sum
    intro t ht
    have hd : 0.005 ≤ C.u (n+t) 1-quitValue (C.p (n+t)) 1 := by
      rw [quit_one]
      linarith only [hh t (mem_range.mp ht),H.hUpper (n+t)]
    have hp := mul_le_mul_of_nonneg_left hd (C.unit (n+t) 1).1
    have hp' := hp.trans (C.paid_value_gap (n+t) 1)
    have hw := mul_le_mul_of_nonneg_left hp' (C.reach_nonneg n t)
    linarith only [hw]
  simp only [← mul_sum] at hs
  unfold markedPart
  linarith only [hs,C.weighted_loss n k 1,tolerance_pos]

def actualMarked (H : MarkBounds C) (n : ℕ) : MarkedFlow :=
  C.markedFlow n (C.marked_one H) (C.marked_three H)

private theorem marked_R_segment (H : MarkBounds C) (n a b : ℕ) (i : Player) :
    (C.actualMarked H n).R a b i =
      C.reach n a*C.markedPart (n+a) (b-a) i := by
  simp only [actualMarked, MarkedFlow.R, markedFlow, markedPart]
  rw [sum_Ico_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [C.reach_split n a t]
  simp only [Nat.add_assoc]
  ring

private theorem marked_B_segment (H : MarkBounds C) (n a b : ℕ) :
    (C.actualMarked H n).B a b =
      C.reach n a*(C.actualMarked H (n+a)).B 0 (b-a) := by
  simp only [actualMarked, MarkedFlow.B, markedFlow]
  rw [sum_Ico_eq_sum_range,Nat.Ico_zero_eq_range,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [C.reach_split n a t]
  simp only [← Nat.add_assoc]
  by_cases h : C.u (n+a+t) 3 ≤ 0.001
  · simp [h]
  · simp [h]
    ring

theorem actualMarked_R_prefix (H : MarkBounds C) (n k : ℕ) (i : Player) :
    (C.actualMarked H n).R 0 k i = C.markedPart n k i := by
  rw [C.marked_R_segment H n 0 k i]
  simp [reach]

private theorem actualMarked_R_le (H : MarkBounds C) (n a b : ℕ) (i : Player) :
    (C.actualMarked H n).R a b i ≤ 1 := by
  rw [C.marked_R_segment H n a b i]
  exact mul_le_unit (C.reach_le_one n a) (C.markedPart_nonneg (n+a) (b-a) i)
    (C.markedPart_le (n+a) (b-a) i)

private theorem high_two_prefix (H : MarkBounds C) (n k : ℕ)
    (hh : ∀ t < k, 0.001 < C.u (n+t+1) 2) :
    C.markedPart n k 2 ≤ 0.00000001 := by
  have hs : (∑ t ∈ range k, 0.001*(C.reach n t*C.p (n+t) 2)) ≤
      ∑ t ∈ range k, C.reach n t*(C.p (n+t) 2*max (C.u (n+t+1) 2) 0) := by
    apply sum_le_sum
    intro t ht
    have hh' := (hh t (mem_range.mp ht)).le.trans (le_max_left (C.u (n+t+1) 2) 0)
    have hp := mul_le_mul_of_nonneg_left hh' (C.unit (n+t) 2).1
    have hw := mul_le_mul_of_nonneg_left hp (C.reach_nonneg n t)
    linarith only [hw]
  rw [← mul_sum] at hs
  unfold markedPart
  linarith only [hs,C.weighted_two_price H n k]

private theorem high_two_segment (H : MarkBounds C) (n a b : ℕ)
    (hh : ∀ t ∈ Ico a b, 0.001 < C.u (n+t+1) 2) :
    (C.actualMarked H n).R a b 2 ≤ 0.00000001 := by
  have hi : ∀ t < b-a, 0.001 < C.u (n+a+t+1) 2 := by
    intro t ht
    have h := hh (a+t) (mem_Ico.mpr ⟨by omega,by omega⟩)
    simpa [Nat.add_assoc] using h
  have h := C.high_two_prefix H (n+a) (b-a) hi
  rw [C.marked_R_segment H n a b 2]
  have hh' := mul_le_mul_of_nonneg_left h (C.reach_nonneg n a)
  exact hh'.trans (mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 0.00000001) (C.reach_le_one n a))

private theorem scaled_row4_lower (H : MarkBounds C) (n a b : ℕ) (hab : a ≤ b) :
    (4*0.9999)*(C.actualMarked H n).R a b 3 ≤
      C.reach n a*C.u (n+a) 4-C.reach n b*C.u (n+b) 4+
      (C.actualMarked H n).R a b 2+2*(2*tolerance)*C.reach n a := by
  rw [C.marked_R_segment H n a b 3,C.marked_R_segment H n a b 2]
  have hh := mul_le_mul_of_nonneg_left (C.row4_prefix_lower H (n+a) (b-a)) (C.reach_nonneg n a)
  have heq : n+a+(b-a) = n+b := by omega
  rw [heq] at hh
  have hw := C.reach_split n a (b-a)
  rw [Nat.add_sub_of_le hab] at hw
  rw [hw]
  linarith only [hh]

private theorem scaled_row2_lower (H : MarkBounds C) (n a b : ℕ) (hab : a ≤ b) :
    C.reach n b*C.u (n+b) 2 ≤ C.reach n a*C.u (n+a) 2+
      (C.actualMarked H n).R a b 3+0.000102*(C.actualMarked H n).R a b 2+
      (2*tolerance)*C.reach n a := by
  rw [C.marked_R_segment H n a b 3,C.marked_R_segment H n a b 2]
  have hh := mul_le_mul_of_nonneg_left (C.row2_prefix_lower H (n+a) (b-a)) (C.reach_nonneg n a)
  have heq : n+a+(b-a) = n+b := by omega
  rw [heq] at hh
  have hw := C.reach_split n a (b-a)
  rw [Nat.add_sub_of_le hab] at hw
  rw [hw]
  linarith only [hh]

/-- Final subblock in Lemma 11 where player two's input exceeds s:
before the first mark charge the unmarked probability, and after it
use the fourth row and the price-weighted bound on player two. -/
private theorem high_tail_bound (H : MarkBounds C) (n a b : ℕ) (_hab : a ≤ b)
    (hh : ∀ t ∈ Ico a b, 0.001 < C.u (n+t+1) 2) :
    (C.actualMarked H n).R a b 3 ≤
      0.26*0.015+(C.actualMarked H n).B a b := by
  let d := C.actualMarked H n
  change d.R a b 3 ≤ 0.26*0.015+d.B a b
  let marks := (Ico a b).filter (fun t ↦ d.u t 3 ≤ 0.001)
  by_cases hn : marks.Nonempty
  · let c := marks.min' hn
    have hc := mem_filter.mp (marks.min'_mem hn)
    have hcb := mem_Ico.mp hc.1
    have hca : a ≤ c := hcb.1
    have hbc : c ≤ b := hcb.2.le
    have hbefore : ∀ t ∈ Ico a c, ¬d.u t 3 ≤ 0.001 := by
      intro t ht hm
      have hi := mem_Ico.mp ht
      have hmem : t ∈ marks := mem_filter.mpr
        ⟨mem_Ico.mpr ⟨hi.1,hi.2.trans hcb.2⟩,hm⟩
      exact (not_le_of_gt hi.2) (marks.min'_le t hmem)
    have hR := d.R_split hca hbc 3
    have hB := d.B_split hca hbc
    have hbefore' := d.unmarked a c hbefore
    have hs := C.scaled_row4_lower H n c b hbc
    have hcmark : C.u (n+c) 3 ≤ 0.001 := hc.2
    have h4 := H.smallPair (n+c) hcmark
    have hstart := mul_le_mul_of_nonneg_left h4.le (C.reach_nonneg n c)
    have hend := mul_le_mul_of_nonneg_left (H.low4 (n+b)) (C.reach_nonneg n b)
    have hstart' := mul_le_mul_of_nonneg_left (C.reach_le_one n c)
      (show (0 : ℝ) ≤ 0.015 by norm_num)
    have hend' := mul_le_mul_of_nonneg_left (C.reach_le_one n b)
      (show 0 ≤ 2*tolerance by norm_num [tolerance])
    have he := mul_le_mul_of_nonneg_left (C.reach_le_one n c)
      (show 0 ≤ 2*(2*tolerance) by norm_num [tolerance])
    have hR2 := C.high_two_segment H n c b (fun j hj ↦ hh j
      (mem_Ico.mpr ⟨hca.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩))
    change (4*0.9999)*d.R c b 3 ≤ _+d.R c b 2+_ at hs
    change d.R c b 2 ≤ _ at hR2
    norm_num [tolerance] at hs hend hend' he
    linarith only [hs,hR2,hstart,hend,hstart',hend',he,hR,hB,hbefore',d.B_nonneg c b]
  · have hnone : ∀ t ∈ Ico a b, ¬d.u t 3 ≤ 0.001 :=
      fun t ht hm ↦ hn ⟨t,mem_filter.mpr ⟨ht,hm⟩⟩
    rw [d.unmarked a b hnone]
    norm_num

/-- The shortened test for the actual calendar starting at a marked date.
This proves (30)--(32) or the easier all-high alternative without new
assumptions on any intermediate labels. -/
private theorem shortened_origin (H : MarkBounds C) (n k : ℕ)
    (ha : C.u n 3 ≤ 0.001) (hb : C.u (n+k) 3 ≤ 0.001)
    (hhigh : ∀ t < k, 0.01 ≤ C.u (n+t) 1) :
    (C.actualMarked H n).ShortenedTest 0 k := by
  let d := C.actualMarked H n
  change d.ShortenedTest 0 k
  let low := (Ico 0 k).filter (fun t ↦ C.u (n+t+1) 2 ≤ 0.001)
  by_cases hn : low.Nonempty
  · let j := low.max' hn
    let c := j+1
    have hj := mem_filter.mp (low.max'_mem hn)
    have hck : c ≤ k := Nat.succ_le_iff.mpr (mem_Ico.mp hj.1).2
    have hhigh2 : ∀ t ∈ Ico c k, 0.001 < C.u (n+t+1) 2 := by
      intro t ht
      by_contra! hh
      have ht' := mem_Ico.mp ht
      have hmem : t ∈ low := mem_filter.mpr
        ⟨mem_Ico.mpr ⟨Nat.zero_le t,ht'.2⟩,hh⟩
      have hh' := low.le_max' t hmem
      exact (not_le_of_gt (Nat.lt_of_succ_le ht'.1)) hh'
    have htail3 := C.high_tail_bound H n c k (by exact hck) hhigh2
    have htail2 := C.scaled_row2_lower H n c k hck
    have hB := d.B_split (Nat.zero_le c) hck
    have hx : C.u (n+c) 2 ≤ 0.001 := by exact hj.2
    have hh0 := mul_le_mul_of_nonneg_left hx (C.reach_nonneg n c)
    have hh1 := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 0.001) (C.reach_le_one n c)
    have hh3 := mul_le_of_le_one_right
      (by norm_num : (0 : ℝ) ≤ 0.000102) (C.actualMarked_R_le H n c k 2)
    have hh4 := mul_le_of_le_one_right
      (by norm_num [tolerance] : 0 ≤ 2*tolerance) (C.reach_le_one n c)
    change d.R c k 3 ≤ _+d.B c k at htail3
    change C.reach n k*C.u (n+k) 2 ≤ _+d.R c k 3+0.000102*d.R c k 2+_ at htail2
    have hZ : C.reach n k*C.u (n+k) 2 ≤ 0.34*0.015+d.B 0 k := by
      norm_num [tolerance] at htail2 hh4
      linarith only [htail3,htail2,hB,hh0,hh1,hh3,hh4,d.B_nonneg 0 c]
    have hR1 := C.high_one_prefix H n k hhigh
    have h30 := C.row2_prefix_upper H n k
    have h31 := C.row3_prefix_lower H n k
    have h32 := C.row4_prefix_upper H n k
    have hTZ3 := mul_le_mul_of_nonneg_left (H.low3 (n+k)) (C.reach_nonneg n k)
    have hTZ3' := mul_le_mul_of_nonneg_left (C.reach_le_one n k)
      (show 0 ≤ 2*tolerance by norm_num [tolerance])
    have hTZ4 := mul_le_mul_of_nonneg_left (H.smallPair (n+k) hb).le (C.reach_nonneg n k)
    have hTZ4' := mul_le_mul_of_nonneg_left (C.reach_le_one n k)
      (show (0 : ℝ) ≤ 0.015 by norm_num)
    have hR (i : Player) : d.R 0 k i = C.markedPart n k i := C.actualMarked_R_prefix H n k i
    simp only [← hR] at h30 h31 h32 hR1
    have hw : d.w 0 = 1 := rfl
    unfold MarkedFlow.ShortenedTest
    rw [hw]
    refine Or.inr ⟨?_,?_,?_⟩
    · norm_num [tolerance] at h30 hR1
      linarith only [h30,hR1,hZ,H.low2 n,d.R_nonneg 0 k 3,d.R_nonneg 0 k 0]
    · norm_num [tolerance] at h31 hR1 hTZ3 hTZ3'
      linarith only [h31,hR1,ha,hTZ3,hTZ3',d.R_nonneg 0 k 4]
    · have hY4 := H.low4 n
      norm_num [tolerance] at h32 hR1 hY4
      linarith only [h32,hR1,hY4,hTZ4,hTZ4',d.R_nonneg 0 k 2,d.R_nonneg 0 k 4]
  · have hh : ∀ t ∈ Ico 0 k, 0.001 < C.u (n+t+1) 2 := by
      intro t ht
      by_contra! h
      exact hn ⟨t,mem_filter.mpr ⟨ht,h⟩⟩
    have hc := C.high_tail_bound H n 0 k (Nat.zero_le k) hh
    exact Or.inl (by simpa only [d.wStart, mul_one] using hc)

/-- The shortened test on an arbitrary marked interval, with the reach
of its first date retained. The normalization is legitimate also if
that reach is zero, since all terms are multiplied by the reach. -/
theorem actual_shortened (H : MarkBounds C) (n a b : ℕ) (hab : a ≤ b)
    (ha : (C.actualMarked H n).u a 3 ≤ 0.001)
    (hb : (C.actualMarked H n).u b 3 ≤ 0.001)
    (hhigh : ∀ t ∈ Ico a (b+1), 0.01 ≤ (C.actualMarked H n).u t 1) :
    (C.actualMarked H n).ShortenedTest a b := by
  let d := C.actualMarked H n
  let d' := C.actualMarked H (n+a)
  have hR (i : Player) : d.R a b i = C.reach n a*d'.R 0 (b-a) i := by
    rw [C.marked_R_segment H n a b i, C.actualMarked_R_prefix H (n+a) (b-a) i]
  have hB : d.B a b = C.reach n a*d'.B 0 (b-a) :=
    C.marked_B_segment H n a b
  have hha : C.u (n+a) 3 ≤ 0.001 := ha
  have hhb : C.u (n+a+(b-a)) 3 ≤ 0.001 := by
    rw [show n+a+(b-a) = n+b by omega]
    exact hb
  have hhh : ∀ t < b-a, 0.01 ≤ C.u (n+a+t) 1 := by
    intro t ht
    have h := hhigh (a+t) (mem_Ico.mpr ⟨by omega,by omega⟩)
    change 0.01 ≤ C.u (n+(a+t)) 1 at h
    rwa [← Nat.add_assoc] at h
  have hlocal : d'.ShortenedTest 0 (b-a) := C.shortened_origin H (n+a) (b-a) hha hhb hhh
  have hw : d.w a = C.reach n a := rfl
  change d.ShortenedTest a b
  unfold MarkedFlow.ShortenedTest at hlocal ⊢
  simp only [d'.wStart, mul_one] at hlocal
  simp only [hR,hB,hw]
  rcases hlocal with h | ⟨h30,h31,h32⟩
  · exact Or.inl (by
      have hh := mul_le_mul_of_nonneg_left h (C.reach_nonneg n a)
      linarith only [hh])
  · refine Or.inr ⟨?_,?_,?_⟩
    · have hh := mul_le_mul_of_nonneg_left h30 (C.reach_nonneg n a)
      linarith only [hh]
    · have hh := mul_le_mul_of_nonneg_left h31 (C.reach_nonneg n a)
      linarith only [hh]
    · have hh := mul_le_mul_of_nonneg_left h32 (C.reach_nonneg n a)
      linarith only [hh]

/-- Lemma 12 for every finite chronological prefix. The tighter bound
0.06632 allows taking the infinite-suffix limit without losing strictness. -/
theorem marked_participation_prefix (H : MarkBounds C) (n k : ℕ) :
    C.markedPart n k 3 ≤ 0.06632 := by
  let d := C.actualMarked H n
  have hc := d.cover (fun a b hab ha hb hh ↦ C.actual_shortened H n a b hab ha hb hh)
    0 k (Nat.zero_le k)
  have hB : d.B 0 k ≤ 0.0102 :=
    C.unmarked_prefix n k H.hUpper (H.low0 n) (H.upper0 (n+k)) _ _
  rw [d.wStart, mul_one] at hc
  have hr : d.R 0 k 3 = C.markedPart n k 3 := C.actualMarked_R_prefix H n k 3
  linarith only [hc,hB,hr]

/-- Full infinite-suffix third-player participation bound from Lemma 12. -/
theorem marked_participation_bound (H : MarkBounds C) (n : ℕ) :
    (C.exitLaw n (H.proper n)).participation 3 < 0.07 := by
  have h : (C.exitLaw n (H.proper n)).participation 3 ≤ 0.06632 :=
    le_of_tendsto (C.participation_limit n (H.proper n) 3)
      (Filter.Eventually.of_forall (fun k ↦ C.marked_participation_prefix H n k))
  exact h.trans_lt (by norm_num)

#print axioms markedFlow
#print axioms markedFlow_R
#print axioms paid_value_gap
#print axioms collision_prefix
#print axioms unmarked_prefix
#print axioms weighted_error_bounds
#print axioms marked_one
#print axioms weighted_two_price
#print axioms marked_three
#print axioms row2_prefix_lower
#print axioms row2_prefix_upper
#print axioms row3_prefix_lower
#print axioms row4_prefix_lower
#print axioms row4_prefix_upper
#print axioms high_one_prefix
#print axioms shortened_origin
#print axioms actual_shortened
#print axioms marked_participation_prefix
#print axioms marked_participation_bound

end Calendar

end
end Cardozo
