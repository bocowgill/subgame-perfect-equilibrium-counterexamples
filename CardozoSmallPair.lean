module

public import CardozoHighHazard
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Backward intervals in Cardozo's fixed five-player obstruction.

The finite summation argument is separated from the individual-date algebra.
All hypotheses of the summation theorem concern a single interval. -/

namespace Cardozo

open scoped BigOperators
open Finset

noncomputable section

abbrev smallE : ℝ := highError

/-- The one-date consequences required when the two monitored input
coordinates satisfy the induction bounds. -/
structure SmallPairDateFacts (p x y adv err : Player → ℝ) : Prop where
  prem4 : 0.003 ≤ adv 4
  y4 : 0.015 / 6 < y 4
  low2prem0 : x 2 ≤ 0.015 / 8 → 0.0002 ≤ adv 0
  clip1 : min (x 1) 1 + p 0 - 3 * p 4 - |err 1| ≤ y 1
  clip4 : min (x 4) 0.015 - 1.015 * p 2 - |err 4| ≤ y 4
  p3large : 0.015 / 100 ≤ p 3 → y 3 ≤ p 0 + 8 * p 4 + 100 * smallE / 0.015
  y2large : p 3 < 0.015 / 100 → 0.015 / 8 < x 2 → 0.015 / 10 < y 2
  positive3 : max (y 3) 0 ≤ max (x 3) 0 + 4 * p 4 + 20 * p 0 + |err 3|
  high1prem : 0.00011 < y 1 → 0.00001 ≤ adv 1
  high2prem : 0.015 / 16 < x 2 → 0.000003 ≤ adv 2
  positive2 : max (y 2) 0 ≤ max (x 2) 0 + (p 1 + p 4) / 4 + 2 * p 0 + |err 2|
  drift3low : (20 - 0.002) * p 0 - (1 + 0.002) * (p 1 + p 2) -
    0.002 * p 4 - |err 3| ≤ y 3 - x 3
  drift3high : y 3 - x 3 ≤ smallE * (p 0 + p 1 + p 2 + p 3 + p 4) -
    (1 - 0.0001) * (p 1 + p 2) + 4 * p 4 + 20 * p 0 + |err 3|
  drift2high : y 2 - x 2 ≤ 0.000102 * (p 0 + p 1 + p 2 + p 3 + p 4) -
    (1 - 0.0001) * p 3 + (p 1 + p 4) / 4 + 2 * p 0 + |err 2|

/-- A finite backward interval, with the continuation values in chronological
reverse order. The (F) estimates are the actual unweighted loss budgets. -/
structure SmallPairInterval (n : ℕ) where
  p : ℕ → Player → ℝ
  x : ℕ → Player → ℝ
  adv : ℕ → Player → ℝ
  err : ℕ → Player → ℝ
  pNonneg : ∀ t < n, ∀ i, 0 ≤ p t i
  hUpper : ∀ t < n, p t 0 < 0.0001
  x1Lower : ∀ t ≤ n, -smallE ≤ x t 1
  x3Lower : ∀ t ≤ n, -smallE ≤ x t 3
  x2Lower : ∀ t ≤ n, -0.000102 ≤ x t 2
  x2Upper : ∀ t ≤ n, x t 2 ≤ 1.005
  smallCore : ∀ t ≤ n, x t 1 < 0.00003 ∨ x t 2 < 0.00003 ∨
    x t 3 < 0.00003 ∨ x t 4 < 0.00003
  mixErr : ∀ t < n, ∀ i, err t i = -(p t i * adv t i)
  negBudget : ∀ i, (∑ t ∈ Ico 0 n, max (-err t i) 0) ≤ 60 * smallE
  absBudget : ∀ i, i ≠ 0 → (∑ t ∈ Ico 0 n, |err t i|) ≤ 3000 * smallE
  activityUpper : (∑ t ∈ Ico 0 n,
    (p t 0 + p t 1 + p t 2 + p t 3 + p t 4)) ≤ 7
  activityLower : 2 ≤ ∑ t ∈ Ico 0 n,
    (p t 0 + p t 1 + p t 2 + p t 3 + p t 4)
  dateFacts : ∀ t < n, x t 3 ≤ 0.002 → 0.015 / 2 ≤ x t 4 →
    SmallPairDateFacts (p t) (x t) (x (t + 1)) (adv t) (err t)

namespace SmallPairInterval

variable {n : ℕ} (d : SmallPairInterval n)

def P (a b : ℕ) (i : Player) : ℝ := ∑ t ∈ Ico a b, d.p t i
def L (a b : ℕ) (i : Player) : ℝ := ∑ t ∈ Ico a b, |d.err t i|
def activity (a b : ℕ) : ℝ :=
  ∑ t ∈ Ico a b, (d.p t 0 + d.p t 1 + d.p t 2 + d.p t 3 + d.p t 4)

theorem P_nonneg (a b : ℕ) (hb : b ≤ n) (i : Player) : 0 ≤ d.P a b i := by
  apply sum_nonneg
  intro t ht
  exact d.pNonneg t ((mem_Ico.mp ht).2.trans_le hb) i

theorem L_nonneg (a b : ℕ) (i : Player) : 0 ≤ d.L a b i := by
  exact sum_nonneg fun _ _ ↦ abs_nonneg _

theorem P_mono {a b c d' : ℕ} (hca : c ≤ a) (hbd : b ≤ d') (hd' : d' ≤ n)
    (i : Player) : d.P a b i ≤ d.P c d' i := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    exact mem_Ico.mpr ⟨hca.trans (mem_Ico.mp ht).1, (mem_Ico.mp ht).2.trans_le hbd⟩
  · intro t ht _
    exact d.pNonneg t ((mem_Ico.mp ht).2.trans_le hd') i

theorem L_bound {a b : ℕ} (hb : b ≤ n) {i : Player} (hi : i ≠ 0) :
    d.L a b i ≤ 3000 * smallE := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (d.absBudget i hi)
  · intro t ht
    exact mem_Ico.mpr ⟨Nat.zero_le t, (mem_Ico.mp ht).2.trans_le hb⟩
  · exact fun _ _ _ ↦ abs_nonneg _

theorem activity_bound {a b : ℕ} (hb : b ≤ n) : d.activity a b ≤ 7 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) d.activityUpper
  · intro t ht
    exact mem_Ico.mpr ⟨Nat.zero_le t, (mem_Ico.mp ht).2.trans_le hb⟩
  · intro t ht _
    have htn := (mem_Ico.mp ht).2
    linarith only [d.pNonneg t htn 0, d.pNonneg t htn 1, d.pNonneg t htn 2,
      d.pNonneg t htn 3, d.pNonneg t htn 4]

/-- Bounding participation over an arbitrary subset by the common loss budget. -/
theorem premium_bound {S : Finset ℕ} (hS : S ⊆ Ico 0 n)
    (i : Player) {a : ℝ} (_ha : 0 ≤ a) (hprem : ∀ t ∈ S, a ≤ d.adv t i) :
    a * (∑ t ∈ S, d.p t i) ≤ 60 * smallE := by
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ S, max (-d.err t i) 0 := sum_le_sum ?_
    _ ≤ ∑ t ∈ Ico 0 n, max (-d.err t i) 0 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ le_max_right _ _)
    _ ≤ 60 * smallE := d.negBudget i
  · intro t ht
    have htn := (mem_Ico.mp (hS ht)).2
    have hmul := mul_le_mul_of_nonneg_right (hprem t ht) (d.pNonneg t htn i)
    rw [d.mixErr t htn i]
    simp only [neg_neg]
    exact le_trans (by simpa only [mul_comm] using hmul) (le_max_left _ _)

theorem interval_premium {a b : ℕ} (hb : b ≤ n) (i : Player) {r : ℝ}
    (hr : 0 ≤ r) (hprem : ∀ t ∈ Ico a b, r ≤ d.adv t i) :
    r * d.P a b i ≤ 60 * smallE :=
  d.premium_bound (fun t ht ↦ mem_Ico.mpr ⟨Nat.zero_le t, (mem_Ico.mp ht).2.trans_le hb⟩)
    i hr hprem

theorem activity_eq (a b : ℕ) : d.activity a b =
    d.P a b 0 + d.P a b 1 + d.P a b 2 + d.P a b 3 + d.P a b 4 := by
  simp only [activity, P, sum_add_distrib]

theorem P_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (i : Player) :
    d.P a c i = d.P a b i + d.P b c i := by
  unfold P
  rw [sum_Ico_consecutive _ hab hbc]

/-- A telescoping identity on a backward interval. -/
private theorem telescope (x : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ t ∈ Ico a b, (x (t+1) - x t)) = x b - x a := by
  rw [sum_Ico_eq_sub _ hab]
  simp only [sum_range_sub]
  ring

/-- A lower bound for a recursion with clipping from above. -/
private theorem clipped_lower (z h l : ℕ → ℝ) (C z₀ : ℝ) (k : ℕ)
    (hz : z₀ ≤ z 0)
    (hh : ∀ t < k, 0 ≤ h t) (hl : ∀ t < k, 0 ≤ l t)
    (hrow : ∀ t < k, min (z t) C + h t - l t ≤ z (t+1)) :
    min C (z₀ + ∑ t ∈ Ico 0 k, h t) - (∑ t ∈ Ico 0 k, l t) ≤ z k := by
  induction k with
  | zero => simp [min_le_of_right_le hz]
  | succ k ih =>
    have hi := ih (fun t ht ↦ hh t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hl t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hrow t (Nat.lt_succ_of_lt ht))
    have hL : 0 ≤ ∑ t ∈ Ico 0 k, l t :=
      sum_nonneg fun t ht ↦ hl t ((mem_Ico.mp ht).2.trans (Nat.lt_succ_self _))
    have hmin : min C (z₀ + ∑ t ∈ Ico 0 k, h t) - (∑ t ∈ Ico 0 k, l t) ≤
        min (z k) C := by
      apply le_min hi
      linarith only [min_le_left C (z₀ + ∑ t ∈ Ico 0 k, h t), hL]
    rw [sum_Ico_succ_top (Nat.zero_le k), sum_Ico_succ_top (Nat.zero_le k)]
    have hplus : min C (z₀ + ∑ t ∈ Ico 0 k, h t + h k) ≤
        min C (z₀ + ∑ t ∈ Ico 0 k, h t) + h k := by
      by_cases ht : z₀ + ∑ t ∈ Ico 0 k, h t ≤ C
      · rw [min_eq_right ht]
        exact min_le_right _ _
      · rw [min_eq_left (le_of_lt (lt_of_not_ge ht))]
        linarith only [hh k (Nat.lt_succ_self _),
          min_le_left C (z₀ + ∑ t ∈ Ico 0 k, h t + h k)]
    rw [← add_assoc]
    linarith only [hmin, hplus, hrow k (Nat.lt_succ_self _)]

/-- The cut after the final date satisfying a predicate, or cut zero. -/
private theorem last_cut (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ∃ b ≤ k, (b = 0 ∨ P (b - 1)) ∧ ∀ t < k, P t → t < b := by
  induction k with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, fun t ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  | succ k ih =>
    by_cases hk : P k
    · exact ⟨k+1, le_rfl, Or.inr (by simpa using hk), fun _ ht _ ↦ ht⟩
    · obtain ⟨b, hb, hbP, hafter⟩ := ih
      refine ⟨b, hb.trans (Nat.le_succ _), hbP, ?_⟩
      intro t ht hP
      have htt : t < k := by
        by_contra! hge
        have : t = k := by omega
        exact hk (this ▸ hP)
      exact hafter t htt hP

/-- First cut satisfying a predicate in a specified half-open interval. -/
private theorem first_cut (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) (hab : a ≤ b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ (c = b ∨ P c) ∧ ∀ t ∈ Ico a c, ¬P t := by
  classical
  by_cases hex : ∃ t, a ≤ t ∧ t < b ∧ P t
  · let c := Nat.find hex
    have hc := Nat.find_spec hex
    refine ⟨c, hc.1, hc.2.1.le, Or.inr hc.2.2, ?_⟩
    intro t ht htP
    exact (Nat.find_min hex (mem_Ico.mp ht).2) ⟨(mem_Ico.mp ht).1,
      (mem_Ico.mp ht).2.trans hc.2.1, htP⟩
  · refine ⟨b, hab, le_rfl, Or.inl rfl, ?_⟩
    intro t ht htP
    exact hex ⟨t, (mem_Ico.mp ht).1, (mem_Ico.mp ht).2, htP⟩


/-- Every proper input cut of this prefix obeys the induction bounds. -/
def Good (k : ℕ) : Prop := ∀ t < k, d.x t 3 ≤ 0.002 ∧ 0.015 / 2 ≤ d.x t 4

theorem facts {k t : ℕ} (hk : k ≤ n) (hg : d.Good k) (ht : t < k) :
    SmallPairDateFacts (d.p t) (d.x t) (d.x (t+1)) (d.adv t) (d.err t) :=
  d.dateFacts t (ht.trans_le hk) (hg t ht).1 (hg t ht).2

theorem fourth_participation {k : ℕ} (hk : k ≤ n) (hg : d.Good k) :
    d.P 0 k 4 ≤ 20000 * smallE := by
  have hh := d.interval_premium (a := 0) hk (4 : Player) (show (0 : ℝ) ≤ 0.003 by norm_num)
    (fun t ht ↦ (d.facts hk hg (mem_Ico.mp ht).2).prem4)
  norm_num [smallE, highError] at hh ⊢
  linarith only [hh]

theorem low_second_participation {S : Finset ℕ} {k : ℕ} (hk : k ≤ n) (hg : d.Good k)
    (hS : S ⊆ Ico 0 k) (hlow : ∀ t ∈ S, d.x t 2 ≤ 0.015/8) :
    (∑ t ∈ S, d.p t 0) ≤ 300000 * smallE := by
  have hh := d.premium_bound (fun t ht ↦ mem_Ico.mpr
    ⟨Nat.zero_le t, (mem_Ico.mp (hS ht)).2.trans_le hk⟩) (0 : Player)
    (show (0 : ℝ) ≤ 0.0002 by norm_num) (fun t ht ↦
      (d.facts hk hg (mem_Ico.mp (hS ht)).2).low2prem0 (hlow t ht))
  norm_num [smallE, highError] at hh ⊢
  linarith only [hh]

theorem first_clipped_bound {k : ℕ} (hk : k ≤ n) (hg : d.Good k) :
    min 1 (-smallE + d.P 0 k 0) - 3 * d.P 0 k 4 - d.L 0 k 1 ≤ d.x k 1 := by
  have hh := clipped_lower (fun t ↦ d.x t 1) (fun t ↦ d.p t 0)
    (fun t ↦ 3*d.p t 4 + |d.err t 1|) 1 (-smallE) k
    (d.x1Lower 0 (Nat.zero_le n))
    (fun t ht ↦ d.pNonneg t (ht.trans_le hk) 0)
    (fun t ht ↦ by linarith only [d.pNonneg t (ht.trans_le hk) 4, abs_nonneg (d.err t 1)])
    (fun t ht ↦ by linarith only [(d.facts hk hg ht).clip1])
  simp only [sum_add_distrib, ← mul_sum] at hh
  simp only [P, L]
  linarith only [hh]

/-- Total activity of player zero before the final low first-player output. -/
theorem low_first_cut {k : ℕ} (hk : k ≤ n) (hg : d.Good k)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.00011) :
    ∃ b ≤ k, d.P 0 b 0 ≤ a + smallE + 3 * (20000 * smallE) + 3000 * smallE ∧
      ∀ t < k, d.x (t+1) 1 ≤ a → t < b := by
  classical
  obtain ⟨b, hb, hbP, hafter⟩ := last_cut (fun t ↦ d.x (t+1) 1 ≤ a) k
  refine ⟨b, hb, ?_, hafter⟩
  by_cases hb0 : b = 0
  · subst b
    simp only [P, Ico_self, sum_empty]
    norm_num [smallE, highError]
    linarith only [ha]
  have hPb := hbP.resolve_left hb0
  have hx : d.x b 1 ≤ a := by
    rwa [show b - 1 + 1 = b by omega] at hPb
  have hclip := d.first_clipped_bound (hb.trans hk) (fun t ht ↦ hg t (ht.trans_le hb))
  have h4 := d.fourth_participation (hb.trans hk) (fun t ht ↦ hg t (ht.trans_le hb))
  have hL := d.L_bound (a := 0) (hb.trans hk) (show (1 : Player) ≠ 0 by decide)
  have hmin : min 1 (-smallE + d.P 0 b 0) ≤ a + 3*(20000*smallE)+3000*smallE := by
    linarith only [hclip, hx, h4, hL]
  have hconst : a + 3*(20000*smallE)+3000*smallE < 1 := by
    norm_num [smallE, highError]
    linarith only [ha']
  by_cases hh : -smallE + d.P 0 b 0 ≤ 1
  · rw [min_eq_right hh] at hmin
    linarith only [hmin]
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hh))] at hmin
    linarith only [hmin, hconst]

theorem third_upper {k : ℕ} (hk : k ≤ n) (hg : d.Good k)
    (hx₀ : d.x 0 3 ≤ 0.001) : d.x k 3 < 0.002 := by
  classical
  have h4 := d.fourth_participation hk hg
  have hL := d.L_bound (a := 0) hk (show (3 : Player) ≠ 0 by decide)
  let S := (Ico 0 k).filter (fun t ↦ 0.001 < d.x (t+1) 3)
  let U := (Ico 0 k).filter (fun t ↦ d.x (t+1) 1 ≤ 0.00003)
  let V := (Ico 0 k).filter (fun t ↦ d.x t 2 ≤ 0.015/8)
  have hV : (∑ t ∈ V, d.p t 0) ≤ 300000*smallE :=
    d.low_second_participation hk hg (filter_subset _ _) (fun t ht ↦ (mem_filter.mp ht).2)
  obtain ⟨b,hb,hcut,hafter⟩ := d.low_first_cut hk hg
    (by norm_num : (0 : ℝ) ≤ 0.00003) (by norm_num : (0.00003 : ℝ) ≤ 0.00011)
  have hU : (∑ t ∈ U, d.p t 0) ≤ 0.00003 + smallE + 3*(20000*smallE) + 3000*smallE := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hcut
    · intro t ht
      have hmem := mem_filter.mp ht
      exact mem_Ico.mpr ⟨Nat.zero_le _, hafter t (mem_Ico.mp hmem.1).2 hmem.2⟩
    · intro t ht _
      exact d.pNonneg _ ((mem_Ico.mp ht).2.trans_le (hb.trans hk)) 0
  have hclass (t : ℕ) (ht : t < k) (hbig : 0.001 < d.x (t+1) 3) :
      d.x t 2 ≤ 0.015/8 ∨ d.x (t+1) 1 ≤ 0.00003 := by
    by_cases h2 : d.x t 2 ≤ 0.015/8
    · exact Or.inl h2
    have hf := d.facts hk hg ht
    have hp4local : d.p t 4 ≤ 20000*smallE := by
      refine le_trans ?_ h4
      unfold P
      exact single_le_sum (fun j hj ↦
        d.pNonneg j ((mem_Ico.mp hj).2.trans_le hk) 4) (mem_Ico.mpr ⟨Nat.zero_le t,ht⟩)
    have h3small : d.p t 3 < 0.015/100 := by
      by_contra! hn
      have hh := hf.p3large hn
      have hH := d.hUpper t (ht.trans_le hk)
      norm_num [smallE,highError] at hp4local hh
      linarith only [hh, hp4local, hH, hbig]
    have hy2 := hf.y2large h3small (lt_of_not_ge h2)
    have hcore := d.smallCore (t+1) ((Nat.succ_le_of_lt ht).trans hk)
    refine Or.inr ?_
    rcases hcore with h | h | h | h
    · exact h.le
    · linarith only [h,hy2]
    · linarith only [h,hbig]
    · linarith only [h,hf.y4]
  have hS : (∑ t ∈ S, d.p t 0) < 0.000031 := by
    have hh : (∑ t ∈ S, d.p t 0) ≤ (∑ t ∈ U, d.p t 0) + ∑ t ∈ V, d.p t 0 := by
      simp only [S,U,V,sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro t ht
      have htn := (mem_Ico.mp ht).2
      have hnon := d.pNonneg t (htn.trans_le hk) 0
      by_cases h3 : 0.001 < d.x (t+1) 3
      · rcases hclass t htn h3 with h2 | h1
        · simp only [ite_eq_left h2, ite_eq_left h3]
          split_ifs <;> linarith only [hnon]
        · simp only [ite_eq_left h1, ite_eq_left h3]
          split_ifs <;> linarith only [hnon]
      · simp only [ite_eq_right h3]
        split_ifs <;> linarith only [hnon]
    norm_num [smallE,highError] at hU hV
    linarith only [hh,hU,hV]
  have hrow : ∀ t ∈ Ico 0 k,
      max (d.x (t+1) 3) 0.001 - max (d.x t 3) 0.001 ≤
        4*d.p t 4 + 20*(if 0.001 < d.x (t+1) 3 then d.p t 0 else 0) + |d.err t 3| := by
    intro t ht
    have htn := (mem_Ico.mp ht).2
    by_cases hy : 0.001 < d.x (t+1) 3
    · rw [max_eq_left hy.le, ite_eq_left hy]
      have hpos := (d.facts hk hg htn).positive3
      have hmax : max (d.x t 3) 0 ≤ max (d.x t 3) 0.001 := max_le
        (le_max_left _ _) (le_trans (by norm_num) (le_max_right _ _))
      linarith only [hpos,hmax, le_max_left (d.x (t+1) 3) 0]
    · rw [max_eq_right (le_of_not_gt hy), ite_eq_right hy]
      have hnon := d.pNonneg t (htn.trans_le hk) 4
      linarith only [le_max_right (d.x t 3) 0.001, hnon, abs_nonneg (d.err t 3)]
  have hs := sum_le_sum hrow
  rw [telescope (fun t ↦ max (d.x t 3) 0.001) (Nat.zero_le k)] at hs
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter] at hs
  change max (d.x k 3) 0.001 - max (d.x 0 3) 0.001 ≤
    4 * d.P 0 k 4 + 20 * (∑ t ∈ S, d.p t 0) + d.L 0 k 3 at hs
  rw [max_eq_right hx₀] at hs
  norm_num [smallE,highError] at h4 hL
  linarith only [hs,hS,h4,hL,le_max_left (d.x k 3) 0.001]

theorem zero_participation {k : ℕ} (hk : k ≤ n) (hg : d.Good k)
    (hx₀ : d.x 0 3 ≤ 0.001) : d.P 0 k 0 < 0.000213 := by
  classical
  have h4 := d.fourth_participation hk hg
  obtain ⟨b,hbk,hb0,hbafter⟩ := d.low_first_cut hk hg
    (by norm_num : (0 : ℝ) ≤ 0.00011) (by norm_num : (0.00011 : ℝ) ≤ 0.00011)
  have hb0' : d.P 0 b 0 < 0.000111 := by
    norm_num [smallE,highError] at hb0
    linarith only [hb0]
  have hp1 : d.P b k 1 ≤ 6000000*smallE := by
    have hprem : ∀ t ∈ Ico b k, 0.00001 ≤ d.adv t 1 := by
      intro t ht
      have htm := mem_Ico.mp ht
      apply (d.facts hk hg htm.2).high1prem
      by_contra! hn
      exact (not_lt_of_ge htm.1) (hbafter t htm.2 hn)
    have hh := d.interval_premium hk 1 (by norm_num : (0 : ℝ) ≤ 0.00001) hprem
    norm_num [smallE,highError] at hh ⊢
    linarith only [hh]
  obtain ⟨c,hbc,hck,hcP,hcbefore⟩ := first_cut (fun t ↦ d.x t 2 ≤ 0.015/16) b k hbk
  have hp2 : d.P b c 2 ≤ 20000000*smallE := by
    have hprem : ∀ t ∈ Ico b c, 0.000003 ≤ d.adv t 2 := by
      intro t ht
      exact (d.facts hk hg ((mem_Ico.mp ht).2.trans_le hck)).high2prem
        (lt_of_not_ge (hcbefore t ht))
    have hh := d.interval_premium (hck.trans hk) 2 (by norm_num : (0 : ℝ) ≤ 0.000003) hprem
    norm_num [smallE,highError] at hh ⊢
    linarith only [hh]
  have hlowtail : ∀ t ∈ Ico c k, d.x t 2 ≤ 0.015/8 := by
    obtain ⟨j,hcj,hjk,hjP,hjbefore⟩ := first_cut (fun t ↦ 0.015/8 < d.x t 2) c k hck
    suffices hj : j = k by
      intro t ht
      rw [← hj] at ht
      exact le_of_not_gt (hjbefore t ht)
    by_contra! hj
    have hjlt : j < k := lt_of_le_of_ne hjk hj
    have hbad := hjP.resolve_left hj
    have hstart : d.x c 2 ≤ 0.015/16 :=
      hcP.resolve_left (ne_of_lt (hcj.trans_lt hjlt))
    have h0low : d.P c j 0 ≤ 300000*smallE := by
      apply d.low_second_participation hk hg (S := Ico c j)
        (fun t ht ↦ mem_Ico.mpr ⟨Nat.zero_le _, (mem_Ico.mp ht).2.trans_le hjk⟩)
      exact fun t ht ↦ le_of_not_gt (hjbefore t ht)
    have hrows : ∀ t ∈ Ico c j,
        max (d.x (t+1) 2) 0 - max (d.x t 2) 0 ≤
          (d.p t 1+d.p t 4)/4+2*d.p t 0+|d.err t 2| := by
      intro t ht
      have hh := (d.facts hk hg ((mem_Ico.mp ht).2.trans_le hjk)).positive2
      linarith only [hh]
    have hs := sum_le_sum hrows
    rw [telescope (fun t ↦ max (d.x t 2) 0) hcj] at hs
    simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum] at hs
    change max (d.x j 2) 0 - max (d.x c 2) 0 ≤
      (d.P c j 1 + d.P c j 4) * (4:ℝ)⁻¹ + 2*d.P c j 0 + d.L c j 2 at hs
    have hp1' := (d.P_mono hbc hjk hk 1).trans hp1
    have hp4' := (d.P_mono (Nat.zero_le c) hjk hk 4).trans h4
    have hL := d.L_bound (a := c) (hjk.trans hk) (show (2 : Player) ≠ 0 by decide)
    have hstartmax : max (d.x c 2) 0 ≤ 0.015/16 := max_le hstart (by norm_num)
    norm_num [smallE,highError] at hp1' hp4' h0low hL hs
    linarith only [hs,hp1',hp4',h0low,hL,hstartmax,le_max_left (d.x j 2) 0,hbad]
  have hp0tail : d.P c k 0 ≤ 300000*smallE :=
    d.low_second_participation hk hg (S := Ico c k)
      (fun t ht ↦ mem_Ico.mpr ⟨Nat.zero_le _, (mem_Ico.mp ht).2⟩) hlowtail
  have hp0mid : d.P b c 0 < 0.000101 := by
    have hrows : ∀ t ∈ Ico b c, (20-0.002)*d.p t 0 -
        (1+0.002)*(d.p t 1+d.p t 2) - 0.002*d.p t 4 - |d.err t 3| ≤
        d.x (t+1) 3-d.x t 3 :=
      fun t ht ↦ (d.facts hk hg ((mem_Ico.mp ht).2.trans_le hck)).drift3low
    have hs := sum_le_sum hrows
    rw [telescope (fun t ↦ d.x t 3) hbc] at hs
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hs
    change (20-0.002)*d.P b c 0 - (1+0.002)*(d.P b c 1+d.P b c 2) -
      0.002*d.P b c 4 - d.L b c 3 ≤ d.x c 3 - d.x b 3 at hs
    have h3up := d.third_upper (hck.trans hk) (fun t ht ↦ hg t (ht.trans_le hck)) hx₀
    have h3low := d.x3Lower b (hbk.trans hk)
    have hp1' := (d.P_mono (le_refl b) hck hk 1).trans hp1
    have hp4' := (d.P_mono (Nat.zero_le b) hck hk 4).trans h4
    have hL := d.L_bound (a := b) (hck.trans hk) (show (3 : Player) ≠ 0 by decide)
    norm_num [smallE,highError] at hp1' hp4' hp2 hL h3low
    linarith only [hs,hp1',hp4',hp2,hL,h3low,h3up]
  have hsplit1 := d.P_split 0 b k (Nat.zero_le b) hbk (0 : Player)
  have hsplit2 := d.P_split b c k hbc hck (0 : Player)
  norm_num [smallE,highError] at hp0tail
  linarith only [hsplit1,hsplit2,hb0',hp0mid,hp0tail]

theorem first_second_participation {k : ℕ} (hk : k ≤ n) (hg : d.Good k)
    (hx₀ : d.x 0 3 ≤ 0.001) : d.P 0 k 1 + d.P 0 k 2 < 0.0053 := by
  have h0 := d.zero_participation hk hg hx₀
  have h4 := d.fourth_participation hk hg
  have hL := d.L_bound (a := 0) hk (show (3 : Player) ≠ 0 by decide)
  have hrows : ∀ t ∈ Ico 0 k, d.x (t+1) 3 - d.x t 3 ≤
      smallE*(d.p t 0+d.p t 1+d.p t 2+d.p t 3+d.p t 4) -
      (1-0.0001)*(d.p t 1+d.p t 2)+4*d.p t 4+20*d.p t 0+|d.err t 3| :=
    fun t ht ↦ (d.facts hk hg (mem_Ico.mp ht).2).drift3high
  have hs := sum_le_sum hrows
  rw [telescope (fun t ↦ d.x t 3) (Nat.zero_le k)] at hs
  -- Keep the activity sum grouped before distributing the pair.
  have hsum : (∑ t ∈ Ico 0 k,
    (smallE*(d.p t 0+d.p t 1+d.p t 2+d.p t 3+d.p t 4) -
      (1-0.0001)*(d.p t 1+d.p t 2)+4*d.p t 4+20*d.p t 0+|d.err t 3|)) =
      smallE*d.activity 0 k -(1-0.0001)*(d.P 0 k 1+d.P 0 k 2) +
      4*d.P 0 k 4+20*d.P 0 k 0+d.L 0 k 3 := by
    simp only [activity,P,L,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [hsum] at hs
  have hact := mul_le_mul_of_nonneg_left (d.activity_bound (a := 0) hk)
    (by norm_num [smallE,highError] : 0 ≤ smallE)
  have h3low := d.x3Lower k hk
  norm_num [smallE,highError] at hs hact hL h4 h3low
  linarith only [hs,hact,h0,h4,hL,h3low,hx₀]

theorem fourth_lower {k : ℕ} (hk : k ≤ n) (hg : d.Good k)
    (hx₀ : d.x 0 3 ≤ 0.001) (hx₄ : 0.015 ≤ d.x 0 4) :
    0.015/2 < d.x k 4 := by
  have h12 := d.first_second_participation hk hg hx₀
  have hh := clipped_lower (fun t ↦ d.x t 4) (fun _ ↦ 0)
    (fun t ↦ 1.015*d.p t 2+|d.err t 4|) 0.015 0.015 k hx₄
    (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by linarith only [d.pNonneg t (ht.trans_le hk) 2,abs_nonneg (d.err t 4)])
    (fun t ht ↦ by linarith only [(d.facts hk hg ht).clip4])
  simp only [sum_const_zero, add_zero, min_self, sum_add_distrib, ← mul_sum] at hh
  change 0.015 - (1.015*d.P 0 k 2 + d.L 0 k 4) ≤ d.x k 4 at hh
  have hL := d.L_bound (a := 0) hk (show (4 : Player) ≠ 0 by decide)
  have hp1 := d.P_nonneg 0 k hk 1
  norm_num [smallE,highError] at hL
  linarith only [hh,hL,h12,hp1]

/-- Preservation for every finite prefix, by the first failed cut argument. -/
theorem all_good (hx₀ : d.x 0 3 ≤ 0.001) (hx₄ : 0.015 ≤ d.x 0 4) :
    d.Good n := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hg : d.Good k := fun t ht ↦ ih t ht (ht.trans hk)
    exact ⟨(d.third_upper hk.le hg hx₀).le,(d.fourth_lower hk.le hg hx₀ hx₄).le⟩

theorem contradiction (hx₀ : d.x 0 3 ≤ 0.001) (hx₄ : 0.015 ≤ d.x 0 4) :
    False := by
  have hg := d.all_good hx₀ hx₄
  have h0 := d.zero_participation le_rfl hg hx₀
  have h4 := d.fourth_participation le_rfl hg
  have h12 := d.first_second_participation le_rfl hg hx₀
  have hact := d.activityLower
  change 2 ≤ d.activity 0 n at hact
  rw [d.activity_eq] at hact
  have h3 : 1.9 < d.P 0 n 3 := by
    norm_num [smallE,highError] at h4
    linarith only [hact,h0,h4,h12]
  have hrows : ∀ t ∈ Ico 0 n, d.x (t+1) 2 - d.x t 2 ≤
      0.000102*(d.p t 0+d.p t 1+d.p t 2+d.p t 3+d.p t 4) -
      (1-0.0001)*d.p t 3+(d.p t 1+d.p t 4)/4+2*d.p t 0+|d.err t 2| :=
    fun t ht ↦ (d.facts le_rfl hg (mem_Ico.mp ht).2).drift2high
  have hs := sum_le_sum hrows
  rw [telescope (fun t ↦ d.x t 2) (Nat.zero_le n)] at hs
  have hsum : (∑ t ∈ Ico 0 n,
    (0.000102*(d.p t 0+d.p t 1+d.p t 2+d.p t 3+d.p t 4) -
      (1-0.0001)*d.p t 3+(d.p t 1+d.p t 4)/4+2*d.p t 0+|d.err t 2|)) =
    0.000102*d.activity 0 n - (1-0.0001)*d.P 0 n 3 +
    (d.P 0 n 1+d.P 0 n 4)/4+2*d.P 0 n 0+d.L 0 n 2 := by
    simp only [activity,P,L,sum_sub_distrib,sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum]
  rw [hsum] at hs
  have hact7 := d.activityUpper
  change d.activity 0 n ≤ 7 at hact7
  have hL := d.L_bound (a := 0) le_rfl (show (2 : Player) ≠ 0 by decide)
  have hp2 := d.P_nonneg 0 n le_rfl 2
  have hx0 := d.x2Upper 0 (Nat.zero_le _)
  have hxn := d.x2Lower n le_rfl
  norm_num [smallE,highError] at hL h4
  linarith only [hs,hact7,h3,h0,h4,h12,hL,hp2,hx0,hxn]

#print axioms contradiction
end SmallPairInterval

/-- The scalar one-date calculations feeding the finite interval induction.
The two-price bound uses \(H<10^{-4}\) and \(\beta<0.000102\) to relax
the earlier linking inequality. -/
theorem small_pair_date_facts
    {p x y w q adv err o : Player → ℝ} {m : ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hh : p 0 < 0.0001)
    (ho : ∀ i, 0 ≤ o i ∧ o i ≤ 1)
    (hom2 : 1/300 ≤ o 2)
    (ou1 : 1-p 2-p 3-p 4 ≤ o 1)
    (ou2 : 1-p 1-p 3-p 4 ≤ o 2)
    (ou3 : 1-p 1-p 2-p 4 ≤ o 3)
    (ou4 : 1-p 1-p 2-p 3 ≤ o 4)
    (hm : m ≤ p 1+p 2+p 3+p 4)
    (hx2 : -0.000102 ≤ x 2) (hx3l : -smallE ≤ x 3)
    (hy2 : -0.000102 ≤ y 2)
    (hx3 : x 3 ≤ 0.002) (hx4 : 0.015/2 ≤ x 4)
    (hd : x 4 ≤ 12*x 0 + 2*x 2 + 0.0003041)
    (w1 : w 1 = (1-p 0)*(o 1*x 1+4*p 2+2*p 3-p 4)+2*p 0)
    (w2 : w 2 = (1-p 0)*(o 2*x 2+(p 1+p 4)/4-p 3)+p 0*(1+0.005*o 2))
    (w3 : w 3 = (1-p 0)*(o 3*x 3-p 1-p 2+4*p 4)+20*p 0)
    (w4 : w 4 = (1-p 0)*(o 4*x 4+2*p 1-p 2+4*p 3)+2*p 0)
    (q1 : q 1 = p 0) (q3 : q 3 = p 0+8*(1-p 0)*p 4) (q4 : q 4 = p 0)
    (a0 : adv 0 = (1-m)*x 0-0.01*m)
    (a2 : adv 2 = o 2*((1-p 0)*x 2+0.005*p 0))
    (ha : ∀ i, adv i = w i-q i)
    (hy : ∀ i, y i = w i+err i)
    (he : ∀ i, err i = -(p i*adv i))
    (hreg : ∀ i, p i*adv i ≤ smallE)
    (hreg3 : -adv 3 ≤ 300*smallE)
    (he2 : |err 2| ≤ 3000*smallE) :
    SmallPairDateFacts p x y adv err := by
  let g : ℝ := 1-p 0
  have hg : g = 1-p 0 := rfl
  have hg0 : 0 ≤ g := by linarith only [hg, (hp 0).2]
  have hg1 : g ≤ 1 := by linarith only [hg, (hp 0).1]
  have hg9999 : 0.9999 < g := by linarith only [hg, hh]
  change w 1 = g*(o 1*x 1+4*p 2+2*p 3-p 4)+2*p 0 at w1
  change w 2 = g*(o 2*x 2+(p 1+p 4)/4-p 3)+p 0*(1+0.005*o 2) at w2
  change w 3 = g*(o 3*x 3-p 1-p 2+4*p 4)+20*p 0 at w3
  change w 4 = g*(o 4*x 4+2*p 1-p 2+4*p 3)+2*p 0 at w4
  change q 3 = p 0+8*g*p 4 at q3
  change adv 2 = o 2*(g*x 2+0.005*p 0) at a2
  have hErrLower (i : Player) : -smallE ≤ err i := by linarith only [he i, hreg i]
  have hmix (i : Player) : y i-q i = (1-p i)*adv i := by
    nlinarith only [ha i, hy i, he i]
  have hunitProd (i : Player) : 0 ≤ g*o i ∧ g*o i ≤ 1 := by
    refine ⟨mul_nonneg hg0 (ho i).1, ?_⟩
    simpa using mul_le_mul hg1 (ho i).2 (ho i).1 (by norm_num : (0 : ℝ) ≤ 1)
  have hoMulUpper (i : Player) : g*o i*x i ≤ max (x i) 0 := by
    calc
      _ ≤ g*o i*max (x i) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hunitProd i).1
      _ ≤ 1*max (x i) 0 := mul_le_mul_of_nonneg_right (hunitProd i).2 (le_max_right _ _)
      _ = _ := one_mul _
  have hpos3 : o 3*x 3 ≤ 0.002 := by
    have h1 := mul_le_mul_of_nonneg_left hx3 (ho 3).1
    have h2 := mul_le_mul_of_nonneg_right (ho 3).2 (by norm_num : (0 : ℝ) ≤ 0.002)
    linarith only [h1,h2]
  have ha3eq : adv 3 = g*(o 3*x 3-p 1-p 2-4*p 4)+19*p 0 := by
    rw [ha,w3,q3]
    ring
  have hpSmall : p 1+p 2+4*p 4 < 0.004 := by
    by_contra! hn
    have hh1 := mul_le_mul_of_nonneg_left
      (show o 3*x 3-p 1-p 2-4*p 4 ≤ -0.002 by linarith only [hpos3,hn]) hg0
    norm_num [smallE,highError] at hreg3
    nlinarith only [ha3eq,hreg3,hh1,hh,hg9999]
  have hp2small : p 2 < 0.004 := by linarith only [hpSmall, (hp 1).1, (hp 4).1]
  have hp14small : p 1+p 4 < 0.004 := by linarith only [hpSmall, (hp 2).1, (hp 4).1]

  have hclip4W : min (x 4) 0.015 - 1.015*p 2 ≤ w 4 := by
    let c := min (x 4) 0.015
    have hc0 : 0 ≤ c := le_min (le_trans (by norm_num) hx4) (by norm_num)
    have hcLe : c ≤ 0.015 := min_le_right _ _
    have hcx : c ≤ x 4 := min_le_left _ _
    have hh1 := mul_le_mul_of_nonneg_left hcx (ho 4).1
    have hh2 := mul_le_mul_of_nonneg_right ou4 hc0
    have hh3 := mul_le_mul_of_nonneg_right hcLe (hp 2).1
    have hh4 := mul_le_mul_of_nonneg_right hcLe (hp 1).1
    have hh5 := mul_le_mul_of_nonneg_right hcLe (hp 3).1
    have hraw : c - 1.015*p 2 ≤ o 4*x 4+2*p 1-p 2+4*p 3 := by
      nlinarith only [hh1,hh2,hh3,hh4,hh5,(hp 1).1,(hp 3).1]
    have hh6 := mul_le_mul_of_nonneg_left hraw hg0
    have hh7 := mul_le_mul_of_nonneg_right hcLe (hp 0).1
    have hh8 := mul_le_mul_of_nonneg_right hg1 (hp 2).1
    change c - 1.015*p 2 ≤ w 4
    nlinarith only [hh6,hh7,hh8,w4,hg,(hp 0).1]
  have hclip1W : min (x 1) 1+p 0-3*p 4 ≤ w 1 := by
    let c := min (x 1) 1
    have hcLe : c ≤ 1 := min_le_right _ _
    have hcx : c ≤ x 1 := min_le_left _ _
    have hh1 := mul_le_mul_of_nonneg_left hcx (ho 1).1
    have hraw : c - 2*p 4 ≤ o 1*x 1+4*p 2+2*p 3-p 4 := by
      by_cases hc0 : 0 ≤ c
      · have hh2 := mul_le_mul_of_nonneg_right ou1 hc0
        have hh3 := mul_le_mul_of_nonneg_right hcLe (hp 2).1
        have hh4 := mul_le_mul_of_nonneg_right hcLe (hp 3).1
        have hh5 := mul_le_mul_of_nonneg_right hcLe (hp 4).1
        nlinarith only [hh1,hh2,hh3,hh4,hh5,(hp 2).1,(hp 3).1]
      · have hh2 := mul_le_mul_of_nonpos_right (ho 1).2 (le_of_lt (lt_of_not_ge hc0))
        nlinarith only [hh1,hh2,(hp 2).1,(hp 3).1,(hp 4).1]
    have hh3 := mul_le_mul_of_nonneg_left hraw hg0
    have hh4 := mul_le_mul_of_nonneg_right hcLe (hp 0).1
    have hh5 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    change c+p 0-3*p 4 ≤ w 1
    nlinarith only [hh3,hh4,hh5,hg,w1,(hp 4).1]
  have hprem4 : 0.003 ≤ adv 4 := by
    have hc : 0.015/2 ≤ min (x 4) 0.015 := le_min hx4 (by norm_num)
    linarith only [hclip4W,hc,hp2small,hh,ha 4,q4]
  have hy4 : 0.015/6 < y 4 := by
    have hc : 0.015/2 ≤ min (x 4) 0.015 := le_min hx4 (by norm_num)
    have he4 := hErrLower 4
    norm_num [smallE,highError] at he4
    linarith only [hclip4W,hc,hp2small,hy 4,he4]

  have hlow2 : x 2 ≤ 0.015/8 → 0.0002 ≤ adv 0 := by
    intro hlow
    have hx0 : 0.00028 < x 0 := by linarith only [hd,hx4,hlow]
    have hp3small : p 3 < 0.0031 := by
      by_contra! hn
      have ho2x : o 2*x 2 ≤ 0.015/8 := by
        have h1 := mul_le_mul_of_nonneg_left hlow (ho 2).1
        have h2 := mul_le_mul_of_nonneg_right (ho 2).2
          (by norm_num : (0 : ℝ) ≤ 0.015/8)
        linarith only [h1,h2]
      have hraw : o 2*x 2+(p 1+p 4)/4-p 3 ≤ -0.000225 := by
        linarith only [ho2x,hp14small,hn]
      have h1 := mul_le_mul_of_nonneg_left hraw hg0
      have h2 := mul_le_mul_of_nonneg_left (ho 2).2 (hp 0).1
      have he2' : err 2 ≤ 3000*smallE := (le_abs_self _).trans he2
      norm_num [smallE,highError] at he2'
      nlinarith only [w2,h1,h2,hg9999,hh,hy 2,hy2,he2']
    have hmSmall : m < 0.0071 := by
      linarith only [hm,hpSmall,hp3small,(hp 4).1]
    have h1m : 0.9929 ≤ 1-m := by linarith only [hmSmall]
    have hmul := mul_le_mul h1m hx0.le (by norm_num : (0 : ℝ) ≤ 0.00028) (by linarith only [hmSmall])
    nlinarith only [a0,hmSmall,hmul]

  have hp3big : 0.015/100 ≤ p 3 → y 3 ≤ p 0+8*p 4+100*smallE/0.015 := by
    intro hp3low
    have ha3upper : adv 3 ≤ 100*smallE/0.015 := by
      by_contra! hn
      have h1 := mul_lt_mul_of_pos_left hn (lt_of_lt_of_le (by norm_num) hp3low)
      have h2 := mul_le_mul_of_nonneg_right hp3low
        (show 0 ≤ 100*smallE/0.015 by norm_num [smallE,highError])
      norm_num [smallE,highError] at h1 h2
      have h3 := hreg 3
      norm_num [smallE,highError] at h3
      linarith only [h1,h2,h3]
    have h1 := mul_le_mul_of_nonneg_left ha3upper (show 0 ≤ 1-p 3 by linarith [(hp 3).2])
    have h2 := mul_le_mul_of_nonneg_right (show 1-p 3 ≤ 1 by linarith [(hp 3).1])
      (show 0 ≤ 100*smallE/0.015 by norm_num [smallE,highError])
    have h3 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    calc
      y 3 ≤ q 3+100*smallE/0.015 := by linarith only [hmix 3,h1,h2]
      _ ≤ _ := by linarith only [q3,h3]

  have hy2large : p 3 < 0.015/100 → 0.015/8 < x 2 → 0.015/10 < y 2 := by
    intro hp3small hxlarge
    have ho2large : 0.995 < o 2 := by
      linarith only [ou2,hpSmall,hp3small,(hp 2).1,(hp 4).1]
    have h1 := mul_lt_mul_of_pos_left hxlarge (lt_trans (by norm_num) ho2large)
    have h2 := mul_lt_mul_of_pos_right ho2large (by norm_num : (0 : ℝ) < 0.015/8)
    have hraw : 0.0017 < o 2*x 2+(p 1+p 4)/4-p 3 := by
      linarith only [h1,h2,hp3small,(hp 1).1,(hp 4).1]
    have h3 := mul_lt_mul_of_pos_left hraw (lt_trans (by norm_num) hg9999)
    have h4 := mul_lt_mul_of_pos_right hg9999 (by norm_num : (0 : ℝ) < 0.0017)
    have h5 := mul_nonneg (hp 0).1 (show 0 ≤ 1+0.005*o 2 by linarith only [(ho 2).1])
    have he2' := hErrLower 2
    norm_num [smallE,highError] at he2'
    nlinarith only [w2,h3,h4,h5,hy 2,he2']

  have hpos3' : max (y 3) 0 ≤ max (x 3) 0+4*p 4+20*p 0+|err 3| := by
    have h1 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    have h2 := mul_nonneg hg0 (hp 1).1
    have h3 := mul_nonneg hg0 (hp 2).1
    apply max_le
    · nlinarith only [hoMulUpper 3,w3,hy 3,h1,h2,h3,le_abs_self (err 3)]
    · linarith only [le_max_right (x 3) 0,(hp 4).1,(hp 0).1,abs_nonneg (err 3)]
  have hhigh1 : 0.00011 < y 1 → 0.00001 ≤ adv 1 := by
    intro hhigh
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left hn.le
      (show 0 ≤ 1-p 1 by linarith only [(hp 1).2])
    have h2 := mul_le_mul_of_nonneg_right
      (show 1-p 1 ≤ 1 by linarith only [(hp 1).1]) (by norm_num : (0 : ℝ) ≤ 0.00001)
    linarith only [h1,h2,hhigh,hmix 1,q1,hh]
  have hhigh2 : 0.015/16 < x 2 → 0.000003 ≤ adv 2 := by
    intro hhigh
    have h1 := mul_lt_mul_of_pos_left hhigh (lt_trans (by norm_num) hg9999)
    have h2 := mul_lt_mul_of_pos_right hg9999 (by norm_num : (0 : ℝ) < 0.015/16)
    have hraw : 0.0009 < g*x 2+0.005*p 0 := by
      linarith only [h1,h2,(hp 0).1]
    have h3 := mul_lt_mul_of_pos_left hraw (lt_of_lt_of_le (by norm_num) hom2)
    have h4 := mul_le_mul_of_nonneg_right hom2 (by norm_num : (0 : ℝ) ≤ 0.0009)
    linarith only [a2,h3,h4]

  have hpos2' : max (y 2) 0 ≤ max (x 2) 0+(p 1+p 4)/4+2*p 0+|err 2| := by
    have h1 := mul_le_mul_of_nonneg_right hg1 (hp 1).1
    have h2 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    have h3 := mul_nonneg hg0 (hp 3).1
    have h4 := mul_le_mul_of_nonneg_left (ho 2).2 (hp 0).1
    apply max_le
    · nlinarith only [hoMulUpper 2,w2,hy 2,h1,h2,h3,h4,le_abs_self (err 2),(hp 0).1]
    · linarith only [le_max_right (x 2) 0,(hp 1).1,(hp 4).1,(hp 0).1,abs_nonneg (err 2)]

  have hold3 : 1-g*o 3 ≤ p 0+p 1+p 2+p 4 := by
    have h1 := mul_le_mul_of_nonneg_left ou3 hg0
    have h2 := mul_le_mul_of_nonneg_right hg1 (hp 1).1
    have h3 := mul_le_mul_of_nonneg_right hg1 (hp 2).1
    have h4 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    nlinarith only [h1,h2,h3,h4,hg]
  have hold2 : 1-g*o 2 ≤ p 0+p 1+p 3+p 4 := by
    have h1 := mul_le_mul_of_nonneg_left ou2 hg0
    have h2 := mul_le_mul_of_nonneg_right hg1 (hp 1).1
    have h3 := mul_le_mul_of_nonneg_right hg1 (hp 3).1
    have h4 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    nlinarith only [h1,h2,h3,h4,hg]
  have hdr3low : (20-0.002)*p 0-(1+0.002)*(p 1+p 2)-0.002*p 4-|err 3| ≤ y 3-x 3 := by
    have h1 := mul_le_mul_of_nonneg_left hx3
      (sub_nonneg.mpr (hunitProd 3).2)
    have h2 := mul_le_mul_of_nonneg_right hold3 (by norm_num : (0 : ℝ) ≤ 0.002)
    have h3 := mul_le_mul_of_nonneg_right hg1 (hp 1).1
    have h4 := mul_le_mul_of_nonneg_right hg1 (hp 2).1
    have h5 := mul_nonneg hg0 (hp 4).1
    nlinarith only [w3,hy 3,h1,h2,h3,h4,h5,neg_abs_le (err 3)]
  have hdr3high : y 3-x 3 ≤ smallE*(p 0+p 1+p 2+p 3+p 4) -
      (1-0.0001)*(p 1+p 2)+4*p 4+20*p 0+|err 3| := by
    have h1 := mul_le_mul_of_nonneg_left hx3l (sub_nonneg.mpr (hunitProd 3).2)
    have h2 := mul_le_mul_of_nonneg_right hold3 (show 0 ≤ smallE by norm_num [smallE,highError])
    have h3 := mul_le_mul_of_nonneg_right hg9999.le (hp 1).1
    have h4 := mul_le_mul_of_nonneg_right hg9999.le (hp 2).1
    have h5 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    have h6 := mul_nonneg (show 0 ≤ smallE by norm_num [smallE,highError]) (hp 3).1
    norm_num [smallE,highError] at h1 h2 h6 ⊢
    nlinarith only [w3,hy 3,h1,h2,h3,h4,h5,h6,le_abs_self (err 3)]
  have hdr2high : y 2-x 2 ≤ 0.000102*(p 0+p 1+p 2+p 3+p 4) -
      (1-0.0001)*p 3+(p 1+p 4)/4+2*p 0+|err 2| := by
    have h1 := mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr (hunitProd 2).2)
    have h2 := mul_le_mul_of_nonneg_right hold2 (by norm_num : (0 : ℝ) ≤ 0.000102)
    have h3 := mul_le_mul_of_nonneg_right hg9999.le (hp 3).1
    have h4 := mul_le_mul_of_nonneg_right hg1 (hp 1).1
    have h5 := mul_le_mul_of_nonneg_right hg1 (hp 4).1
    have h6 := mul_le_mul_of_nonneg_left (ho 2).2 (hp 0).1
    nlinarith only [w2,hy 2,h1,h2,h3,h4,h5,h6,(hp 2).1,(hp 0).1,le_abs_self (err 2)]

  exact ⟨hprem4,hy4,hlow2,by linarith only [hclip1W,hy 1,neg_abs_le (err 1)],
    by linarith only [hclip4W,hy 4,neg_abs_le (err 4)],hp3big,hy2large,
    hpos3',hhigh1,hhigh2,hpos2',hdr3low,hdr3high,hdr2high⟩

#print axioms small_pair_date_facts
end
end Cardozo
