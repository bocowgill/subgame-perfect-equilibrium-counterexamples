module

public import CardozoHighHazard
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The one-date scalar estimates preceding the high-hazard contradiction. -/

namespace Cardozo

noncomputable section

/-- Expanded waiting-versus-quitting comparisons at a live date. -/
structure PrelimRow (p x adv o : Player → ℝ) (m : ℝ) : Prop where
  pUnit : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  oUnit : ∀ i, 0 ≤ o i ∧ o i ≤ 1
  mUnit : 0 ≤ m ∧ m ≤ 1
  split2 : m = 1-o 2+p 2*o 2
  surv2 : 1-m ≤ o 2
  pLeM : ∀ i, i ≠ 0 → p i ≤ m
  ou1 : 1-p 2-p 3-p 4 ≤ o 1
  ou2 : 1-p 1-p 3-p 4 ≤ o 2
  ou3 : 1-p 1-p 2-p 4 ≤ o 3
  ou4 : 1-p 1-p 2-p 3 ≤ o 4
  a0 : adv 0 = (1-m)*x 0-0.01*m
  a1 : adv 1 = (1-p 0)*(o 1*x 1+4*p 2+2*p 3-p 4)+p 0
  a2 : adv 2 = o 2*((1-p 0)*x 2+0.005*p 0)
  a3 : adv 3 = (1-p 0)*(o 3*x 3-p 1-p 2-4*p 4)+19*p 0
  a4 : adv 4 = (1-p 0)*(o 4*x 4+2*p 1-p 2+4*p 3)+p 0
  regretQuit : ∀ i, p i*adv i ≤ highError
  regretWait : ∀ i, (1-p i)*(-adv i) ≤ highError
  x0upper : x 0 ≤ 1.01

namespace PrelimRow

variable {p x adv o : Player → ℝ} {m : ℝ} (d : PrelimRow p x adv o m)
include d

theorem low_survival_high_hazard (hm : 1-m < 1/300) :
    1-p 0 ≤ 200*highError := by
  have h1 := mul_le_mul_of_nonneg_left d.x0upper (sub_nonneg.mpr d.mUnit.2)
  have hbad : adv 0 < -0.005 := by nlinarith only [d.a0,h1,hm]
  by_contra! hn
  have h2 := mul_lt_mul_of_pos_left (show 0.005 < -adv 0 by linarith only [hbad])
    (sub_pos.mpr (show p 0 < 1 by
      have he : 0 ≤ highError := by norm_num [highError]
      linarith only [hn,he]))
  have hh := d.regretWait 0
  norm_num [highError] at hh hn
  nlinarith only [h2, hh, hn]

theorem high_survival
    (hx1 : 0.000015 ≤ x 1) (hx2 : 0.000015 ≤ x 2)
    (hx3 : 0.000015 ≤ x 3) (hx4 : 0.000015 ≤ x 4) :
    1/300 ≤ 1-m := by
  by_contra! hm
  have hh := d.low_survival_high_hazard hm
  let g := 1-p 0
  have hg : g = 1-p 0 := rfl
  have hg0 : 0 ≤ g := by linarith only [hg,(d.pUnit 0).2]
  have hgtiny : g ≤ 200*highError := hh
  norm_num [highError] at hgtiny
  have ho1x := mul_nonneg (d.oUnit 1).1 (le_trans (by norm_num) hx1)
  have ho3x := mul_nonneg (d.oUnit 3).1 (le_trans (by norm_num) hx3)
  have ho4x := mul_nonneg (d.oUnit 4).1 (le_trans (by norm_num) hx4)
  have ha1 : 0.5 ≤ adv 1 := by
    have hbound : -1 ≤ o 1*x 1+4*p 2+2*p 3-p 4 := by
      linarith only [ho1x,(d.pUnit 2).1,(d.pUnit 3).1,(d.pUnit 4).2]
    have hmul := mul_le_mul_of_nonneg_left hbound hg0
    -- Use the expanded comparison directly.
    nlinarith only [d.a1,hmul,hgtiny,hg]
  have ha3 : 0.5 ≤ adv 3 := by
    have hbound : -6 ≤ o 3*x 3-p 1-p 2-4*p 4 := by
      linarith only [ho3x,(d.pUnit 1).2,(d.pUnit 2).2,(d.pUnit 4).2]
    have hmul := mul_le_mul_of_nonneg_left hbound hg0
    nlinarith only [d.a3,hmul,hgtiny,hg]
  have ha4 : 0.5 ≤ adv 4 := by
    have hbound : -1 ≤ o 4*x 4+2*p 1-p 2+4*p 3 := by
      linarith only [ho4x,(d.pUnit 1).1,(d.pUnit 2).2,(d.pUnit 3).1]
    have hmul := mul_le_mul_of_nonneg_left hbound hg0
    nlinarith only [d.a4,hmul,hgtiny,hg]
  have hp1b : p 1 ≤ 2*highError := by
    have hmul := mul_le_mul_of_nonneg_left ha1 (d.pUnit 1).1
    linarith only [hmul,d.regretQuit 1]
  have hp3b : p 3 ≤ 2*highError := by
    have hmul := mul_le_mul_of_nonneg_left ha3 (d.pUnit 3).1
    linarith only [hmul,d.regretQuit 3]
  have hp4b : p 4 ≤ 2*highError := by
    have hmul := mul_le_mul_of_nonneg_left ha4 (d.pUnit 4).1
    linarith only [hmul,d.regretQuit 4]
  have ha2 : 0.0025*o 2 ≤ adv 2 := by
    have h1 := mul_nonneg hg0 (le_trans (by norm_num) hx2)
    have h2 : 0.0025 ≤ g*x 2+0.005*p 0 := by linarith only [h1,hg,hgtiny]
    have hmul := mul_le_mul_of_nonneg_left h2 (d.oUnit 2).1
    nlinarith only [d.a2,hmul,hg]
  have hp2ob : p 2*o 2 ≤ 400*highError := by
    have hmul := mul_le_mul_of_nonneg_left ha2 (d.pUnit 2).1
    nlinarith only [hmul,d.regretQuit 2]
  norm_num [highError] at hp1b hp3b hp4b hp2ob
  linarith only [d.split2,d.ou2,hp1b,hp3b,hp4b,hp2ob,hm]

/-- Uniform lower comparison estimates when all four core inputs are at
least a common level \(c\) between zero and one. -/
theorem premium_lower {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx1 : c ≤ x 1) (hx3 : c ≤ x 3) (hx4 : c ≤ x 4) :
    c-2*p 4 ≤ adv 1 ∧ c-(1+c)*(p 1+p 2)-(4+c)*p 4 ≤ adv 3 ∧
      c-2*p 2 ≤ adv 4 := by
  let g := 1-p 0
  have hg : g = 1-p 0 := rfl
  have hg0 : 0 ≤ g := sub_nonneg.mpr (d.pUnit 0).2
  have hg1 : g ≤ 1 := by linarith only [hg,(d.pUnit 0).1]
  have hhc := mul_le_mul_of_nonneg_right hc1 (d.pUnit 0).1
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hx1 (d.oUnit 1).1
    have h2 := mul_le_mul_of_nonneg_right d.ou1 hc0
    have h3 := mul_le_mul_of_nonneg_right hc1 (d.pUnit 2).1
    have h4 := mul_le_mul_of_nonneg_right hc1 (d.pUnit 3).1
    have h5 := mul_le_mul_of_nonneg_right hc1 (d.pUnit 4).1
    have hraw : c-2*p 4 ≤ o 1*x 1+4*p 2+2*p 3-p 4 := by
      nlinarith only [h1,h2,h3,h4,h5,(d.pUnit 2).1,(d.pUnit 3).1]
    have h6 := mul_le_mul_of_nonneg_left hraw hg0
    have h7 := mul_le_mul_of_nonneg_right hg1 (d.pUnit 4).1
    nlinarith only [h6,h7,hhc,hg,d.a1]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hx3 (d.oUnit 3).1
    have h2 := mul_le_mul_of_nonneg_right d.ou3 hc0
    have hraw : c-(1+c)*(p 1+p 2)-(4+c)*p 4 ≤ o 3*x 3-p 1-p 2-4*p 4 := by
      nlinarith only [h1,h2]
    have h3 := mul_le_mul_of_nonneg_left hraw hg0
    have hn : 0 ≤ (1+c)*(p 1+p 2) := mul_nonneg (by linarith only [hc0])
      (add_nonneg (d.pUnit 1).1 (d.pUnit 2).1)
    have hn' : 0 ≤ (4+c)*p 4 := mul_nonneg (by linarith only [hc0]) (d.pUnit 4).1
    have h4 := mul_le_mul_of_nonneg_right hg1 hn
    have h5 := mul_le_mul_of_nonneg_right hg1 hn'
    nlinarith only [h3,h4,h5,hhc,hg,d.a3,(d.pUnit 0).1]
  · have h1 := mul_le_mul_of_nonneg_left hx4 (d.oUnit 4).1
    have h2 := mul_le_mul_of_nonneg_right d.ou4 hc0
    have h3 := mul_le_mul_of_nonneg_right hc1 (d.pUnit 1).1
    have h4 := mul_le_mul_of_nonneg_right hc1 (d.pUnit 2).1
    have h5 := mul_le_mul_of_nonneg_right hc1 (d.pUnit 3).1
    have hraw : c-2*p 2 ≤ o 4*x 4+2*p 1-p 2+4*p 3 := by
      nlinarith only [h1,h2,h3,h4,h5,(d.pUnit 1).1,(d.pUnit 3).1]
    have h6 := mul_le_mul_of_nonneg_left hraw hg0
    have h7 := mul_le_mul_of_nonneg_right hg1 (d.pUnit 2).1
    nlinarith only [h6,h7,hhc,hg,d.a4]

theorem premium_two {c : ℝ} (hc : c ≤ 0.005) (hx2 : c ≤ x 2) :
    c*o 2 ≤ adv 2 := by
  have hg : 0 ≤ 1-p 0 := sub_nonneg.mpr (d.pUnit 0).2
  have hh := mul_le_mul_of_nonneg_left hx2 hg
  have hh' := mul_le_mul_of_nonneg_right hc (d.pUnit 0).1
  have hraw : c ≤ (1-p 0)*x 2+0.005*p 0 := by nlinarith only [hh,hh']
  have hm := mul_le_mul_of_nonneg_left hraw (d.oUnit 2).1
  nlinarith only [d.a2,hm]

/-- The high-input comparison and all four participation bounds used for
the global high-input bootstrap. -/
theorem prelim_high_input
    (hx1 : 0.000015 ≤ x 1) (hx2 : 0.000015 ≤ x 2)
    (hx3 : 0.000015 ≤ x 3) (hx4 : 0.000015 ≤ x 4) :
    1/300 ≤ 1-m ∧ 0.00000005 ≤ adv 2 ∧ p 2 ≤ 0.0000004 ∧
      0.00001 ≤ adv 1 ∧ 0.00001 ≤ adv 3 ∧ 0.00001 ≤ adv 4 ∧
      p 1 ≤ 0.000000002 ∧ p 3 ≤ 0.000000002 ∧ p 4 ≤ 0.000000002 := by
  have hsurv := d.high_survival hx1 hx2 hx3 hx4
  have ho2 : 1/300 ≤ o 2 := hsurv.trans d.surv2
  have hprem2 := d.premium_two (by norm_num : (0.000015 : ℝ) ≤ 0.005) hx2
  have hm2 := mul_le_mul_of_nonneg_left ho2 (by norm_num : (0 : ℝ) ≤ 0.000015)
  have hh2 : 0.00000005 ≤ adv 2 := by linarith only [hm2,hprem2]
  have hp2b : p 2 ≤ 0.0000004 := by
    have h1 := mul_le_mul_of_nonneg_left hh2 (d.pUnit 2).1
    have hr := d.regretQuit 2
    norm_num [highError] at hr
    linarith only [h1,hr]
  obtain ⟨h1,h3,h4⟩ := d.premium_lower
    (by norm_num : (0 : ℝ) ≤ 0.000015) (by norm_num : (0.000015 : ℝ) ≤ 1) hx1 hx3 hx4
  have hprem4 : 0.00001 ≤ adv 4 := by linarith only [h4,hp2b]
  have hp4b : p 4 ≤ 0.000000002 := by
    have hmul := mul_le_mul_of_nonneg_left hprem4 (d.pUnit 4).1
    have hr := d.regretQuit 4
    norm_num [highError] at hr
    linarith only [hmul,hr]
  have hprem1 : 0.00001 ≤ adv 1 := by linarith only [h1,hp4b]
  have hp1b : p 1 ≤ 0.000000002 := by
    have hmul := mul_le_mul_of_nonneg_left hprem1 (d.pUnit 1).1
    have hr := d.regretQuit 1
    norm_num [highError] at hr
    linarith only [hmul,hr]
  have hprem3 : 0.00001 ≤ adv 3 := by linarith only [h3,hp1b,hp2b,hp4b]
  have hp3b : p 3 ≤ 0.000000002 := by
    have hmul := mul_le_mul_of_nonneg_left hprem3 (d.pUnit 3).1
    have hr := d.regretQuit 3
    norm_num [highError] at hr
    linarith only [hmul,hr]
  exact ⟨hsurv,hh2,hp2b,hprem1,hprem3,hprem4,hp1b,hp3b,hp4b⟩

/-- After the bootstrap, common very high input prices force the stronger
waiting-premium estimates. -/
theorem prelim_very_high_input
    (hx1 : 0.9999985 ≤ x 1) (hx2 : 0.9999985 ≤ x 2)
    (hx3 : 0.9999985 ≤ x 3) (hx4 : 0.9999985 ≤ x 4) :
    0.99 ≤ adv 1 ∧ 0.99 ≤ adv 3 ∧ 0.99 ≤ adv 4 ∧ 0.005*o 2 ≤ adv 2 := by
  obtain ⟨_,_,hp2,_,_,_,hp1,_,hp4⟩ := d.prelim_high_input
    (by linarith only [hx1]) (by linarith only [hx2])
    (by linarith only [hx3]) (by linarith only [hx4])
  obtain ⟨h1,h3,h4⟩ := d.premium_lower
    (by norm_num : (0 : ℝ) ≤ 0.9999985) (by norm_num : (0.9999985 : ℝ) ≤ 1) hx1 hx3 hx4
  exact ⟨by linarith only [h1,hp4], by linarith only [h3,hp1,hp2,hp4],
    by linarith only [h4,hp2], d.premium_two le_rfl (by linarith only [hx2])⟩

/-- Once the global small-core condition holds, the remaining comparisons
yield the unconditional hazard and payoff bounds of (C). Here beta is
any bound at least \(v/200+360000e\), where \((1-h)v=h\). -/
theorem prelim_from_small_core_output
    {y q : Player → ℝ} {v beta : ℝ}
    (hsmall : y 1 < 0.00003 ∨ y 2 < 0.00003 ∨ y 3 < 0.00003 ∨ y 4 < 0.00003)
    (hQ : ∀ i, q i ≤ y i+highError)
    (q1 : q 1=p 0) (q2 : q 2=p 0+(1-p 0)*((p 1+p 4)/4-p 3))
    (q3 : q 3=p 0+8*(1-p 0)*p 4) (q4 : q 4=p 0)
    (hv : (1-p 0)*v=p 0) (hbeta : 0.005*v+360000*highError ≤ beta) :
    p 0 < 3/4 ∧ 1/300 ≤ 1-m ∧ -adv 0 ≤ 4*highError ∧
      (∀ i, i ≠ 0 → -adv i ≤ 300*highError) ∧
      -1200*highError ≤ x 0 ∧ -beta ≤ x 2 ∧
      -highError ≤ y 1 ∧ -highError ≤ y 3 ∧ -highError ≤ y 4 := by
  let g := 1-p 0
  have hg : g = 1-p 0 := rfl
  have hg0 : 0 ≤ g := sub_nonneg.mpr (d.pUnit 0).2
  have h12 := mul_nonneg hg0 (div_nonneg (add_nonneg (d.pUnit 1).1 (d.pUnit 4).1)
      (by norm_num : (0:ℝ) ≤ 4))
  have hp3 := mul_le_mul_of_nonneg_left (d.pUnit 3).2 hg0
  have hQ2lower : 2*p 0-1 ≤ q 2 := by nlinarith only [q2,h12,hp3,hg]
  have hQ3lower : p 0 ≤ q 3 := by
    have h3 := mul_nonneg hg0 (d.pUnit 4).1
    nlinarith only [q3,h3,hg]
  have hhigh : p 0 < 3/4 := by
    have h1 := hQ 1
    have h2 := hQ 2
    have h3 := hQ 3
    have h4 := hQ 4
    norm_num [highError] at h1 h2 h3 h4
    rcases hsmall with h|h|h|h
    · linarith only [h,h1,q1]
    · linarith only [h,h2,hQ2lower]
    · linarith only [h,h3,hQ3lower]
    · linarith only [h,h4,q4]
  have hsurv : 1/300 ≤ 1-m := by
    by_contra! hn
    have hh := d.low_survival_high_hazard hn
    norm_num [highError] at hh
    linarith only [hh,hhigh]
  have hC0 : -adv 0 ≤ 4*highError := by
    by_contra! hn
    have h1 := mul_lt_mul_of_pos_left hn
      (by linarith only [hhigh] : 0 < 1-p 0)
    have h2 := mul_le_mul_of_nonneg_right
      (show (1:ℝ)/4 ≤ 1-p 0 by linarith only [hhigh])
      (show 0 ≤ 4*highError by norm_num [highError])
    have hr := d.regretWait 0
    norm_num [highError] at h1 h2 hr
    linarith only [h1,h2,hr]
  have hCcore (i : Player) (hi : i ≠ 0) : -adv i ≤ 300*highError := by
    have hsurv' : 1/300 ≤ 1-p i := hsurv.trans (by linarith only [d.pLeM i hi])
    by_contra! hn
    have h1 := mul_lt_mul_of_pos_left hn (lt_of_lt_of_le (by norm_num) hsurv')
    have h2 := mul_le_mul_of_nonneg_right hsurv'
      (show 0 ≤ 300*highError by norm_num [highError])
    have hr := d.regretWait i
    norm_num [highError] at h1 h2 hr
    linarith only [h1,h2,hr]
  have hx0l : -1200*highError ≤ x 0 := by
    by_contra! hn
    have h1 := mul_lt_mul_of_pos_left hn (lt_of_lt_of_le (by norm_num) hsurv)
    have h2 := mul_le_mul_of_nonpos_right hsurv
      (show -1200*highError ≤ 0 by norm_num [highError])
    norm_num [highError] at h1 h2 hC0
    nlinarith only [h1,h2,hC0,d.a0,d.mUnit.1]
  have hx2l : -beta ≤ x 2 := by
    have ho2 : 1/300 ≤ o 2 := hsurv.trans d.surv2
    have hg' : 1/4 ≤ g := by linarith only [hg,hhigh]
    by_contra! hn
    have hsum : x 2+0.005*v < -360000*highError := by
      linarith only [hn,hbeta]
    have h1 := mul_lt_mul_of_pos_left hsum (lt_of_lt_of_le (by norm_num) hg')
    have h2 := mul_le_mul_of_nonpos_right hg'
      (show -360000*highError ≤ 0 by norm_num [highError])
    have hraw : (1-p 0)*x 2+0.005*p 0 < -90000*highError := by
      norm_num [highError] at h1 h2 ⊢
      nlinarith only [h1,h2,hg,hv]
    have h3 := mul_lt_mul_of_pos_left hraw (lt_of_lt_of_le (by norm_num) ho2)
    have h4 := mul_le_mul_of_nonpos_right ho2
      (show -90000*highError ≤ 0 by norm_num [highError])
    have hc := hCcore 2 (by decide)
    norm_num [highError] at h3 h4 hc
    nlinarith only [h3,h4,hc,d.a2]
  exact ⟨hhigh,hsurv,hC0,hCcore,hx0l,hx2l,
    by linarith only [hQ 1,q1,(d.pUnit 0).1],
    by linarith only [hQ 3,hQ3lower,(d.pUnit 0).1],
    by linarith only [hQ 4,q4,(d.pUnit 0).1]⟩

#print axioms prelim_high_input
#print axioms prelim_very_high_input
#print axioms prelim_from_small_core_output

end PrelimRow
end
end Cardozo
