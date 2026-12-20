module

public import QuittingPayoffArithmetic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The scalar high-hazard contradiction, specialized to the five-player
table and \(\lambda=1,d=1/200\). The inputs are the expanded one-date
incentive comparisons and the earlier all-phase payoff bounds. -/

namespace Cardozo

noncomputable abbrev highError : ℝ := 0.00000000000002

/-- At the phase maximizing player zero's quitting probability, the local
comparisons and continuation bounds imply that its probability is below
\(10^{-4}\). Here \(g=1-h\), \(v=h/g\), \(m\) is the probability of any
core exit, and \(o_i\) the probability that the other core players wait. -/
theorem no_high_hazard
    {h g v m p1 p2 p3 p4 o1 o2 o3 o4 x0 x1 x2 x3 x4 beta : ℝ}
    (hlow : 0.0001 ≤ h) (hupper : h < 3 / 4)
    (hg : g = 1 - h) (hv : g * v = h)
    (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp4 : 0 ≤ p4)
    (hp1m : p1 ≤ m) (hp2m : p2 ≤ m) (hp3m : p3 ≤ m) (hp4m : p4 ≤ m)
    (hms : m ≤ p1 + p2 + p3 + p4)
    (ho1 : 0 ≤ o1) (ho1' : o1 ≤ 1)
    (ho2 : 1 / 300 ≤ o2)
    (ho3 : 0 ≤ o3) (ho3' : o3 ≤ 1)
    (hprod : (1 - p4) * o4 = 1 - m)
    (hx1 : -highError ≤ x1) (hx3 : -highError ≤ x3)
    (hbeta : beta = 0.005 * v + 360000 * highError)
    (hd : x4 ≤ 12 * x0 + 2 * x2 + h + 2 * beta + 0.0000001)
    -- From the one-date quit score of player two and the small core price.
    (hq2 : h + g * ((p1 + p4) / 4 - p3) ≤ 0.00003 + highError)
    -- The waiting advantages paid by quitting.
    (ha3 : p3 * (g * (o3 * x3 - p1 - p2 - 4 * p4) + 19 * h) ≤ highError)
    (ha1 : p1 * (g * (o1 * x1 + 4 * p2 + 2 * p3 - p4) + h) ≤ highError)
    (ha0 : h * ((1 - m) * x0 - 0.01 * m) ≤ highError)
    (ha2 : p2 * o2 * (g * x2 + 0.005 * h) ≤ highError)
    -- Lower honest prices with the same all-phase bound beta.
    (hy0 : -1200 * highError ≤ g * (1 - m) * x0 +
      (1 + h * 0.01) * m - 1000000 * p3 * p4)
    (hy2 : p2 * (-beta - (h + g * ((p1 + p4) / 4 - p3))) ≤ highError)
    -- The upper quit-versus-wait comparison of player four.
    (hq4 : g * (p2 - 4 * p3 - 2 * p1 - o4 * x4) - h ≤ 300 * highError) :
    False := by
  have hgpos : 0 < g := by linarith only [hg, hupper]
  have hgquarter : 1 / 4 < g := by linarith only [hg, hupper]
  have hg1 : g ≤ 1 := by linarith only [hg, hlow]
  have hvpos : 0 < v := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos hgpos.le hn
    linarith only [hn', hv, hlow]
  have hvh : h ≤ v := by
    have hh := mul_le_mul_of_nonneg_right hg1 hvpos.le
    linarith only [hh, hv]
  have hvlow : 0.0001 ≤ v := hlow.trans hvh
  have hp3v : v / 2 + (p1 + p4) / 4 ≤ p3 := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn hgpos
    nlinarith only [hh, hv, hq2, hlow, show highError = 0.00000000000002 from rfl]
  have hp4p3 : p4 ≤ 4 * p3 := by linarith only [hp3v, hvpos, hp1]
  have hmpos : 0 < m := by linarith only [hp3v, hvpos, hp1, hp4, hp3m]
  have hm250 : m ≤ p2 + 5 * p3 := by linarith only [hms, hp3v, hvpos]
  have hpg3 : 0.00005 ≤ p3 * g := by
    have hh := mul_le_mul_of_nonneg_right hp3v hgpos.le
    have hnon := mul_nonneg (add_nonneg hp1 hp4) hgpos.le
    nlinarith only [hh, hnon, hv, hlow]

  have hx3' : -highError ≤ o3 * x3 := by
    have hh := mul_le_mul_of_nonneg_left hx3 ho3
    have hh' := mul_le_mul_of_nonneg_right ho3' (show 0 ≤ highError by norm_num [highError])
    linarith only [hh, hh']
  have hratio : 18.999 * v < p1 + p2 + 4 * p4 := by
    by_contra! hn
    have hh : 0.0000000004 < o3 * x3 - p1 - p2 - 4 * p4 + 19 * v := by
      norm_num [highError] at hx3'
      linarith only [hn, hx3', hvlow]
    have hh' := mul_lt_mul_of_pos_left hh
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.00005) hpg3)
    have hbound := mul_le_mul_of_nonneg_right hpg3
      (by norm_num : (0 : ℝ) ≤ 0.0000000004)
    rw [← hv] at ha3
    norm_num [highError] at ha3
    nlinarith only [hh', hbound, ha3]
  have hm3v : 3 * v < m := by linarith only [hratio, hp1m, hp2m, hp4m, hvpos]
  have hmlo : 0.0003 < m := by linarith only [hm3v, hvlow]

  have hx0m : (1 - m) * x0 ≤ 0.01 * m + 0.0000000002 := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.0001) hlow)
    norm_num [highError] at ha0
    linarith only [show 0.00000000000002 ≤ h * 0.0000000002 by linarith only [hlow],
      show h * (0.01 * m + 0.0000000002) < h * ((1 - m) * x0) from hh, ha0]
  have hcoll : p3 * p4 < 0.0102 * v * m := by
    have hh := mul_le_mul_of_nonneg_left hx0m hgpos.le
    have hh' : g * 0.0000000002 ≤ 0.0000000002 := by linarith only [hg1]
    have he : 1000000 * p3 * p4 < 1.02 * m := by
      norm_num [highError] at hy0
      nlinarith only [hh, hh', hg, hy0, hmlo,
        show g * m + h * m = m by rw [hg]; ring]
    have hvcoeff : 0.00000102 ≤ 0.0102 * v := by linarith only [hvlow]
    have hmul := mul_le_mul_of_nonneg_right hvcoeff hm
    linarith only [he, hmul]

  have hp4sq : p4 * p4 < 0.0408 * v * m := by
    have hh := mul_le_mul_of_nonneg_right hp4p3 hp4
    linarith only [hh, hcoll]
  have hv0 : v < m / 3 := by linarith only [hm3v]
  have hp4_117 : p4 < 0.117 * m := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn hp4
    have hh' := mul_le_mul_of_nonneg_left hn
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.117) hm)
    have hvv := mul_lt_mul_of_pos_right hv0 hmpos
    nlinarith only [hh, hh', hvv, hp4sq, sq_nonneg m]

  have hx1' : -highError ≤ o1 * x1 := by
    have hh := mul_le_mul_of_nonneg_left hx1 ho1
    have hh' := mul_le_mul_of_nonneg_right ho1' (show 0 ≤ highError by norm_num [highError])
    linarith only [hh, hh']
  have h1prem : 0.07 * m < g * (o1 * x1 + 4 * p2 + 2 * p3 - p4) + h := by
    have hpay : 0.4 * m ≤ 4 * p2 + 2 * p3 := by linarith only [hm250, hp2]
    have hh := mul_lt_mul_of_pos_left
      (show 0.283 * m < 4 * p2 + 2 * p3 - p4 by linarith only [hpay, hp4_117]) hgpos
    have hgg := mul_lt_mul_of_pos_right hgquarter
      (mul_pos (by norm_num : (0 : ℝ) < 0.283) hmpos)
    have hxx := mul_le_mul_of_nonneg_left hx1' hgpos.le
    have hge := mul_le_mul_of_nonneg_right hg1 (show 0 ≤ highError by norm_num [highError])
    norm_num [highError] at hxx hge
    nlinarith only [hh, hgg, hxx, hge, hmlo, hlow]
  have hp1tiny : p1 < 0.00001 * v := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.07) hm)
    have hvv := mul_lt_mul_of_pos_left hm3v hvpos
    have hvv' := mul_le_mul_of_nonneg_right hvlow hvpos.le
    have hvv'' := mul_le_mul_of_nonneg_left hvlow (by norm_num : (0 : ℝ) ≤ 0.0001)
    have hp1pos : 0 < p1 := lt_of_lt_of_le
      (mul_pos (by norm_num : (0 : ℝ) < 0.00001) hvpos) hn
    have hhh := mul_lt_mul_of_pos_left h1prem hp1pos
    norm_num [highError] at ha1
    nlinarith only [hh, hvv, hvv', hvv'', hhh, ha1]
  have hp1small : p1 < 0.0001 * m := by linarith only [hp1tiny, hm3v, hvpos]
  have hv078 : v < 0.078 * m := by linarith only [hratio, hp1small, hp2m, hp4_117, hmpos]

  have hp4_057 : p4 < 0.057 * m := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn hp4
    have hh' := mul_le_mul_of_nonneg_left hn
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.057) hm)
    have hvv := mul_lt_mul_of_pos_right hv078 hmpos
    nlinarith only [hh, hh', hvv, hp4sq, sq_nonneg m]
  have hv065 : v < 0.065 * m := by linarith only [hratio, hp1small, hp2m, hp4_057, hmpos]

  have hp2v : v ≤ p2 := by
    by_contra! hn
    have hp3big : 0.84 * m < p3 := by
      linarith only [hms, hp1small, hn, hv065, hp4_057, hmpos]
    by_cases hh : p4 ≤ 0.013 * v
    · linarith only [hratio, hp1tiny, hn, hh, hvpos]
    · have hh' : 0.013 * v < p4 := lt_of_not_ge hh
      have hp4pos : 0 < p4 := lt_trans (mul_pos (by norm_num : (0 : ℝ) < 0.013) hvpos) hh'
      have hmul1 := mul_lt_mul_of_pos_right hp3big hp4pos
      have hmul2 := mul_lt_mul_of_pos_left hh'
        (mul_pos (by norm_num : (0 : ℝ) < 0.84) hmpos)
      nlinarith only [hmul1, hmul2, hcoll, mul_nonneg hvpos.le hm]

  have hx2tight : x2 + beta < 0.00000025 := by
    by_contra! hn
    have hsum : 0.0000002428 ≤ x2 + 0.005 * v := by
      norm_num [highError] at hbeta
      linarith only [hn, hbeta]
    have hmul1 := mul_le_mul_of_nonneg_left hsum hgpos.le
    have hmul2 := mul_le_mul_of_nonneg_right hgquarter.le
      (by norm_num : (0 : ℝ) ≤ 0.0000002428)
    have hbound : 0.0000000607 ≤ g * x2 + 0.005 * h := by
      nlinarith only [hmul1, hmul2, hv]
    have ho2pos : 0 ≤ o2 := le_trans (by norm_num) ho2
    have hp2low : 0.0001 ≤ p2 := hvlow.trans hp2v
    have hmul3 := mul_le_mul_of_nonneg_left hbound (mul_nonneg hp2 ho2pos)
    have hmul4 := mul_le_mul_of_nonneg_right hp2low ho2pos
    have hmul5 := mul_le_mul_of_nonneg_left ho2 (by norm_num : (0 : ℝ) ≤ 0.0001)
    have hmul6 := hmul5.trans hmul4
    have hmul7 := mul_le_mul_of_nonneg_right hmul6
      (by norm_num : (0 : ℝ) ≤ 0.0000000607)
    norm_num [highError] at ha2
    linarith only [hmul3, hmul7, ha2]

  have hsmallv : v < 0.065 := by linarith only [hv065, hm1]
  have hg9 : 0.9 < g := by
    have hh := mul_lt_mul_of_pos_left hsmallv hgpos
    nlinarith only [hh, hg, hv]
  have hbetav : beta ≤ 0.0051 * v := by
    norm_num [highError] at hbeta
    linarith only [hbeta, hvlow]
  have hp3small : p3 < 0.12 * m := by
    by_contra! hn
    have hloss : 0.04 * m < p3 - (p1 + p4) / 4 - v := by
      linarith only [hn, hp1small, hp4_057, hv065, hmpos]
    have hh := mul_lt_mul_of_pos_left hloss hgpos
    have hh' := mul_lt_mul_of_pos_right hg9
      (mul_pos (by norm_num : (0 : ℝ) < 0.04) hmpos)
    have hgap : 0.03 * m < -beta - (h + g * ((p1 + p4) / 4 - p3)) := by
      nlinarith only [hh, hh', hv, hbetav, hv065, hmpos]
    have hmul := mul_lt_mul_of_pos_left hgap
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.0001) (hvlow.trans hp2v))
    have hh1 := mul_le_mul_of_nonneg_right (hvlow.trans hp2v)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.03) hm)
    have hh2 : 0.0000000009 < 0.000003 * m := by linarith only [hmlo]
    norm_num [highError] at hy2
    nlinarith only [hmul, hh1, hh2, hy2]
  have hp2big : 0.822 * m < p2 := by
    linarith only [hp1small, hp4_057, hp3small, hms, hmpos]

  have hx4div : p2 - 4 * p3 - 2 * p1 - v - 1200 * highError ≤ o4 * x4 := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn hgpos
    have hge := mul_le_mul_of_nonneg_right hgquarter.le
      (show 0 ≤ 1200 * highError by norm_num [highError])
    rw [← hv] at hq4
    norm_num [highError] at hq4 hh hge
    nlinarith only [hh, hge, hq4]
  have hx4big : 0.27 * m < o4 * x4 := by
    norm_num [highError] at hx4div
    linarith only [hx4div, hp2big, hp3small, hp1small, hv065, hmlo]
  have h1p4 : 0.943 < 1 - p4 := by linarith only [hp4_057, hm1]
  have hx4low : 0.25 * m < (1 - m) * x4 := by
    have hh := mul_lt_mul_of_pos_left hx4big
      (lt_trans (by norm_num : (0 : ℝ) < 0.943) h1p4)
    have hh' := mul_lt_mul_of_pos_right h1p4
      (mul_pos (by norm_num : (0 : ℝ) < 0.27) hmpos)
    have hh'' := congrArg (fun z : ℝ ↦ z * x4) hprod
    nlinarith only [hh, hh', hh'', hmpos]
  have hx4up : (1 - m) * x4 < 0.19 * m := by
    have hm' : 0 ≤ 1 - m := by linarith only [hm1]
    have hm'' : 1 - m ≤ 1 := by linarith only [hm]
    have hh := mul_le_mul_of_nonneg_left hd hm'
    have hh1 := mul_le_mul_of_nonneg_left
      (show 2 * (x2 + beta) + h + 0.0000001 ≤ 0.0000006 + h by
        linarith only [hx2tight]) hm'
    have hh2 := mul_le_mul_of_nonneg_right hm''
      (show 0 ≤ 0.0000006 + h by linarith only [hlow])
    have hh3 := mul_le_mul_of_nonneg_left hx0m (by norm_num : (0 : ℝ) ≤ 12)
    nlinarith only [hh, hh1, hh2, hh3, hvh, hv065, hmlo]
  linarith only [hx4low, hx4up, hmpos]

#print axioms no_high_hazard

end Cardozo
