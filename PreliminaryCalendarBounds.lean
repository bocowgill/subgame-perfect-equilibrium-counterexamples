module

public import PeriodicPayoffBounds
public import PreliminaryScalarBounds

@[expose] public section

namespace Cardozo

open scoped BigOperators Classical Topology
open Filter

noncomputable section

namespace Calendar

variable (C : Calendar)

def adv (t : ℕ) (i : Player) : ℝ :=
  waitValue (C.p t) i (C.u (t+1) i) - quitValue (C.p t) i

theorem prelim_row (upper0 : ∀ t, C.u t 0 ≤ 1.01) (t : ℕ) :
    PrelimRow (C.p t) (C.u (t+1)) (C.adv t) (coreOpposing (C.p t))
      (coreHazard (C.p t)) := by
  refine ⟨C.unit t,coreOpposing_unit _ (C.unit t),?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,upper0 (t+1)⟩
  · exact ⟨coreHazard_nonneg _ (C.unit t),by unfold coreHazard; linarith only [(core_unit _ (C.unit t)).1]⟩
  · unfold coreHazard
    rw [core_factor (C.p t) 2 (by decide)]
    ring
  · have h := core_le_opposing _ (C.unit t) 2 (by decide)
    unfold coreHazard
    linarith only [h]
  · intro i hi
    exact p_le_coreHazard _ (C.unit t) i hi
  · have h := coreOpposing_union _ (C.unit t) 1 (by decide)
    linarith only [h]
  · have h := coreOpposing_union _ (C.unit t) 2 (by decide)
    linarith only [h]
  · have h := coreOpposing_union _ (C.unit t) 3 (by decide)
    linarith only [h]
  · have h := coreOpposing_union _ (C.unit t) 4 (by decide)
    linarith only [h]
  · unfold adv coreHazard
    rw [wait_zero,quit_zero]
    ring
  · unfold adv
    rw [wait_one,quit_one]
    ring
  · unfold adv
    rw [wait_two,quit_two]
    ring
  · unfold adv
    rw [wait_three,quit_three]
    ring
  · unfold adv
    rw [wait_four,quit_four]
    ring
  · intro i
    have h := C.wait_gap t i
    norm_num [adv,highError,tolerance] at h ⊢
    linarith only [h]
  · intro i
    have h := C.quit_gap t i
    norm_num [adv,highError,tolerance] at h ⊢
    linarith only [h]

theorem actual_high_premium (upper0 : ∀ t, C.u t 0 ≤ 1.01) :
    C.HighPremium := by
  intro t h i hi
  obtain ⟨_,h2,_,h1,h3,h4,_,_,_⟩ :=
    (C.prelim_row upper0 t).prelim_high_input
      (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))
  change (if i = 2 then 0.00000005 else 0.00001) ≤ C.adv t i
  fin_cases i
  · contradiction
  all_goals norm_num [Fin.ext_iff] at *
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem period_mul {α : Type*} (f : ℕ → α) {k : ℕ}
    (hper : ∀ t, f (t+k) = f t) (t m : ℕ) : f (t+k*m) = f t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,hper,ih]

private theorem period_mod {α : Type*} {f : ℕ → α} {k : ℕ}
    (hper : ∀ t, f (t+k) = f t) (t : ℕ) : f t = f (t % k) := by
  have h := period_mul f hper (t%k) (t/k)
  rwa [Nat.mod_add_div] at h

theorem periodic_max_h {k : ℕ} (hk : 0 < k) (hp : ∀ t, C.p (t+k) = C.p t) :
    ∃ n : ℕ, ∀ t, C.p t 0 ≤ C.p n 0 := by
  obtain ⟨n,_,hn⟩ := (Finset.range k).exists_max_image (fun t ↦ C.p t 0)
    ⟨0,Finset.mem_range.mpr hk⟩
  refine ⟨n,fun t ↦ ?_⟩
  rw [period_mod hp t]
  exact hn _ (Finset.mem_range.mpr (Nat.mod_lt _ hk))

private theorem quit_le_high (t : ℕ) (i : Player) :
    quitValue (C.p t) i ≤ C.u t i + highError := by
  have h := C.quit_le t i
  norm_num [highError,tolerance] at h ⊢
  linarith only [h]

private theorem q2lower (t : ℕ) : 2*C.p t 0-1 ≤ quitValue (C.p t) 2 := by
  rw [quit_two]
  have hg := sub_nonneg.mpr (C.unit t 0).2
  have h1 := mul_nonneg hg (div_nonneg (add_nonneg (C.unit t 1).1 (C.unit t 4).1) (by norm_num : (0:ℝ) ≤ 4))
  have h2 := mul_le_mul_of_nonneg_left (C.unit t 3).2 hg
  nlinarith only [h1,h2]

private theorem q3lower (t : ℕ) : C.p t 0 ≤ quitValue (C.p t) 3 := by
  rw [quit_three]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (C.unit t 0).2) (C.unit t 4).1]

theorem h_lt_three_quarters (small : ∀ t, ∃ i : Player, i ≠ 0 ∧ C.u t i < 0.00003) (t : ℕ) :
    C.p t 0 < 3/4 := by
  obtain ⟨i,hi,hs⟩ := small t
  have h := C.quit_le_high t i
  fin_cases i
  · contradiction
  · change quitValue (C.p t) 1 ≤ C.u t 1+highError at h
    change C.u t 1 < 0.00003 at hs
    rw [quit_one] at h
    norm_num [highError] at h
    linarith only [h,hs]
  · change quitValue (C.p t) 2 ≤ C.u t 2+highError at h
    change C.u t 2 < 0.00003 at hs
    have h2 := C.q2lower t
    norm_num [highError] at h
    linarith only [h,h2,hs]
  · change quitValue (C.p t) 3 ≤ C.u t 3+highError at h
    change C.u t 3 < 0.00003 at hs
    have h3 := C.q3lower t
    norm_num [highError] at h
    linarith only [h,h3,hs]
  · change quitValue (C.p t) 4 ≤ C.u t 4+highError at h
    change C.u t 4 < 0.00003 at hs
    rw [quit_four] at h
    norm_num [highError] at h
    linarith only [h,hs]

private theorem small_disjunction (small : ∃ i : Player, i ≠ 0 ∧ C.u t i < 0.00003) :
    C.u t 1 < 0.00003 ∨ C.u t 2 < 0.00003 ∨ C.u t 3 < 0.00003 ∨ C.u t 4 < 0.00003 := by
  obtain ⟨i,hi,hs⟩ := small
  fin_cases i
  · contradiction
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr (Or.inl hs))
  · exact Or.inr (Or.inr (Or.inr hs))

private theorem paid_gap (t : ℕ) (i : Player) :
    C.p t i * (C.u t i - quitValue (C.p t) i) ≤ tolerance := by
  have hg := C.wait_gap t i
  have he := C.error_eq t i
  unfold error at he
  have hmul := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr (C.unit t i).2)
  have hunit := mul_le_mul_of_nonneg_right (C.unit t i).1 tolerance_pos.le
  calc
    _ = (1-C.p t i)*(C.p t i*(waitValue (C.p t) i (C.u (t+1) i)-quitValue (C.p t) i)) := by
      rw [he]
      ring
    _ ≤ _ := by linarith only [hmul,hunit]

/-- Preliminary global estimates (B)--(E), following the contradiction at a
maximal player-zero hazard. -/
structure PrelimBounds (H beta : ℝ) : Prop where
  small : ∀ t, ∃ i : Player, i ≠ 0 ∧ C.u t i < 0.00003
  maxH : ∀ t, C.p t 0 ≤ H
  hH : H < 0.0001
  hbeta : beta < 0.000102
  safe : ∀ t, 1/300 ≤ coreSurvival (C.p t)
  low0 : ∀ t, -1200*(2*tolerance) ≤ C.u t 0
  low1 : ∀ t, -(2*tolerance) ≤ C.u t 1
  low2 : ∀ t, -beta ≤ C.u t 2
  low3 : ∀ t, -(2*tolerance) ≤ C.u t 3
  low4 : ∀ t, -(2*tolerance) ≤ C.u t 4
  adv0 : ∀ t, -C.adv t 0 ≤ 4*highError
  advCore : ∀ t i, i ≠ 0 → -C.adv t i ≤ 300*highError
  link : ∀ t, C.u t 4 ≤ 12*C.u t 0 + 2*C.u t 2 + H+2*beta+0.0000001

theorem periodic_prelim_bounds {k : ℕ} (hk : 0 < k)
    (hp : ∀ t, C.p (t+k) = C.p t) (hu : ∀ t, C.u (t+k) = C.u t)
    (M : ℝ) (hM : ∀ t i, |C.u t i| ≤ M ∧ |C.b t i| ≤ M)
    (upper0 : ∀ t, C.u t 0 ≤ 1.01)
    (proper : ∀ n, Tendsto (C.reach n) atTop (𝓝 0))
    (opposing : ∀ n i, Tendsto (C.opposingReach n i) atTop (𝓝 0)) :
    ∃ H beta : ℝ, C.PrelimBounds H beta := by
  have hsmall := C.no_high_cut (C.actual_high_premium upper0) hk hu proper opposing M (fun t ↦ hM t 0)
  obtain ⟨n,hmax⟩ := C.periodic_max_h hk hp
  let H := C.p n 0
  let V := H/(1-H)
  let beta := 0.005*V+360000*highError
  have hH0 : 0 ≤ H := (C.unit n 0).1
  have hH3 : H < 3/4 := C.h_lt_three_quarters hsmall n
  have hHg : 0 < 1-H := by linarith only [hH3]
  have hV0 : 0 ≤ V := div_nonneg hH0 hHg.le
  have hV : (1-H)*V=H := by
    dsimp [V]
    field_simp
  have hbeta0 : 0 ≤ beta := by
    dsimp [beta]
    norm_num [highError] at *
    linarith only [hV0]
  have hrow (t : ℕ) :
      C.p t 0 < 3/4 ∧ 1/300 ≤ coreSurvival (C.p t) ∧
      -C.adv t 0 ≤ 4*highError ∧ (∀ i, i ≠ 0 → -C.adv t i ≤ 300*highError) ∧
      -1200*highError ≤ C.u (t+1) 0 ∧ -beta ≤ C.u (t+1) 2 ∧
      -highError ≤ C.u t 1 ∧ -highError ≤ C.u t 3 ∧ -highError ≤ C.u t 4 := by
    let v := C.p t 0/(1-C.p t 0)
    have hg : 0 < 1-C.p t 0 := by linarith only [C.h_lt_three_quarters hsmall t]
    have hv : (1-C.p t 0)*v=C.p t 0 := by
      dsimp [v]
      field_simp
    have hvt : v ≤ V := by
      by_contra! hn
      have hbad := mul_lt_mul_of_pos_left hn hg
      have hh := mul_le_mul_of_nonneg_right (hmax t) (show 0 ≤ 1+V by linarith only [hV0])
      change C.p t 0*(1+V) ≤ H*(1+V) at hh
      nlinarith only [hh,hv,hV,hbad]
    have hb : 0.005*v+360000*highError ≤ beta := by
      dsimp [beta]
      linarith only [hvt]
    have h := (C.prelim_row upper0 t).prelim_from_small_core_output
      (C.small_disjunction (hsmall t)) (C.quit_le_high t)
      (quit_one _) (quit_two _) (quit_three _) (quit_four _) hv hb
    simpa only [coreHazard,sub_sub_cancel] using h
  have hsafe : ∀ t, 1/300 ≤ coreSurvival (C.p t) := fun t ↦ (hrow t).2.1
  have hlow0 : ∀ t, -1200*(2*tolerance) ≤ C.u t 0 := by
    intro t
    have h := (hrow (t+k-1)).2.2.2.2.1
    rw [show t+k-1+1=t+k by omega,hu t] at h
    simpa only [show highError = 2*tolerance by norm_num [highError,tolerance]] using h
  have hlow2 : ∀ t, -beta ≤ C.u t 2 := by
    intro t
    have h := (hrow (t+k-1)).2.2.2.2.2.1
    rwa [show t+k-1+1=t+k by omega,hu t] at h
  have hlow1 (t : ℕ) : -highError ≤ C.u t 1 := (hrow t).2.2.2.2.2.2.1
  have hlow3 (t : ℕ) : -highError ≤ C.u t 3 := (hrow t).2.2.2.2.2.2.2.1
  have hlow4 (t : ℕ) : -highError ≤ C.u t 4 := (hrow t).2.2.2.2.2.2.2.2
  have hlink := C.fourth_price_bound H beta M hH0 hbeta0 hlow0 hlow2 hmax
    (fun t ↦ (abs_le.mp (hM t 4).1).2) proper
  have hHsmall : H < 0.0001 := by
    by_contra! hh
    have hq : quitValue (C.p n) 2 ≤ 0.00003+highError := by
      obtain h1 | h2 | h3 | h4 := C.small_disjunction (hsmall n)
      · have h := C.quit_le_high n 1
        rw [quit_one] at h
        change 0.0001 ≤ C.p n 0 at hh
        norm_num [highError] at h
        linarith only [h,h1,hh]
      · have h := C.quit_le_high n 2
        norm_num [highError] at h ⊢
        linarith only [h,h2]
      · have h := C.quit_le_high n 3
        have h3' := C.q3lower n
        change 0.0001 ≤ C.p n 0 at hh
        norm_num [highError] at h
        linarith only [h,h3',h3,hh]
      · have h := C.quit_le_high n 4
        rw [quit_four] at h
        change 0.0001 ≤ C.p n 0 at hh
        norm_num [highError] at h
        linarith only [h,h4,hh]
    let p := C.p n
    let o := coreOpposing p
    let m := coreHazard p
    let x := C.u (n+1)
    let g := 1-H
    have r := C.prelim_row upper0 n
    have hq' : H+g*((p 1+p 4)/4-p 3) ≤ 0.00003+highError := by
      rw [quit_two] at hq
      exact hq
    have ha3 : p 3*(g*(o 3*x 3-p 1-p 2-4*p 4)+19*H) ≤ highError := by
      have h := r.regretQuit 3
      rw [r.a3] at h
      exact h
    have ha1 : p 1*(g*(o 1*x 1+4*p 2+2*p 3-p 4)+H) ≤ highError := by
      have h := r.regretQuit 1
      rw [r.a1] at h
      exact h
    have ha0 : H*((1-m)*x 0-0.01*m) ≤ highError := by
      have h := r.regretQuit 0
      rw [r.a0] at h
      exact h
    have ha2 : p 2*o 2*(g*x 2+0.005*H) ≤ highError := by
      have h := r.regretQuit 2
      rw [r.a2,← mul_assoc] at h
      exact h
    have hy0 : -1200*highError ≤ g*(1-m)*x 0+(1+H*0.01)*m-1000000*p 3*p 4 := by
      have he := C.honest n 0
      rw [oneDate_mix,wait_zero,quit_zero] at he
      have hlo := hlow0 n
      have he' : C.u n 0 = g*(1-m)*x 0+(1+H*0.01)*m-1000000*p 3*p 4 := by
        dsimp [g,m,x,p,H,coreHazard]
        linarith only [he]
      rw [he'] at hlo
      simpa only [show highError=2*tolerance by norm_num [highError,tolerance]] using hlo
    have hy2 : p 2*(-beta-(H+g*((p 1+p 4)/4-p 3))) ≤ highError := by
      have h := C.paid_gap n 2
      rw [quit_two] at h
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right (hlow2 n)
        (H+g*((p 1+p 4)/4-p 3))) (C.unit n 2).1
      change p 2*(C.u n 2-(H+g*((p 1+p 4)/4-p 3))) ≤ tolerance at h
      norm_num [highError,tolerance] at h ⊢
      linarith only [h,hm]
    have hq4 : g*(p 2-4*p 3-2*p 1-o 4*x 4)-H ≤ 300*highError := by
      have h := (hrow n).2.2.2.1 4 (by decide)
      rw [r.a4] at h
      change -(g*(o 4*x 4+2*p 1-p 2+4*p 3)+H) ≤ 300*highError at h
      linarith only [h]
    have ho2 : 1/300 ≤ o 2 := by
      exact (hsafe n).trans (core_le_opposing _ (C.unit n) 2 (by decide))
    have hfactor : (1-p 4)*o 4 = 1-m := by
      dsimp [o,m,coreHazard]
      rw [sub_sub_cancel,core_factor p 4 (by decide)]
    exact no_high_hazard hh hH3 rfl hV r.mUnit.1 r.mUnit.2
      (C.unit n 1).1 (C.unit n 2).1 (C.unit n 4).1
      (r.pLeM 1 (by decide)) (r.pLeM 2 (by decide)) (r.pLeM 3 (by decide)) (r.pLeM 4 (by decide))
      (core_union _ (C.unit n)) (r.oUnit 1).1 (r.oUnit 1).2 ho2 (r.oUnit 3).1 (r.oUnit 3).2 hfactor
      (hlow1 (n+1)) (hlow3 (n+1)) rfl (hlink (n+1)) hq' ha3 ha1 ha0 ha2 hy0 hy2 hq4
  have hbetaSmall : beta < 0.000102 := by
    have hvsmall : V < 0.0002 := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn hHg.le
      linarith only [hm,hV,hHsmall]
    dsimp [beta]
    norm_num [highError]
    linarith only [hvsmall]
  refine ⟨H,beta,⟨hsmall,hmax,hHsmall,hbetaSmall,hsafe,hlow0,?_,hlow2,?_,?_,
    fun t ↦ (hrow t).2.2.1,fun t ↦ (hrow t).2.2.2.1,hlink⟩⟩
  · simpa only [show highError=2*tolerance by norm_num [highError,tolerance]] using hlow1
  · simpa only [show highError=2*tolerance by norm_num [highError,tolerance]] using hlow3
  · simpa only [show highError=2*tolerance by norm_num [highError,tolerance]] using hlow4

#print axioms periodic_prelim_bounds

end Calendar
end
end Cardozo
