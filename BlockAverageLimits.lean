module

public import FormalConjecturesForMathlib.Probability.BoundedPayoffs
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounded averages along complete blocks determine the full average limit.
The discounted payoff of a bounded process has the same limit whenever the
expected averages converge. -/

@[expose] public section

open Filter MeasureTheory BoundedPayoffs
open scoped Topology

namespace Cardozo

theorem tendsto_full_average_of_blockAverage (f : ℕ → ℝ) (B L : ℝ) (D : ℕ)
    (hD : 0 < D) (hbound : ∀ n, ‖f n‖ ≤ B)
    (hblock : Tendsto (fun N : ℕ ↦ ((N*D : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (N*D), f k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f k) atTop (𝓝 L) := by
  let k (n : ℕ) := n / D * D
  let r (n : ℕ) := n % D
  let tail (n : ℕ) := ∑ t ∈ Finset.range (r n), f (k n + t)
  have hsplit (n : ℕ) : k n + r n = n := by
    dsimp [k,r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n D
  have hcast (n : ℕ) : (k n : ℝ) + (r n : ℝ) = (n : ℝ) := by
    exact_mod_cast hsplit n
  have hdiv : Tendsto (fun n : ℕ ↦ n / D) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (eventually_ge_atTop (m*D)).mono fun n hn ↦ (Nat.le_div_iff_mul_le hD).2 hn
  have hblock' : Tendsto (fun n : ℕ ↦ (k n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (k n), f j) atTop (𝓝 L) :=
    hblock.comp hdiv
  have hratio : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hr : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_mod_div_atTop_nhds_zero_nat hD
    have hlimit := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    rw [sub_zero] at hlimit
    apply hlimit.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
    linarith only [hcast n]
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hbound 0)
  have htail (n : ℕ) : ‖tail n‖ ≤ (D : ℝ) * B := calc
    ‖tail n‖ ≤ ∑ t ∈ Finset.range (r n), ‖f (k n + t)‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ Finset.range (r n), B := Finset.sum_le_sum fun t _ ↦ hbound (k n+t)
    _ = (r n : ℝ) * B := by simp
    _ ≤ (D : ℝ) * B := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mod_lt n hD).le) hB
  have htail' : Tendsto (fun n : ℕ ↦ tail n / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun n ↦ (abs_le.mp (htail n)).1)
      (Eventually.of_forall fun n ↦ (abs_le.mp (htail n)).2)
      tendsto_natCast_atTop_atTop
  have hlim := (hratio.mul hblock').add htail'
  rw [one_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop D] with n hn
  have hkn : 0 < k n := Nat.mul_pos (Nat.div_pos hn hD) hD
  have hk' : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkn.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD.trans_le hn).ne'
  have hsum : (∑ j ∈ Finset.range n, f j) =
      (∑ j ∈ Finset.range (k n), f j) + tail n := by
    calc
      (∑ j ∈ Finset.range n, f j) =
          ∑ j ∈ Finset.range (k n + r n), f j := by rw [hsplit]
      _ = _ := Finset.sum_range_add _ _ _
  change (k n : ℝ) / (n : ℝ) * ((k n : ℝ)⁻¹ *
    ∑ j ∈ Finset.range (k n), f j) + tail n / (n : ℝ) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f j
  rw [hsum]
  field_simp

/-- Abel summation yields the same payoff under vanishing positive discount
rates as under convergent expected averages of a bounded process. The cutoff
is for this fixed process and law. -/
theorem discounted_close_of_expected_convergence {Ω : Type*} [MeasurableSpace Ω]
    (X : Process Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℝ}
    (hL : Tendsto (X.expectedAverage μ) atTop (𝓝 L)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ rate₀ : ℝ, 0 < rate₀ ∧ rate₀ < 1 ∧ ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
      ‖X.expectedDiscounted μ rate - L‖ ≤ δ := by
  let x (n : ℕ) := X.expectedAverage μ (n+1) - L
  have hLbound : ‖L‖ ≤ X.bound :=
    le_of_tendsto hL.norm (Eventually.of_forall (X.norm_expectedAverage_le μ))
  have hx (n : ℕ) : ‖x n‖ ≤ 2*X.bound := by
    change ‖X.expectedAverage μ (n+1) - L‖ ≤ _
    have hA := X.norm_expectedAverage_le μ (n+1)
    exact (norm_sub_le _ _).trans (by linarith only [hA,hLbound])
  have hd2 : 0 < δ/2 := by positivity
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hL (δ/2) hd2
  have ht (n : ℕ) (hn : K ≤ n) : ‖x n‖ ≤ δ/2 := by
    have hh := hK (n+1) (by omega : K ≤ n+1)
    exact (by simpa [Real.dist_eq, Real.norm_eq_abs, x] using hh : ‖x n‖ < δ/2).le
  obtain ⟨r₀,hr₀,hr₀',hbound⟩ := exists_abel_mixture_norm_bound
    (B := 2*X.bound) hd2 K
  refine ⟨r₀,hr₀,hr₀',fun r hr hle ↦ ?_⟩
  have hr' : r < 1 := hle.trans_lt hr₀'
  have hmix := hbound r hr hle x hx ht
  have hA : Summable (fun n : ℕ ↦ abelWeight r n * X.expectedAverage μ (n+1)) :=
    summable_abel_mul_of_bound hr hr' (fun n ↦ X.norm_expectedAverage_le μ (n+1))
  have hw := hasSum_abelWeight hr hr'
  have hc := hw.summable.mul_right L
  have heq : (∑' n, abelWeight r n * x n) = X.expectedDiscounted μ r - L := by
    simp only [x, mul_sub]
    rw [hA.tsum_sub hc, tsum_mul_right, hw.tsum_eq, one_mul]
    exact congrArg (· - L) (X.expected_abel_identity μ hr hr').symm
  rw [heq] at hmix
  have hh : 2*(δ/2) = δ := by ring
  exact hh ▸ hmix

#print axioms tendsto_full_average_of_blockAverage
#print axioms discounted_close_of_expected_convergence

end Cardozo
