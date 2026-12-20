module

public import DiscountedPayoffBridge
public import BlockAverageLimits
public import DeterministicGame.BlockPayoffs

/-! Pathwise complete-block convergence in Cardozo's prize encoding. The
argument applies to arbitrary behavioral profiles and all encoded feasible
histories. It uses support of the actual trajectory kernels, including forced
padding actions, and eventual constancy of the original state sequence. -/

@[expose] public section

open StochasticGame DeterministicGame Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal

namespace Cardozo

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] game

private theorem trajectory_support {I S : Type} [Fintype I] [Fintype S]
    (G : Game I S) (h : G.History) (π : G.Profile) :
    ∀ᵐ ω ∂G.lawFrom h π, ∀ n, ω (n+1) ∈ (G.nextTurn π (ω n)).support := by
  apply ae_all_iff.2
  intro n
  let u : (Finset.Iic n → G.Turn) × G.Turn → Prop := fun z ↦
    z.2 ∈ (G.nextTurn π (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).support
  have hu : ∀ᵐ z ∂((G.lawFrom h π).map (Preorder.frestrictLe n) ⊗ₘ
      G.turnKernel π n), u z := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (Set.to_countable _).measurableSet
    · apply ae_of_all
      intro z
      rw [ae_iff_of_countable]
      intro y hy
      change (G.nextTurn π (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure {y} ≠ 0 at hy
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hy
      exact (PMF.mem_support_iff _ _).2 hy
  have he : (G.lawFrom h π).map (Preorder.frestrictLe n) ⊗ₘ G.turnKernel π n =
      (G.lawFrom h π).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [he] at hu
  exact ae_of_ae_map (by fun_prop) hu

private theorem sum_full_blocks' (f : ℕ → ℝ) (N D : ℕ) :
    ∑ t ∈ Finset.range (N * D), f t =
      ∑ k ∈ Finset.range N, ∑ n : Fin D, f (k * D + n.val) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    rw [Fin.sum_univ_eq_sum_range fun j ↦ f (N * D + j)]

def pathNext (z : game.Stage) : State := nextState z.1 z.2

theorem pathNext_eq (z : game.Stage) :
    game.transition z.1 z.2 = PMF.pure (pathNext z) := rfl

variable (d : ℕ) (count : game.Stage → Option Player → ℕ)
  (hcount : ∀ z, ∑ i, count z i = d + 1)

local notation "sched" => (fun z : game.Stage ↦ scheduleOf (count z) (d+1) (hcount z))
local notation "E" => encoded game pathNext d sched
local notation "enc" => encodeHistory game pathNext d sched pathNext_eq
local notation "turn" => blockTurn game pathNext d sched pathNext_eq
local notation "proj" => projectProfile game pathNext d sched pathNext_eq

/-- The block-zero turn identifies both the entire source history and action. -/
private theorem block_zero_injective :
    Function.Injective (turn (0 : Fin (d+1))) := by
  intro x y he
  rcases x with ⟨h,a⟩
  rcases y with ⟨k,b⟩
  rw [blockTurn_zero, blockTurn_zero] at he
  have hh : h = k :=
    encodeHistory_injective game pathNext d sched pathNext_eq
      (congrArg Sigma.fst he)
  subst k
  have ha : mappedActions game pathNext d sched pathNext_eq h a =
      mappedActions game pathNext d sched pathNext_eq h b := by
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
  exact congrArg (Sigma.mk h) ((mappedActions game pathNext d sched pathNext_eq h).injective ha)

/-- Almost surely every block starts with a source turn, even when the
starting history has zero probability under the original profile. -/
private theorem ae_block_start (π : (E).Profile) (h : game.History) :
    ∀ᵐ ω ∂(E).lawFrom (enc h).val π,
      ∀ k, ω (k * (d+1)) ∈ Set.range (turn (0 : Fin (d+1))) := by
  apply ae_all_iff.2
  intro k
  apply ae_of_ae_map (measurable_pi_apply (k * (d+1))).aemeasurable
  change ∀ᵐ y ∂marginal E (enc h).val π (k * (d+1)),
    y ∈ Set.range (turn (0 : Fin (d+1)))
  have hm := phase_marginal game pathNext d sched pathNext_eq π h k (0 : Fin (d+1))
  change marginal E (enc h).val π (k * (d+1) + 0) = _ at hm
  simp only [Nat.add_zero] at hm
  rw [hm]
  exact ae_map_mem_range (Set.to_countable _).measurableSet
    (measurable_of_countable _).aemeasurable

/-- A path has coherent source turns at block starts, and its remaining
turns are the forced phases of each corresponding block. -/
private theorem ae_coherent_blocks (π : (E).Profile) (h : game.History) :
    ∀ᵐ ω ∂(E).lawFrom (enc h).val π, ∃ x : ℕ → game.Turn,
      (∀ k (n : Fin (d+1)), ω (k*(d+1)+n.val) = turn n (x k)) ∧
      (∀ k, (x (k+1)).1.current = nextState (x k).1.current (x k).2) := by
  filter_upwards [ae_block_start d count hcount π h, trajectory_support E (enc h).val π]
    with ω hstarts hs
  choose x hx using hstarts
  have phases (k : ℕ) (n : ℕ) (hn : n ≤ d) :
      ω (k*(d+1)+n) = turn ⟨n, by omega⟩ (x k) := by
    induction n with
    | zero =>
      have hz : (⟨0, by omega⟩ : Fin (d+1)) = 0 := Fin.ext rfl
      simp only [Nat.add_zero, hz]
      exact (hx k).symm
    | succ n ih =>
      have hp := hs (k*(d+1)+n)
      rw [ih (by omega)] at hp
      have hnf : (⟨n, by omega⟩ : Fin (d+1)).val < d := by
        change n < d
        omega
      rw [nextTurn_padding game pathNext d sched pathNext_eq π ⟨n, by omega⟩
        hnf (x k)] at hp
      exact (PMF.mem_support_pure_iff _ _).mp hp
  refine ⟨x, fun k n ↦ phases k n.val (by omega), ?_⟩
  intro k
  have hp := hs (k*(d+1)+d)
  rw [phases k d le_rfl] at hp
  change ω (k*(d+1)+d+1) ∈
    ((E).nextTurn π (turn (Fin.last d) (x k))).support at hp
  rw [nextTurn_end game pathNext d sched pathNext_eq π (x k)] at hp
  have hi : k*(d+1)+d+1 = (k+1)*(d+1) := by rw [Nat.succ_mul]; omega
  rw [hi, ← hx (k+1)] at hp
  obtain ⟨y,hy,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  have hyx : y = x (k+1) := block_zero_injective d count hcount he
  subst y
  have hstate := (game.nextTurn_history_of_mem_support (proj π) (x k) (x (k+1)) hy).2.1
  change (PMF.pure (nextState (x k).1.current (x k).2)) (x (k+1)).1.current ≠ 0 at hstate
  by_contra hn
  exact hstate (PMF.pure_apply_of_ne _ _ hn)

/-- Almost every path in the prize game has a limit of its averages along
the complete blocks. This holds for all players, including the residual
claimant if its counts are also state-only. -/
theorem unit_prize_block_converges
    (hc : ∀ (s : State) (a b : game.JointAction s) (i : Option Player),
      count ⟨s,a⟩ i = count ⟨s,b⟩ i)
    (π : (E).Profile) (h : game.History) (i : Option Player) :
    ∀ᵐ ω ∂(E).lawFrom (enc h).val π, ∃ L,
      Tendsto (fun N : ℕ ↦ ((E).rewardProcess i).average (N*(d+1)) ω)
        atTop (𝓝 L) := by
  filter_upwards [ae_coherent_blocks d count hcount π h] with ω hw
  obtain ⟨x,hphase,hstep⟩ := hw
  obtain ⟨s,hs⟩ := convergent_states x hstep
  let c : ℝ := count ⟨s, live⟩ i
  have hcountconv : Tendsto (fun k : ℕ ↦ (count (x k).stage i : ℝ)) atTop (𝓝 c) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    exact hs.mono (fun k hk ↦ by
      rcases he : x k with ⟨h',a'⟩
      rw [he] at hk
      change h'.current = s at hk
      dsimp only [c]
      rw [he]
      change (count ⟨h'.current,a'⟩ i : ℝ) = _
      rw [← hk]
      exact congrArg (fun n : ℕ ↦ (n : ℝ)) (hc h'.current a' live i))
  have hfull (N : ℕ) :
      ((E).rewardProcess i).average (N*(d+1)) ω =
        ((d+1 : ℕ) : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (count (x k).stage i : ℝ)) := by
    rw [BoundedPayoffs.Process.average, sum_full_blocks']
    have hsum (k : ℕ) : (∑ n : Fin (d+1),
        ((E).rewardProcess i).reward (k*(d+1)+n.val) ω) = (count (x k).stage i : ℝ) := by
      change (∑ n : Fin (d+1), (E).stageReward i (ω (k*(d+1)+n.val))) = _
      simp_rw [hphase]
      exact realized_ticket_total game pathNext d pathNext_eq count hcount (x k) i
    simp_rw [hsum]
    push_cast
    rw [mul_inv]
    ring
  refine ⟨((d+1 : ℕ) : ℝ)⁻¹ * c, ?_⟩
  exact (tendsto_congr hfull).2 (hcountconv.cesaro.const_mul ((d+1 : ℕ) : ℝ)⁻¹)

#print axioms unit_prize_block_converges

/-- The bounded remainder of an incomplete final block vanishes in every
trajectory average. -/
theorem unit_prize_average_converges
    (hc : ∀ (s : State) (a b : game.JointAction s) (i : Option Player),
      count ⟨s,a⟩ i = count ⟨s,b⟩ i)
    (π : (E).Profile) (h : game.History) (i : Option Player) :
    ∀ᵐ ω ∂(E).lawFrom (enc h).val π, ∃ L,
      Tendsto (fun N : ℕ ↦ ((E).rewardProcess i).average N ω) atTop (𝓝 L) := by
  filter_upwards [unit_prize_block_converges d count hcount hc π h i] with ω hω
  obtain ⟨L,hL⟩ := hω
  exact ⟨L, tendsto_full_average_of_blockAverage (fun k ↦ (E).stageReward i (ω k))
    (E).rewardBound L (d+1) (Nat.succ_pos _) (fun n ↦ (E).norm_stageReward_le i (ω n)) hL⟩

/-- Dominated convergence identifies the expected pathwise lower limit
with the expected average limit for the actual encoded profile. -/
theorem unit_prize_expected_converges
    (hc : ∀ (s : State) (a b : game.JointAction s) (i : Option Player),
      count ⟨s,a⟩ i = count ⟨s,b⟩ i)
    (π : (E).Profile) (h : game.History) (i : Option Player) :
    Tendsto ((E).expectedAverageFrom (enc h).val π i) atTop
      (𝓝 ((E).expectedPathLiminfFrom (enc h).val π i)) :=
  Transfer.of_ae_convergence ((E).rewardProcess i) ((E).lawFrom (enc h).val π)
    (unit_prize_average_converges d count hcount hc π h i)

#print axioms unit_prize_average_converges
#print axioms unit_prize_expected_converges

end
end Cardozo
