module

public import FinalContradiction
public import PeriodicCalendar
public import Mathlib.Data.Nat.Periodic

@[expose] public section

namespace Cardozo

open Filter
open scoped BigOperators Topology Classical

noncomputable section

/-- Extract and repeat a close cut block from an actual FC profile. -/
theorem actual_periodic (σ : game.Profile)
    (hr : game.SubgameLongRun .pathLiminf σ (tolerance/2)) :
    ∃ (D : Calendar) (k : ℕ), 0 < k ∧
      (∀ t, D.p (t+k) = D.p t ∧ D.u (t+k) = D.u t ∧ D.b (t+k) = D.b t) ∧
      (∀ n, Tendsto (D.reach n) atTop (𝓝 0)) ∧
      (∀ n i, Tendsto (D.opposingReach n i) atTop (𝓝 0)) := by
  exact (extractCalendar σ hr).periodicize_proper (extractCalendar_halfCut σ hr) game.rewardBound
    (fun n i ↦ ⟨calendarValue_bound σ n i, bestValue_bound σ n i⟩)
    (fun n i ↦ (regret_bounds σ hr n i).2)

namespace Calendar

variable (C : Calendar)

theorem periodic_label_bound {k : ℕ} (hk : 0 < k)
    (hu : Function.Periodic C.u k) (hb : Function.Periodic C.b k) :
    ∃ M : ℝ, ∀ n i, |C.u n i| ≤ M ∧ |C.b n i| ≤ M := by
  let B : ℝ := ∑ a : Fin k × Player, (|C.u a.1 a.2| + |C.b a.1 a.2|)
  refine ⟨B, fun n i ↦ ?_⟩
  have hu' := congrFun (hu.map_mod_nat n) i
  have hb' := congrFun (hb.map_mod_nat n) i
  let a : Fin k × Player := (⟨n % k, Nat.mod_lt n hk⟩, i)
  have hsum : |C.u (n%k) i| + |C.b (n%k) i| ≤ B := by
    exact Finset.single_le_sum (f := fun t : Fin k × Player ↦
      |C.u t.1 t.2| + |C.b t.1 t.2|)
      (fun t _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
  rw [hu',hb'] at hsum
  exact ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) hsum,
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) hsum⟩

theorem upper_zero_proper (B : ℝ) (hb : ∀ t i, |C.u t i| ≤ B)
    (proper : ∀ n, Tendsto (C.reach n) atTop (𝓝 0)) (n : ℕ) :
    C.u n 0 ≤ 1.01 := by
  let d := C.exitLaw n (proper n)
  have h := d.moment_mono (fun a ↦ prize a 0) (fun _ ↦ 1.01) (by
    intro a _
    have hp := (prize_bounds a 0).2
    norm_num [upperQ] at hp ⊢
    exact hp)
  rw [d.moment_const] at h
  change d.payoff 0 ≤ _ at h
  rw [C.payoff_eq n (proper n) 0 B (fun t ↦ hb t 0)] at h
  exact h

theorem payoff_bounds_proper (B : ℝ) (hb : ∀ t i, |C.u t i| ≤ B)
    (proper : ∀ n, Tendsto (C.reach n) atTop (𝓝 0)) (n : ℕ) (i : Player) :
    (lowerQ i : ℝ) ≤ C.u n i ∧ C.u n i ≤ (upperQ i : ℝ) := by
  let d := C.exitLaw n (proper n)
  have hlo := d.moment_mono (fun _ ↦ (lowerQ i : ℝ)) (fun a ↦ prize a i)
    (fun a _ ↦ (prize_bounds a i).1)
  have hup := d.moment_mono (fun a ↦ prize a i) (fun _ ↦ (upperQ i : ℝ))
    (fun a _ ↦ (prize_bounds a i).2)
  rw [d.moment_const] at hlo hup
  change _ ≤ d.payoff i at hlo
  change d.payoff i ≤ _ at hup
  rw [C.payoff_eq n (proper n) i B (fun t ↦ hb t i)] at hlo hup
  exact ⟨hlo,hup⟩

theorem small_core_disj (n : ℕ) (h : ∃ i : Player, i ≠ 0 ∧ C.u n i < 0.00003) :
    C.u n 1 < 0.00003 ∨ C.u n 2 < 0.00003 ∨ C.u n 3 < 0.00003 ∨ C.u n 4 < 0.00003 := by
  obtain ⟨i,hi,hv⟩ := h
  fin_cases i
  · contradiction
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr (Or.inl hv))
  · exact Or.inr (Or.inr (Or.inr hv))

#print axioms actual_periodic
#print axioms periodic_label_bound
#print axioms upper_zero_proper

end Calendar

end

end Cardozo
