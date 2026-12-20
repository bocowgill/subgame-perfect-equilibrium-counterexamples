module

public import Deadline
public import Transfer
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Uniform Bellman bounds on actual FC histories, including null histories.
This module proves sufficiency. It does not assume a discount, a finite
strategy space or a bound on the number of different public records.
-/

noncomputable section

open StochasticGame DeterministicGame Filter
open scoped Classical Topology

namespace UniformBounds

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}
  {σ : G.Profile} {v : I → S → ℝ} {ε : ℝ}

abbrev total (σ : G.Profile) (i : I) (N : ℕ) (h : G.History) : ℝ :=
  (RelativeRows.nominal G).historyTotal (by simp) σ i N h

def step (π : G.Profile) (i : I) (h : G.History) (f : G.History → ℝ) : ℝ :=
  ∑ a, (G.jointPMF π h a).toReal * (G.reward i h.current a +
    ∑ t, (G.transition h.current a t).toReal * feasibleContinuation G h f a t)

theorem total_succ (π : G.Profile) (i : I) (N : ℕ) (h : G.History) :
    total π i (N + 1) h = step π i h (total π i N) :=
  (RelativeRows.nominal G).historyTotal_succ (by simp) π i N h

theorem average_total (π : G.Profile) (i : I) (N : ℕ) (h : G.History) :
    G.expectedAverageFrom h π i N = (N : ℝ)⁻¹ * total π i N h := by
  rw [← RelativeRows.nominal_expectedAverageFrom, RelativeRows.expectedAverage_eq_historyTotal]

theorem total_zero (π : G.Profile) (i : I) (h : G.History) :
    total π i 0 h = 0 :=
  (RelativeRows.nominal G).historyTotal_zero (by simp) π i h


theorem step_mono (π : G.Profile) (i : I) (h : G.History)
    {f g : G.History → ℝ} (hle : ∀ k, f k ≤ g k) :
    step π i h f ≤ step π i h g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (add_le_add le_rfl <| Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (by
        unfold feasibleContinuation
        split <;> first | exact hle _ | exact le_rfl)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- Terminal-free finite horizon induction. The bounds may grow arbitrarily
with the history and need not be stationary or even affine in the horizon. -/
theorem sandwich {π : G.Profile} {i : I} (L U : ℕ → G.History → ℝ)
    (l0 : ∀ h, L 0 h ≤ 0) (u0 : ∀ h, 0 ≤ U 0 h)
    (ls : ∀ n h, L (n+1) h ≤ step π i h (L n))
    (us : ∀ n h, step π i h (U n) ≤ U (n+1) h)
    (n : ℕ) (h : G.History) : L n h ≤ total π i n h ∧ total π i n h ≤ U n h :=
  Nat.rec (motive := fun n ↦ ∀ h, L n h ≤ total π i n h ∧ total π i n h ≤ U n h)
    (fun k ↦ ⟨(l0 k).trans_eq (total_zero π i k).symm,
      (total_zero π i k).trans_le (u0 k)⟩)
    (fun k ih z ↦ ⟨((ls k z).trans (step_mono π i z fun w ↦ (ih w).1)).trans_eq
      (total_succ π i k z).symm, (total_succ π i k z).trans_le <|
        (step_mono π i z (fun w ↦ (ih w).2)).trans (us k z)⟩) n h

abbrev opt (σ : G.Profile) (i : I) (N : ℕ) (h : G.History) : ℝ :=
  bestTotal (RelativeRows.nominal G) σ i N h

theorem step_le_opt (σ : G.Profile) (i : I) (τ : G.Strategy i) (n : ℕ) (h : G.History) :
    step (G.revise σ i τ) i h (opt σ i n) ≤ opt σ i (n+1) h :=
  (responseScore_eq σ i τ h (fun a ↦ G.reward i h.current a +
    ∑ t, (G.transition h.current a t).toReal *
      feasibleContinuation G h (opt σ i n) a t)).le.trans
        (mixedScore_le_bestTotal (RelativeRows.nominal G) σ i n h (τ h))

theorem bound (π : G.Profile) (i : I) (U : ℕ → G.History → ℝ)
    (u0 : ∀ h, 0 ≤ U 0 h) (us : ∀ n h, step π i h (U n) ≤ U (n+1) h)
    (n : ℕ) (h : G.History) : total π i n h ≤ U n h :=
  (sandwich (π := π) (i := i) (total π i) U (fun k ↦ (total_zero π i k).le)
    u0 (fun m k ↦ (total_succ π i m k).le) us n h).2

/-- A family of local comparisons with a single table for all deviations.
A row of [step] sees only the distribution used at the given history. -/
structure Table (σ : G.Profile) (ε : ℝ) where
  value : I → ℕ → G.History → ℝ
  zero : ∀ i h, 0 ≤ value i 0 h
  advance : ∀ i (τ : G.Strategy i) n h,
    step (G.revise σ i τ) i h (value i n) ≤ value i (n+1) h
  tail : ∀ h : G.History, ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, K ≤ n → ∀ i,
    (n : ℝ)⁻¹ * value i n h ≤ G.expectedAverageFrom h σ i n + ε

theorem Table.sufficient (T : Table σ ε) : G.SubgameUniform σ ε :=
  fun h ↦ (T.tail h).imp fun _ hk ↦ ⟨hk.1, fun n hn i τ ↦
    (average_total (G.revise σ i τ) i n h).trans_le <|
      (mul_le_mul_of_nonneg_left
        (bound (G.revise σ i τ) i (T.value i) (T.zero i) (T.advance i τ) n h)
        (inv_nonneg.mpr (Nat.cast_nonneg n))).trans (hk.2 n hn i)⟩

theorem attain (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    G.expectedAverageFrom h
      (G.revise σ i (bestResponse (RelativeRows.nominal G) σ i (h.length + n))) i n =
      (n : ℝ)⁻¹ * opt σ i n h :=
  (average_total _ _ _ _).trans (congrArg ((n : ℝ)⁻¹ * ·)
    (bestResponse_attains (RelativeRows.nominal G) (by simp) σ i _ n h rfl))

/-- Exact equivalence at a fixed tolerance with the required order of the
cutoffs. Necessity permits a different maximizing deviation at each n. -/
theorem table_iff : Nonempty (Table σ ε) ↔ G.SubgameUniform σ ε :=
  ⟨fun h ↦ h.elim Table.sufficient, fun e ↦ ⟨{
    value := opt σ
    zero := fun _ _ ↦ by simp [opt, bestTotal]
    advance := step_le_opt σ
    tail := fun h ↦ (e h).imp fun _ hk ↦ ⟨hk.1, fun n hn i ↦
      (attain σ i n h).symm.trans_le (hk.2 n hn i _)⟩
  }⟩⟩

#print axioms table_iff
/-- The payoff requirement is only at original starts. -/
def Close (σ : G.Profile) (v : I → S → ℝ) (ε : ℝ) : Prop :=
  ∀ s i, ∀ᶠ n in atTop, |G.expectedAverage s σ i n - v i s| ≤ ε

theorem complete_iff :
    (Close σ v ε ∧ Nonempty (Table σ ε)) ↔
    (G.UniformWitness σ v ε ∧ G.SubgameUniform σ ε) := by
  rw [table_iff]
  refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨fun s i ↦ h.1.elim fun N hn ↦
    (eventually_ge_atTop N).mono fun k hk ↦ (hn.2 s i k hk).1, h.2⟩⟩
  have hev : ∀ᶠ n in atTop, ∀ s i, |G.expectedAverage s σ i n - v i s| ≤ ε ∧
      ∀ τ : G.Strategy i, G.expectedAverage s (G.revise σ i τ) i n ≤
        G.expectedAverage s σ i n + ε :=
    eventually_all.mpr fun s ↦ eventually_all.mpr fun i ↦
      (h.1 s i).and ((h.2 (.initial s)).elim fun N hN ↦
        (eventually_ge_atTop N).mono fun k hk τ ↦ hN.2 k hk i τ)
  exact (eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and hev)).imp fun N hN ↦
    ⟨(hN N le_rfl).1, fun s i k hk ↦ (hN k hk).2 s i⟩

#print axioms complete_iff

def line (w b : G.History → ℝ) (n : ℕ) (h : G.History) : ℝ := n * w h + b h

/-- An affine certificate. The intercepts need not be uniformly bounded in h. -/
structure Affine (σ : G.Profile) (v : I → S → ℝ) (ε : ℝ) where
  price : I → G.History → ℝ
  origin : ∀ i s, price i (.initial s) = v i s
  down : I → G.History → ℝ
  up : I → G.History → ℝ
  down_le : ∀ i h, down i h ≤ 0
  up_ge : ∀ i h, 0 ≤ up i h
  low : ∀ i n h, line (fun k ↦ price i k - ε / 4) (down i) (n+1) h ≤
    step σ i h (line (fun k ↦ price i k - ε / 4) (down i) n)
  high : ∀ i (τ : G.Strategy i) n h, step (G.revise σ i τ) i h
    (line (fun k ↦ price i k + ε / 4) (up i) n) ≤
    line (fun k ↦ price i k + ε / 4) (up i) (n+1) h

omit [Fintype I] [Fintype S] in
theorem line_tendsto (w b : G.History → ℝ) (h : G.History) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * line w b n h) atTop (𝓝 (w h)) := by
  have ha := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (b h)
  have hb : Tendsto (fun n : ℕ ↦ w h + (n : ℝ)⁻¹ * b h) atTop (𝓝 (w h)) := by
    simpa [Function.comp_def] using ha.const_add (w h)
  exact hb.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ by
    simp [line, mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)])

namespace Affine

variable (A : Affine σ v ε)

abbrev L (i : I) := line (fun k ↦ A.price i k - ε / 4) (A.down i)
abbrev U (i : I) := line (fun k ↦ A.price i k + ε / 4) (A.up i)

theorem honest_low (i : I) (n : ℕ) (h : G.History) :
    A.L i n h ≤ total σ i n h :=
  (sandwich (π := σ) (i := i) (A.L i) (total σ i)
    (fun k ↦ by simpa [L, line] using A.down_le i k)
    (fun k ↦ (total_zero σ i k).symm.le)
    (A.low i) (fun m k ↦ (total_succ σ i m k).symm.le) n h).1

theorem revised_high (i : I) (τ : G.Strategy i) (n : ℕ) (h : G.History) :
    total (G.revise σ i τ) i n h ≤ A.U i n h :=
  bound _ _ (A.U i) (fun k ↦ by simpa [U, line] using A.up_ge i k)
    (A.high i τ) n h

theorem honest_high (i : I) (n : ℕ) (h : G.History) :
    total σ i n h ≤ A.U i n h := by
  simpa [Game.revise] using A.revised_high i (σ i) n h

theorem eventual (he : 0 < ε) (i : I) (h : G.History) :
    ∀ᶠ n : ℕ in atTop, A.price i h - ε/2 ≤ G.expectedAverageFrom h σ i n ∧
      G.expectedAverageFrom h σ i n ≤ A.price i h + ε/2 ∧
      (n : ℝ)⁻¹ * A.U i n h ≤ A.price i h + ε/2 := by
  have hl := (line_tendsto (fun k ↦ A.price i k - ε/4) (A.down i) h).eventually
    (le_mem_nhds (show A.price i h - ε/2 < A.price i h - ε/4 from by linarith))
  have hu := (line_tendsto (fun k ↦ A.price i k + ε/4) (A.up i) h).eventually
    (ge_mem_nhds (show A.price i h + ε/4 < A.price i h + ε/2 from by linarith))
  exact (hl.and hu).mono fun n hb ↦ ⟨(hb.1.trans
    (mul_le_mul_of_nonneg_left (A.honest_low i n h) (inv_nonneg.mpr (Nat.cast_nonneg n)))).trans_eq
      (average_total σ i n h).symm, (average_total σ i n h).trans_le
        ((mul_le_mul_of_nonneg_left (A.honest_high i n h)
          (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hb.2), hb.2⟩
end Affine

def Affine.asTable (A : Affine σ v ε) (he : 0 < ε) : Table σ ε where
  value := A.U
  zero := fun i h ↦ by simpa [Affine.U, line] using A.up_ge i h
  advance := A.high
  tail := fun h ↦
    let ev := eventually_all.mpr (fun i ↦ A.eventual he i h)
    (eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and ev)).imp fun n hn ↦
      ⟨(hn n le_rfl).1, fun k hk i ↦
        let hki := (hn k hk).2 i
        show (k : ℝ)⁻¹ * A.U i k h ≤ G.expectedAverageFrom h σ i k + ε from by
          linarith only [hki.1, hki.2.2]⟩

theorem Affine.sufficient (A : Affine σ v ε) (he : 0 < ε) :
    G.UniformWitness σ v ε ∧ G.SubgameUniform σ ε :=
  complete_iff.mp ⟨fun s i ↦ (A.eventual he i (.initial s)).mono fun n hn ↦
    show |G.expectedAverageFrom (.initial s) σ i n - v i s| ≤ ε from
      abs_le.mpr ⟨by linarith only [hn.1, A.origin i s, he],
                  by linarith only [hn.2.1, A.origin i s, he]⟩,
    ⟨A.asTable he⟩⟩

#print axioms Affine.sufficient
end UniformBounds
