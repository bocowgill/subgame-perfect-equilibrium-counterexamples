module

public import CalendarIntervals
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace Cardozo

open scoped BigOperators Classical NNReal Topology
open Filter Metric

noncomputable section

namespace Calendar

variable (C : Calendar)

/-- The survival probability of all the opponents over a finite block. -/
def opposingReach (cal : Calendar) (n : ℕ) (i : Player) : ℕ → ℝ
  | 0 => 1
  | k+1 => opposingReach cal n i k * opponentsSurvival (cal.p (n+k)) i

theorem opposingReach_nonneg (n : ℕ) (i : Player) (k : ℕ) :
    0 ≤ C.opposingReach n i k := by
  induction k with
  | zero => simp [opposingReach]
  | succ k ih => exact mul_nonneg ih (C.opposing_unit (n+k) i).1

theorem opposingReach_le_one (n : ℕ) (i : Player) (k : ℕ) :
    C.opposingReach n i k ≤ 1 := by
  induction k with
  | zero => simp [opposingReach]
  | succ k ih =>
    exact (mul_le_mul_of_nonneg_left (C.opposing_unit (n+k) i).2
      (C.opposingReach_nonneg n i k)).trans_eq (mul_one _) |>.trans ih

theorem opposingReach_split (n k l : ℕ) (i : Player) :
    C.opposingReach n i (k+l) =
      C.opposingReach n i k * C.opposingReach (n+k) i l := by
  induction l with
  | zero => simp [opposingReach]
  | succ l ih =>
    rw [Nat.add_succ, opposingReach, opposingReach, ih, Nat.add_assoc]
    ring

theorem opposingReach_antitone (n : ℕ) (i : Player) :
    Antitone (C.opposingReach n i) := by
  intro k l h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [C.opposingReach_split]
  simpa using mul_le_mul_of_nonneg_left (C.opposingReach_le_one (n+k) i j)
    (C.opposingReach_nonneg n i k)

theorem reach_le_opposingReach (n : ℕ) (i : Player) (k : ℕ) :
    C.reach n k ≤ C.opposingReach n i k := by
  induction k with
  | zero => simp [reach, opposingReach]
  | succ k ih =>
    rw [reach, opposingReach]
    apply mul_le_mul ih _ (survival_unit _ (C.unit (n+k))).1
      (C.opposingReach_nonneg n i k)
    rw [survival_factor (C.p (n+k)) i]
    simpa using mul_le_mul_of_nonneg_right (show 1 - C.p (n+k) i ≤ 1 by
      linarith [(C.unit (n+k) i).1]) (C.opposing_unit (n+k) i).1

/-- Get a shared finite block from individual rival-survival cutoffs. -/
theorem common_half_cut (h : ∀ n i, ∃ k, C.opposingReach n i k ≤ 1/2) (n : ℕ) :
    ∃ k > 0, ∀ i, C.opposingReach n i k ≤ 1/2 := by
  choose l hl using h n
  let k := 1 + ∑ i, l i
  refine ⟨k, by dsimp [k]; omega, fun i ↦ ?_⟩
  have hi : l i ≤ ∑ j, l j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (l j)) (Finset.mem_univ i)
  exact (C.opposingReach_antitone n i (by dsimp [k]; omega : l i ≤ k)).trans (hl i)

/-- Honest terminal-value map of a finite block. -/
def honestBlock (cal : Calendar) (i : Player) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => x
  | k+1, n, x => oneDate (cal.p n) i (honestBlock cal i k (n+1) x)

/-- Optimal unilateral terminal-value map of a finite block. -/
def bestBlock (cal : Calendar) (i : Player) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => x
  | k+1, n, x => max (quitValue (cal.p n) i)
      (waitValue (cal.p n) i (bestBlock cal i k (n+1) x))

theorem honestBlock_correct (n k : ℕ) (i : Player) :
    C.honestBlock i k n (C.u (n+k) i) = C.u n i := by
  induction k generalizing n with
  | zero => simp [honestBlock]
  | succ k ih =>
    rw [honestBlock, show n+(k+1) = n+1+k by omega, ih, ← C.honest]

theorem bestBlock_correct (n k : ℕ) (i : Player) :
    C.bestBlock i k n (C.b (n+k) i) = C.b n i := by
  induction k generalizing n with
  | zero => simp [bestBlock]
  | succ k ih =>
    rw [bestBlock, show n+(k+1) = n+1+k by omega, ih, ← C.best]

theorem honestBlock_split (n k l : ℕ) (i : Player) (x : ℝ) :
    C.honestBlock i (k+l) n x = C.honestBlock i k n (C.honestBlock i l (n+k) x) := by
  induction k generalizing n with
  | zero => simp [honestBlock]
  | succ k ih =>
    rw [show k+1+l=k+l+1 by omega, honestBlock, honestBlock, ih,
      show n+1+k=n+(k+1) by omega]

theorem bestBlock_split (n k l : ℕ) (i : Player) (x : ℝ) :
    C.bestBlock i (k+l) n x = C.bestBlock i k n (C.bestBlock i l (n+k) x) := by
  induction k generalizing n with
  | zero => simp [bestBlock]
  | succ k ih =>
    rw [show k+1+l=k+l+1 by omega, bestBlock, bestBlock, ih,
      show n+1+k=n+(k+1) by omega]

private theorem reach_front (n k : ℕ) :
    C.reach n (k+1) = jointSurvival (C.p n) * C.reach (n+1) k := by
  rw [show k+1=1+k by omega, C.reach_split]
  simp [reach]

private theorem opposingReach_front (n k : ℕ) (i : Player) :
    C.opposingReach n i (k+1) =
      opponentsSurvival (C.p n) i * C.opposingReach (n+1) i k := by
  rw [show k+1=1+k by omega, C.opposingReach_split]
  simp [opposingReach]

theorem honestBlock_dist (n k : ℕ) (i : Player) (x y : ℝ) :
    dist (C.honestBlock i k n x) (C.honestBlock i k n y)
      ≤ C.reach n k * dist x y := by
  induction k generalizing n with
  | zero => simp [honestBlock, reach]
  | succ k ih =>
    rw [honestBlock, honestBlock, C.reach_front, mul_assoc]
    rw [linear_oneDate _ _ (C.honestBlock i k (n+1) x),
      linear_oneDate _ _ (C.honestBlock i k (n+1) y), Real.dist_eq,
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (survival_unit _ (C.unit n)).1, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (ih (n+1)) (survival_unit _ (C.unit n)).1

theorem bestBlock_dist (n k : ℕ) (i : Player) (x y : ℝ) :
    dist (C.bestBlock i k n x) (C.bestBlock i k n y)
      ≤ C.opposingReach n i k * dist x y := by
  induction k generalizing n with
  | zero => simp [bestBlock, opposingReach]
  | succ k ih =>
    rw [bestBlock, bestBlock, C.opposingReach_front, mul_assoc]
    calc
      _ ≤ dist (waitValue (C.p n) i (C.bestBlock i k (n+1) x))
          (waitValue (C.p n) i (C.bestBlock i k (n+1) y)) := by
        rw [Real.dist_eq, Real.dist_eq, max_comm (quitValue _ _) _, max_comm (quitValue _ _) _]
        exact abs_max_sub_max_le_abs _ _ _
      _ = opponentsSurvival (C.p n) i *
          dist (C.bestBlock i k (n+1) x) (C.bestBlock i k (n+1) y) := by
        rw [linear_wait _ _ (C.bestBlock i k (n+1) x),
          linear_wait _ _ (C.bestBlock i k (n+1) y), Real.dist_eq,
          add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
          abs_of_nonneg (C.opposing_unit n i).1, ← Real.dist_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih (n+1)) (C.opposing_unit n i).1

theorem honestBlock_mono (n k : ℕ) (i : Player) : Monotone (C.honestBlock i k n) := by
  induction k generalizing n with
  | zero => intro x y h; exact h
  | succ k ih =>
    intro x y h
    rw [honestBlock, honestBlock, linear_oneDate _ _ (C.honestBlock i k (n+1) x),
      linear_oneDate _ _ (C.honestBlock i k (n+1) y)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (n+1) h)
      (survival_unit _ (C.unit n)).1) _

theorem bestBlock_mono (n k : ℕ) (i : Player) : Monotone (C.bestBlock i k n) := by
  induction k generalizing n with
  | zero => intro x y h; exact h
  | succ k ih =>
    intro x y h
    rw [bestBlock, bestBlock, linear_wait _ _ (C.bestBlock i k (n+1) x),
      linear_wait _ _ (C.bestBlock i k (n+1) y)]
    exact max_le_max le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left (ih (n+1) h)
      (C.opposing_unit n i).1) _)

theorem honestBlock_le_bestBlock (n k : ℕ) (i : Player) (x : ℝ) :
    C.honestBlock i k n x ≤ C.bestBlock i k n x := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [honestBlock, bestBlock, oneDate_mix]
    have hp := C.unit n i
    have hw : waitValue (C.p n) i (C.honestBlock i k (n+1) x) ≤
        waitValue (C.p n) i (C.bestBlock i k (n+1) x) := by
      rw [linear_wait _ _ (C.honestBlock i k (n+1) x), linear_wait _ _ (C.bestBlock i k (n+1) x)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (n+1))
        (C.opposing_unit n i).1) _
    nlinarith only [mul_le_mul_of_nonneg_left
      (le_max_left (quitValue (C.p n) i) (waitValue (C.p n) i (C.bestBlock i k (n+1) x))) hp.1,
      mul_le_mul_of_nonneg_left (hw.trans (le_max_right (quitValue (C.p n) i) _))
        (sub_nonneg.mpr hp.2)]

theorem honestBlock_contraction (n k : ℕ) (i : Player)
    (h : C.opposingReach n i k ≤ 1/2) :
    ContractingWith (1/2 : ℝ≥0) (C.honestBlock i k n) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hh := (C.reach_le_opposingReach n i k).trans h
  simpa using (C.honestBlock_dist n k i x y).trans (mul_le_mul_of_nonneg_right hh dist_nonneg)

theorem bestBlock_contraction (n k : ℕ) (i : Player)
    (h : C.opposingReach n i k ≤ 1/2) :
    ContractingWith (1/2 : ℝ≥0) (C.bestBlock i k n) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa using (C.bestBlock_dist n k i x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)

/-- At close cuts the two infinite repetitions' fixed points are close to the old terminal
labels, and the best-response label dominates the honest label. -/
theorem fixed_labels (n k : ℕ) (i : Player) (δ : ℝ)
    (h : C.opposingReach n i k ≤ 1/2)
    (hu : dist (C.u (n+k) i) (C.u n i) ≤ δ)
    (hb : dist (C.b (n+k) i) (C.b n i) ≤ δ) :
    ∃ u b : ℝ, C.honestBlock i k n u = u ∧ C.bestBlock i k n b = b ∧ u ≤ b ∧
      dist (C.u (n+k) i) u ≤ 2*δ ∧ dist (C.b (n+k) i) b ≤ 2*δ := by
  let hf := C.honestBlock_contraction n k i h
  let hg := C.bestBlock_contraction n k i h
  let u := hf.fixedPoint
  let b := hg.fixedPoint
  have huf : C.honestBlock i k n u = u := hf.fixedPoint_isFixedPt
  have hbf : C.bestBlock i k n b = b := hg.fixedPoint_isFixedPt
  have hcu := hf.dist_fixedPoint_le (C.u (n+k) i)
  have hcb := hg.dist_fixedPoint_le (C.b (n+k) i)
  have hle : u ≤ b := by
    by_contra! hn
    have hhb := C.honestBlock_le_bestBlock n k i b
    rw [hbf] at hhb
    have hc := hf.dist_le_mul u b
    rw [huf, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hn.le),
      abs_of_nonneg (sub_nonneg.mpr (hhb.trans hn.le))] at hc
    norm_num at hc
    linarith
  refine ⟨u,b,huf,hbf,hle,?_,?_⟩
  · rw [C.honestBlock_correct] at hcu
    norm_num at hcu
    linarith
  · rw [C.bestBlock_correct] at hcb
    norm_num at hcb
    linarith

private theorem mod_succ_boundary (t k : ℕ) (h : t % k + 1 = k) :
    (t+1) % k = 0 := by
  rw [← Nat.mod_add_mod, h, Nat.mod_self]

private theorem mod_succ_interior (t k : ℕ) (h : t % k + 1 < k) :
    (t+1) % k = t % k + 1 := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]

def repeatP (n k : ℕ) (t : ℕ) : ProbVector := C.p (n+t%k)

def repeatU (n k : ℕ) (u : Player → ℝ) (t : ℕ) (i : Player) :=
  C.honestBlock i (k-t%k) (n+t%k) (u i)

def repeatB (n k : ℕ) (b : Player → ℝ) (t : ℕ) (i : Player) :=
  C.bestBlock i (k-t%k) (n+t%k) (b i)

theorem repeatU_step (n k : ℕ) (hk : 0 < k) (u : Player → ℝ)
    (hu : ∀ i, C.honestBlock i k n (u i) = u i) (t : ℕ) (i : Player) :
    C.repeatU n k u t i = oneDate (C.repeatP n k t) i (C.repeatU n k u (t+1) i) := by
  unfold repeatU repeatP
  have hm := Nat.mod_lt t hk
  by_cases he : t%k+1 = k
  · rw [mod_succ_boundary t k he, Nat.sub_zero, Nat.add_zero, hu,
      show k-t%k = 1 by omega, honestBlock, honestBlock]
  · have hlt : t%k+1<k := by omega
    rw [mod_succ_interior t k hlt,
      show k-t%k = (k-(t%k+1))+1 by omega, honestBlock, Nat.add_assoc]

theorem repeatB_step (n k : ℕ) (hk : 0 < k) (b : Player → ℝ)
    (hb : ∀ i, C.bestBlock i k n (b i) = b i) (t : ℕ) (i : Player) :
    C.repeatB n k b t i = max (quitValue (C.repeatP n k t) i)
      (waitValue (C.repeatP n k t) i (C.repeatB n k b (t+1) i)) := by
  unfold repeatB repeatP
  have hm := Nat.mod_lt t hk
  by_cases he : t%k+1 = k
  · rw [mod_succ_boundary t k he, Nat.sub_zero, Nat.add_zero, hb,
      show k-t%k = 1 by omega, bestBlock, bestBlock]
  · have hlt : t%k+1<k := by omega
    rw [mod_succ_interior t k hlt,
      show k-t%k = (k-(t%k+1))+1 by omega, bestBlock, Nat.add_assoc]

theorem repeatU_close (n k t : ℕ) (i : Player) (u : Player → ℝ) (hk : 0 < k)
    (δ : ℝ) (hδ : 0 ≤ δ) (hc : dist (C.u (n+k) i) (u i) ≤ δ) :
    dist (C.u (n+t%k) i) (C.repeatU n k u t i) ≤ δ := by
  have hm := Nat.mod_lt t hk
  have he : n+t%k+(k-t%k)=n+k := by omega
  unfold repeatU
  rw [← C.honestBlock_correct (n+t%k) (k-t%k) i, he]
  apply (C.honestBlock_dist _ _ _ _ _).trans
  have hreach := (C.reach_le_opposingReach (n+t%k) i (k-t%k)).trans
    (C.opposingReach_le_one _ _ _)
  exact (mul_le_mul_of_nonneg_left hc (C.reach_nonneg _ _)).trans
    (by simpa using mul_le_mul_of_nonneg_right hreach hδ)

theorem repeatB_close (n k t : ℕ) (i : Player) (b : Player → ℝ) (hk : 0 < k)
    (δ : ℝ) (hδ : 0 ≤ δ) (hc : dist (C.b (n+k) i) (b i) ≤ δ) :
    dist (C.b (n+t%k) i) (C.repeatB n k b t i) ≤ δ := by
  have hm := Nat.mod_lt t hk
  have he : n+t%k+(k-t%k)=n+k := by omega
  unfold repeatB
  rw [← C.bestBlock_correct (n+t%k) (k-t%k) i, he]
  apply (C.bestBlock_dist _ _ _ _ _).trans
  exact (mul_le_mul_of_nonneg_left hc (C.opposingReach_nonneg _ _ _)).trans
    (by simpa using mul_le_mul_of_nonneg_right (C.opposingReach_le_one _ _ _) hδ)

theorem opposingReach_congr (D : Calendar) (n m k : ℕ) (i : Player)
    (h : ∀ j < k, D.p (m+j) = C.p (n+j)) :
    D.opposingReach m i k = C.opposingReach n i k := by
  induction k with
  | zero => simp [opposingReach]
  | succ k ih =>
    rw [opposingReach, opposingReach, h k (by omega),
      ih (fun j hj ↦ h j (by omega))]

/-- A concrete close block gives a periodic calendar. At every phase both labels agree
with the originals to within a quarter of the allowed regret. -/
theorem periodicize_close (n k : ℕ) (hk : 0 < k)
    (hhalf : ∀ i, C.opposingReach n i k ≤ 1/2)
    (hsmall : ∀ t i, C.b t i - C.u t i ≤ tolerance/2)
    (hu : ∀ i, dist (C.u (n+k) i) (C.u n i) ≤ tolerance/8)
    (hb : ∀ i, dist (C.b (n+k) i) (C.b n i) ≤ tolerance/8) :
    ∃ D : Calendar, (∀ t, D.p t = C.p (n+t%k)) ∧
      (∀ t, D.p (t+k) = D.p t ∧ D.u (t+k) = D.u t ∧ D.b (t+k) = D.b t) ∧
      (∀ i, D.opposingReach 0 i k ≤ 1/2) ∧
      (∀ t i, dist (C.u (n+t%k) i) (D.u t i) ≤ tolerance/4 ∧
        dist (C.b (n+t%k) i) (D.b t i) ≤ tolerance/4) := by
  have hfix := fun i ↦ C.fixed_labels n k i (tolerance/8) (hhalf i) (hu i) (hb i)
  choose u b huf hbf hub hcu hcb using hfix
  have hT : 0 ≤ tolerance/4 := by unfold tolerance; positivity
  have hcU (t : ℕ) (i : Player) :
      dist (C.u (n+t%k) i) (C.repeatU n k u t i) ≤ tolerance/4 :=
    C.repeatU_close n k t i u hk _ hT (by linarith only [hcu i])
  have hcB (t : ℕ) (i : Player) :
      dist (C.b (n+t%k) i) (C.repeatB n k b t i) ≤ tolerance/4 :=
    C.repeatB_close n k t i b hk _ hT (by linarith only [hcb i])
  let D : Calendar :=
    { p := C.repeatP n k
      unit := fun t i ↦ C.unit (n+t%k) i
      u := C.repeatU n k u
      b := C.repeatB n k b
      honest := C.repeatU_step n k hk u huf
      best := C.repeatB_step n k hk b hbf
      nonneg_regret := fun t i ↦
        (C.honestBlock_mono _ _ _ (hub i)).trans (C.honestBlock_le_bestBlock _ _ _ _)
      small_regret := by
        intro t i
        have hu' := (abs_le.mp (by simpa only [Real.dist_eq] using hcU t i)).2
        have hb' := (abs_le.mp (by simpa only [Real.dist_eq] using hcB t i)).1
        linarith only [hu',hb',hsmall (n+t%k) i] }
  refine ⟨D, fun t ↦ rfl, ?_, ?_, fun t i ↦ ⟨hcU t i,hcB t i⟩⟩
  · intro t
    have he : (t+k)%k = t%k := Nat.add_mod_right t k
    refine ⟨?_, ?_, ?_⟩
    · simp only [D, repeatP, he]
    · funext i
      simp only [D, repeatU, he]
    · funext i
      simp only [D, repeatB, he]
  · intro i
    have hsame := C.opposingReach_congr D n 0 k i
      (fun j hj ↦ by simp [D, repeatP, Nat.mod_eq_of_lt hj])
    exact hsame ▸ hhalf i

def HalfCutProperty : Prop :=
  ∀ n : ℕ, ∃ k > 0, ∀ i, C.opposingReach n i k ≤ 1/2

def halfStep (h : C.HalfCutProperty) (n : ℕ) : ℕ :=
  Classical.choose (h n)

theorem halfStep_spec (h : C.HalfCutProperty) (n : ℕ) :
    0 < C.halfStep h n ∧ ∀ i, C.opposingReach n i (C.halfStep h n) ≤ 1/2 :=
  Classical.choose_spec (h n)

def halfCuts (cal : Calendar) (h : cal.HalfCutProperty) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | j+1 => let n := halfCuts cal h start j; n + cal.halfStep h n

theorem halfCuts_strictMono (h : C.HalfCutProperty) (start : ℕ) :
    StrictMono (C.halfCuts h start) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hpos := (C.halfStep_spec h (C.halfCuts h start j)).1
  rw [halfCuts]
  omega

/-- For any accuracy two of the successive half-survival cuts are that close in all ten
bounded payoff labels. -/
theorem close_block (h : C.HalfCutProperty) (M δ : ℝ) (hδ : 0 < δ)
    (hbounded : ∀ n i, |C.u n i| ≤ M ∧ |C.b n i| ≤ M) :
    ∃ n k : ℕ, 0 < k ∧ (∀ i, C.opposingReach n i k ≤ 1/2) ∧
      (∀ i, dist (C.u (n+k) i) (C.u n i) ≤ δ ∧
        dist (C.b (n+k) i) (C.b n i) ≤ δ) := by
  let cut := C.halfCuts h 0
  let f : ℕ → (Bool × Player → ℝ) :=
    fun j zi ↦ if zi.1 then C.b (cut j) zi.2 else C.u (cut j) zi.2
  let S : Set (Bool × Player → ℝ) := Set.Icc (fun _ ↦ -M) (fun _ ↦ M)
  have hs : IsCompact S := isCompact_Icc
  have hm : ∀ j, f j ∈ S := by
    intro j
    constructor <;> intro zi
    · cases hz : zi.1 <;> simp [f, hz, cut]
      · exact (abs_le.mp (hbounded (cut j) zi.2).1).1
      · exact (abs_le.mp (hbounded (cut j) zi.2).2).1
    · cases hz : zi.1 <;> simp [f, hz, cut]
      · exact (abs_le.mp (hbounded (cut j) zi.2).1).2
      · exact (abs_le.mp (hbounded (cut j) zi.2).2).2
  obtain ⟨v, _, φ, hφ, hconv⟩ := hs.tendsto_subseq hm
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hconv (δ/2) (by linarith)
  let a := φ j
  let b := φ (j+1)
  have hab : a < b := hφ (Nat.lt_succ_self j)
  have hcuts := C.halfCuts_strictMono h 0
  have hl : cut a < cut b := hcuts hab
  have ht : cut a + (cut b - cut a) = cut b := by omega
  have hd : dist (f b) (f a) ≤ δ := by
    have ha : dist (f a) v < δ/2 := hj j le_rfl
    have hb : dist (f b) v < δ/2 := hj (j+1) (Nat.le_succ j)
    have htri := dist_triangle (f b) v (f a)
    rw [dist_comm v (f a)] at htri
    linarith
  refine ⟨cut a, cut b-cut a, by omega, ?_, ?_⟩
  · intro i
    have hmono : cut (a+1) ≤ cut b := hcuts.monotone (show a+1≤b by omega)
    have hs' : C.halfStep h (cut a) ≤ cut b-cut a := by
      have hn : cut (a+1) = cut a+C.halfStep h (cut a) := rfl
      omega
    exact (C.opposingReach_antitone (cut a) i hs').trans
      ((C.halfStep_spec h (cut a)).2 i)
  · intro i
    rw [ht]
    exact ⟨by simpa [f] using (dist_le_pi_dist (f b) (f a) (false,i)).trans hd,
      by simpa [f] using (dist_le_pi_dist (f b) (f a) (true,i)).trans hd⟩

/-- The full close-cut periodicity implication, under the common half-survival property
and the uniform bound on both payoff labels. -/
theorem periodicize (h : C.HalfCutProperty) (M : ℝ)
    (hbounded : ∀ n i, |C.u n i| ≤ M ∧ |C.b n i| ≤ M)
    (hsmall : ∀ t i, C.b t i - C.u t i ≤ tolerance/2) :
    ∃ (D : Calendar) (k : ℕ), 0 < k ∧
      (∀ t, D.p (t+k) = D.p t ∧ D.u (t+k) = D.u t ∧ D.b (t+k) = D.b t) ∧
      (∀ i, D.opposingReach 0 i k ≤ 1/2) := by
  have hpos : 0 < tolerance/8 := by unfold tolerance; positivity
  obtain ⟨n,k,hk,hhalf,hclose⟩ := C.close_block h M _ hpos hbounded
  obtain ⟨D,_,hper,hhalf',_⟩ := C.periodicize_close n k hk hhalf hsmall
    (fun i ↦ (hclose i).1) (fun i ↦ (hclose i).2)
  exact ⟨D,k,hk,hper,hhalf'⟩

theorem halfCut_of_tendsto
    (h : ∀ n i, Tendsto (C.opposingReach n i) atTop (𝓝 0)) : C.HalfCutProperty := by
  intro n
  apply C.common_half_cut _ n
  intro a i
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp (h a i) (1/2) (by norm_num)
  have hclose := hk k le_rfl
  refine ⟨k, ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (C.opposingReach_nonneg a i k)] using hclose.le

theorem halfCut_tendsto (h : C.HalfCutProperty) (n : ℕ) (i : Player) :
    Tendsto (C.opposingReach n i) atTop (𝓝 0) := by
  let cut := C.halfCuts h n
  have hn (j : ℕ) : n ≤ cut j := by
    exact (C.halfCuts_strictMono h n).monotone (Nat.zero_le j)
  have hprod (j : ℕ) : C.opposingReach n i (cut j-n) ≤ (1/2 : ℝ)^j := by
    induction j with
    | zero => simp [cut, halfCuts, opposingReach]
    | succ j ih =>
      have he : cut (j+1) - n = (cut j-n)+C.halfStep h (cut j) := by
        have heq : cut (j+1) = cut j+C.halfStep h (cut j) := rfl
        have hnj := hn j
        omega
      rw [he, C.opposingReach_split, show n+(cut j-n)=cut j by have hnj := hn j; omega, pow_succ]
      exact mul_le_mul ih ((C.halfStep_spec h (cut j)).2 i)
        (C.opposingReach_nonneg _ _ _) (by positivity)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
    ε hε
  refine ⟨cut j-n, fun l hl ↦ ?_⟩
  have hq := (C.opposingReach_antitone n i hl).trans (hprod j)
  have hp := hj j le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^j)] at hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (C.opposingReach_nonneg n i l)]
  exact hq.trans_lt hp

theorem opposingReach_period {k : ℕ}
    (hp : ∀ t, C.p (t+k) = C.p t) (n l : ℕ) (i : Player) :
    C.opposingReach (n+k) i l = C.opposingReach n i l := by
  induction l with
  | zero => simp [opposingReach]
  | succ l ih =>
    rw [opposingReach, opposingReach, ih, show n+k+l=n+l+k by omega,hp]

theorem periodic_halfCut {k : ℕ} (hk : 0 < k)
    (hp : ∀ t, C.p (t+k) = C.p t)
    (hhalf : ∀ i, C.opposingReach 0 i k ≤ 1/2) : C.HalfCutProperty := by
  have hmult (j : ℕ) (i : Player) :
      C.opposingReach (k*j) i k = C.opposingReach 0 i k := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, C.opposingReach_period hp, ih]
  intro n
  have hle : n ≤ k*(n+1) := by
    calc n ≤ n+1 := by omega
         _ = 1*(n+1) := by simp
         _ ≤ k*(n+1) := Nat.mul_le_mul_right _ (by omega)
  let d := k*(n+1)-n
  have hnd : n+d = k*(n+1) := by dsimp [d]; omega
  refine ⟨d+k, by omega, fun i ↦ ?_⟩
  rw [C.opposingReach_split,hnd,hmult]
  have hbound := mul_le_mul_of_nonneg_right (C.opposingReach_le_one n i d)
    (show (0:ℝ) ≤ 1/2 by norm_num)
  exact (mul_le_mul_of_nonneg_left (hhalf i) (C.opposingReach_nonneg n i d)).trans
    (by simpa only [one_mul] using hbound)

theorem halfCut_joint_tendsto (h : C.HalfCutProperty) (n : ℕ) :
    Tendsto (C.reach n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp (C.halfCut_tendsto h n 0) ε hε
  refine ⟨k, fun l hl ↦ ?_⟩
  have hq := hk l hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (C.opposingReach_nonneg n 0 l)] at hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (C.reach_nonneg n l)]
  exact (C.reach_le_opposingReach n 0 l).trans_lt hq

theorem periodicize_proper (h : C.HalfCutProperty) (M : ℝ)
    (hbounded : ∀ n i, |C.u n i| ≤ M ∧ |C.b n i| ≤ M)
    (hsmall : ∀ t i, C.b t i - C.u t i ≤ tolerance/2) :
    ∃ (D : Calendar) (k : ℕ), 0 < k ∧
      (∀ t, D.p (t+k) = D.p t ∧ D.u (t+k) = D.u t ∧ D.b (t+k) = D.b t) ∧
      (∀ n, Tendsto (D.reach n) atTop (𝓝 0)) ∧
      (∀ n i, Tendsto (D.opposingReach n i) atTop (𝓝 0)) := by
  obtain ⟨D,k,hk,hper,hhalf⟩ := C.periodicize h M hbounded hsmall
  have hh := D.periodic_halfCut hk (fun t ↦ (hper t).1) hhalf
  exact ⟨D,k,hk,hper,D.halfCut_joint_tendsto hh,D.halfCut_tendsto hh⟩

#print axioms periodicize_proper

end Calendar

end

end Cardozo
