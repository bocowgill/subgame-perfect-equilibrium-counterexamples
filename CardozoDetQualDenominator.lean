module

public import CardozoQualitativeNormalization

@[expose] public section

/-! A common integer denominator for the finite rational terminal table.
The product of denominators is used symbolically; no enumeration of the
resulting phase space is required. -/

open scoped BigOperators Classical

namespace Cardozo

noncomputable section

/-- A common denominator, at least two, for all normalized terminal receipts. -/
def detQualM : ℕ := 2 * ∏ z : State × Player, (normalizedPrizeQ z.1 z.2).den

theorem detQualM_ge_two : 2 ≤ detQualM := by
  have h : 0 < ∏ z : State × Player, (normalizedPrizeQ z.1 z.2).den :=
    Finset.prod_pos fun z _ ↦ (normalizedPrizeQ z.1 z.2).den_pos
  unfold detQualM
  omega

instance : NeZero detQualM := ⟨by have := detQualM_ge_two; omega⟩

private theorem detQualDen_dvd (s : State) (i : Player) :
    (normalizedPrizeQ s i).den ∣ detQualM := by
  have h : (normalizedPrizeQ s i).den ∣
      ∏ z : State × Player, (normalizedPrizeQ z.1 z.2).den :=
    Finset.dvd_prod_of_mem (fun z : State × Player ↦ (normalizedPrizeQ z.1 z.2).den)
      (Finset.mem_univ (s, i))
  exact dvd_trans h (dvd_mul_left _ 2)

/-- Number of winning residues for a player at a given quitting set. -/
def detQualCount (s : State) (i : Player) : ℕ :=
  (normalizedPrizeQ s i).num.toNat * (detQualM / (normalizedPrizeQ s i).den)

theorem detQualCount_ratio (s : State) (i : Player) :
    (detQualCount s i : ℝ) / (detQualM : ℝ) = normalizedPrize s i := by
  let q := normalizedPrizeQ s i
  have hq : 0 ≤ q := by
    have h := (normalizedPrize_bounds s i).1
    change 0 ≤ (q : ℝ) at h
    exact_mod_cast h
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hn' : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hM : (detQualM : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne detQualM)
  change ((q.num.toNat * (detQualM / q.den) : ℕ) : ℝ) / (detQualM : ℝ) = (q : ℝ)
  have hdiv : q.den ∣ detQualM := detQualDen_dvd s i
  rw [Nat.cast_mul, hn', Nat.cast_div hdiv hd, Rat.cast_def]
  field_simp

theorem detQualCount_le (s : State) (i : Player) : detQualCount s i ≤ detQualM := by
  have hM : 0 < (detQualM : ℝ) := by exact_mod_cast (Nat.zero_lt_of_ne_zero (NeZero.ne detQualM))
  have h := (normalizedPrize_bounds s i).2
  rw [← detQualCount_ratio] at h
  exact_mod_cast ((div_le_one hM).mp h)

#print axioms detQualM_ge_two
#print axioms detQualCount_ratio
#print axioms detQualCount_le

end

end Cardozo
