module

public import CardozoQualitativeLottery

@[expose] public section

/-! The deterministic matching gadget realization of a rational quitting table.
Core players choose the quitting set at a live date. Only the two new
enforcers act at a gadget date. The permanent successor records their choices. -/

open StochasticGame MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology ENNReal

namespace Cardozo

noncomputable section

abbrev DQPlayer := Sum Player Bool

abbrev DQState (m : ℕ) := Option (State ⊕ (State × Fin m × Fin m))

def dqLive {m : ℕ} : DQState m := none

def dqGadget {m : ℕ} (s : State) : DQState m := some (.inl s)

def dqTerminal {m : ℕ} (s : State) (a b : Fin m) : DQState m := some (.inr (s,a,b))

def dqGood (m : ℕ) (count : State → Player → ℕ) :
    DQPlayer → DQState m → Prop
  | .inl i, none => i = 0
  | .inl i, some (.inl _) => i = 0
  | .inl i, some (.inr (s,a,b)) => (a+b : Fin m).val < count s i
  | .inr _, none => False
  | .inr _, some (.inl _) => False
  | .inr false, some (.inr (_,a,b)) => a = b
  | .inr true, some (.inr (_,a,b)) => a ≠ b

def dqPrize (m : ℕ) (count : State → Player → ℕ) (i : DQPlayer) (s : DQState m) : ℝ :=
  if dqGood m count i s then 1 else 0

def dqAction (m : ℕ) : DQPlayer → DQState m → Type
  | .inl _, none => Bool
  | .inr _, some (.inl _) => Fin m
  | _, _ => Unit

instance dqActionFintype (m : ℕ) (i : DQPlayer) (s : DQState m) :
    Fintype (dqAction m i s) := by
  cases i <;> cases s with
  | none => unfold dqAction; infer_instance
  | some s => cases s <;> unfold dqAction <;> infer_instance

instance dqActionNonempty (m : ℕ) [NeZero m] (i : DQPlayer) (s : DQState m) :
    Nonempty (dqAction m i s) := by
  cases i <;> cases s with
  | none => unfold dqAction; infer_instance
  | some s => cases s <;> unfold dqAction <;> infer_instance

def dqLiveActions (m : ℕ) (a : State) : ∀ i, dqAction m i dqLive
  | .inl i => a i
  | .inr _ => ()

def dqReadLive (m : ℕ) (A : ∀ i, dqAction m i dqLive) : State :=
  fun i ↦ A (.inl i)

def dqGadgetActions (m : ℕ) (s : State) (a b : Fin m) :
    ∀ i, dqAction m i (dqGadget s)
  | .inl _ => ()
  | .inr false => a
  | .inr true => b

def dqReadGadget (m : ℕ) (s : State) (A : ∀ i, dqAction m i (dqGadget s)) :
    Fin m × Fin m :=
  (A (.inr false), A (.inr true))

def dqLiveEquiv (m : ℕ) : State ≃ (∀ i, dqAction m i dqLive) where
  toFun := dqLiveActions m
  invFun := dqReadLive m
  left_inv := by intro a; rfl
  right_inv := by
    intro A
    funext i
    cases i with
    | inl i => rfl
    | inr b => exact @Subsingleton.elim Unit _ _ _

def dqGadgetEquiv (m : ℕ) (s : State) :
    (Fin m × Fin m) ≃ (∀ i, dqAction m i (dqGadget s)) where
  toFun := fun (a,b) ↦ dqGadgetActions m s a b
  invFun := dqReadGadget m s
  left_inv := by intro a; cases a; rfl
  right_inv := by
    intro A
    funext i
    cases i with
    | inl i => exact @Subsingleton.elim Unit _ _ _
    | inr b => cases b <;> rfl

def dqNextState (m : ℕ) : ∀ s : DQState m, (∀ i, dqAction m i s) → DQState m
  | none, A => if dqReadLive m A = live then dqLive else dqGadget (dqReadLive m A)
  | some (.inl s), A => dqTerminal s (dqReadGadget m s A).1 (dqReadGadget m s A).2
  | some (.inr (s,a,b)), _ => dqTerminal s a b

variable (m : ℕ) [NeZero m] (count : State → Player → ℕ)

def dqGame : Game DQPlayer (DQState m) where
  Action := dqAction m
  actionFintype := dqActionFintype m
  actionNonempty := dqActionNonempty m
  transition := fun s A ↦ PMF.pure (dqNextState m s A)
  reward := fun i s _ ↦ dqPrize m count i s


local notation "G" => dqGame m count

set_option allowUnsafeReducibility true in
attribute [local reducible] dqGame dqAction dqLive dqGadget dqTerminal

@[simp] theorem dq_transition (s : DQState m) (A : (G).JointAction s) :
    (G).transition s A = PMF.pure (dqNextState m s A) := rfl

@[simp] theorem dq_wait :
    (G).transition dqLive (dqLiveActions m live) = PMF.pure dqLive := by
  change PMF.pure (if live = live then dqLive else dqGadget live) = _
  rw [ite_eq_left rfl]

theorem dq_quit (a : State) (ha : a ≠ live) :
    (G).transition dqLive (dqLiveActions m a) = PMF.pure (dqGadget a) := by
  change PMF.pure (if a = live then dqLive else dqGadget a) = _
  rw [ite_eq_right ha]

@[simp] theorem dq_gadget (s : State) (a b : Fin m) :
    (G).transition (dqGadget s) (dqGadgetActions m s a b) =
      PMF.pure (dqTerminal s a b) := rfl

@[simp] theorem dq_absorbed (s : State) (a b : Fin m)
    (A : (G).JointAction (dqTerminal s a b)) :
    (G).transition (dqTerminal s a b) A = PMF.pure (dqTerminal s a b) := rfl

def dqLiveStage : (G).Stage := ⟨dqLive, dqLiveActions m live⟩

theorem dqLiveFeasible (n : ℕ) :
    Game.RawHistory.feasiblePast (G) (List.replicate n (dqLiveStage m count)) dqLive := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    change (G).transition dqLive (dqLiveActions m live) (Game.RawHistory.initialState (G)
      ⟨List.replicate n (dqLiveStage m count), dqLive⟩) ≠ 0 ∧ _
    have hh : Game.RawHistory.initialState (G)
        ⟨List.replicate n (dqLiveStage m count), dqLive⟩ = dqLive := by
      cases n <;> rfl
    rw [hh, dq_wait]
    exact ⟨by simp, ih⟩

def dqLiveHistory (n : ℕ) : (G).History :=
  ⟨⟨List.replicate n (dqLiveStage m count), dqLive⟩, dqLiveFeasible m count n⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] dqLiveHistory

@[simp] theorem dqLiveHistory_current (n : ℕ) :
    (dqLiveHistory m count n).current = dqLive := rfl

@[simp] theorem dqLiveHistory_length (n : ℕ) :
    (dqLiveHistory m count n).length = n := by
  simp [Game.History.length, Game.History.past]

@[simp] theorem dqLiveHistory_initialState (n : ℕ) :
    (dqLiveHistory m count n).initialState = dqLive := by
  cases n <;> rfl

theorem dqLiveHistory_past_live (n : ℕ) :
    ∀ z ∈ (dqLiveHistory m count n).past, z.1 = dqLive := by
  intro z hz
  change z ∈ List.replicate n (dqLiveStage m count) at hz
  rw [(List.mem_replicate.mp hz).2]
  rfl

theorem dqLiveHistory_succ (n : ℕ)
    (hp : (G).transition (dqLiveHistory m count n).current (dqLiveActions m live) dqLive ≠ 0) :
    (dqLiveHistory m count n).extend (dqLiveActions m live) dqLive hp =
      dqLiveHistory m count (n+1) := by
  apply Subtype.ext
  change Game.RawHistory.mk (List.replicate n (dqLiveStage m count) ++ [dqLiveStage m count])
    dqLive = ⟨List.replicate (n+1) (dqLiveStage m count),dqLive⟩
  rw [List.replicate_add]
  rfl

def dqExitHistory (n : ℕ) (a : State) (ha : a ≠ live) : (G).History :=
  (dqLiveHistory m count n).extend (dqLiveActions m a) (dqGadget a)
    (by change (G).transition dqLive (dqLiveActions m a) (dqGadget a) ≠ 0; rw [dq_quit m count a ha]; simp)

set_option allowUnsafeReducibility true in
attribute [local reducible] dqExitHistory

@[simp] theorem dqExitHistory_current (n : ℕ) (a : State) (ha : a ≠ live) :
    (dqExitHistory m count n a ha).current = dqGadget a := rfl

@[simp] theorem dqExitHistory_initialState (n : ℕ) (a : State) (ha : a ≠ live) :
    (dqExitHistory m count n a ha).initialState = dqLive := by
  cases n <;> rfl

@[simp] theorem dqExitHistory_length (n : ℕ) (a : State) (ha : a ≠ live) :
    (dqExitHistory m count n a ha).length = n+1 := by
  change (List.replicate n (dqLiveStage m count) ++ ([⟨dqLive,dqLiveActions m a⟩] : List (G).Stage)).length = n+1
  simp

theorem dqExitHistory_past_live (n : ℕ) (a : State) (ha : a ≠ live) :
    ∀ z ∈ (dqExitHistory m count n a ha).past, z.1 = dqLive := by
  intro z hz
  change z ∈ List.replicate n (dqLiveStage m count) ++ [⟨dqLive,dqLiveActions m a⟩] at hz
  rw [List.mem_append] at hz
  rcases hz with hz|hz
  · exact dqLiveHistory_past_live m count n z hz
  · rw [List.mem_singleton.mp hz]

theorem dqExitHistory_extend (n : ℕ) (a : State) (ha : a ≠ live)
    (hp : (G).transition (dqLiveHistory m count n).current (dqLiveActions m a) (dqGadget a) ≠ 0) :
    (dqLiveHistory m count n).extend (dqLiveActions m a) (dqGadget a) hp =
        dqExitHistory m count n a ha := rfl

def dqCalendar (π : (G).Profile) : QuittingCalendar 5 :=
  fun n i ↦ π (.inl i) (dqLiveHistory m count n)

def dqDeviation (i : Player) (q : ℕ → PMF Bool) : (G).Strategy (.inl i) := by
  intro h
  change PMF (dqAction m (.inl i) h.current)
  cases hs : h.current with
  | none => exact q h.length
  | some s => cases s <;> exact PMF.pure ()

def dqEnforcerPure (b : Bool) (a : Fin m) : (G).Strategy (.inr b) := by
  intro h
  change PMF (dqAction m (.inr b) h.current)
  cases hs : h.current with
  | none => exact PMF.pure ()
  | some s =>
    cases s with
    | inl s => exact PMF.pure a
    | inr s => exact PMF.pure ()

theorem dq_revise_calendar (π : (G).Profile) (i : Player) (q : ℕ → PMF Bool) :
    dqCalendar m count ((G).revise π (.inl i) (dqDeviation m count i q)) =
      quittingRevise (dqCalendar m count π) i q := by
  funext n j
  by_cases h : j = i
  · subst j
    simp [dqCalendar, quittingRevise, dqDeviation]
  · have hj : (Sum.inl j : DQPlayer) ≠ .inl i := fun he ↦ h (Sum.inl.inj he)
    simp [dqCalendar, quittingRevise, Game.revise_other _ _ _ hj, Function.update_of_ne h]
    rfl

theorem dq_unit_pmf (p : PMF Unit) : p () = 1 := by
  simpa using p.tsum_coe

theorem dq_joint_live (π : (G).Profile) (n : ℕ) (a : State) :
    ((G).jointPMF π (dqLiveHistory m count n) (dqLiveActions m a)).toReal =
      quittingWeight (dqCalendar m count π) n a := by
  change (∏ j, π j (dqLiveHistory m count n) (dqLiveActions m a j)).toReal = _
  rw [Fintype.prod_sum_type]
  have hone (b : Bool) :
      π (.inr b) (dqLiveHistory m count n) (dqLiveActions m a (.inr b)) = 1 :=
    dq_unit_pmf _
  simp_rw [hone, Finset.prod_const_one, mul_one, ENNReal.toReal_prod]
  rfl

theorem dq_joint_gadget (π : (G).Profile) (n : ℕ) (s : State) (hs : s ≠ live)
    (a b : Fin m) :
    ((G).jointPMF π (dqExitHistory m count n s hs) (dqGadgetActions m s a b)).toReal =
      (π (.inr false) (dqExitHistory m count n s hs) a).toReal *
        (π (.inr true) (dqExitHistory m count n s hs) b).toReal := by
  change (∏ j, π j (dqExitHistory m count n s hs) (dqGadgetActions m s a b j)).toReal = _
  rw [Fintype.prod_sum_type]
  have hone (i : Player) :
      π (.inl i) (dqExitHistory m count n s hs) (dqGadgetActions m s a b (.inl i)) = 1 :=
    dq_unit_pmf _
  simp_rw [hone, Finset.prod_const_one, one_mul, Fintype.prod_bool, ENNReal.toReal_mul]
  exact mul_comm _ _

theorem dq_enforcer_pure_at_exit (b : Bool) (a : Fin m) (n : ℕ) (s : State) (hs : s ≠ live) :
    dqEnforcerPure m count b a (dqExitHistory m count n s hs) = PMF.pure a := by
  rfl

theorem dq_calendar_enforcer (π : (G).Profile) (b : Bool) (τ : (G).Strategy (.inr b)) :
    dqCalendar m count ((G).revise π (.inr b) τ) = dqCalendar m count π := by
  funext n i
  change (G).revise π (.inr b) τ (.inl i) _ = _
  rw [Game.revise_other _ _ _ (by simp)]
  rfl

theorem dq_ae_initial (π : (G).Profile) (h : (G).History) :
    ∀ᵐ ω ∂(G).lawFrom h π, (ω 0).1 = h := by
  have hm := (G).map_initial_history_lawFrom h π
  have ha : ∀ᵐ k ∂((G).lawFrom h π).map (fun ω ↦ (ω 0).1), k = h := by
    rw [hm]
    simp
  exact ae_of_ae_map (((measurable_of_countable (Sigma.fst : (G).Turn → (G).History)).comp
    (measurable_pi_apply 0)).aemeasurable) ha

theorem dq_ae_initial_live (π : (G).Profile) (n : ℕ) :
    ∀ᵐ ω ∂(G).lawFrom (dqLiveHistory m count n) π, (ω 0).1.current = dqLive :=
  (dq_ae_initial m count π (dqLiveHistory m count n)).mono fun _ h ↦
    congrArg Game.History.current h

theorem dq_ae_next_kernel (π : (G).Profile) (x : (G).Turn) :
    ∀ᵐ y ∂(G).nextKernel π x,
      y.1.current = dqNextState m x.1.current x.2 := by
  rw [ae_iff_of_countable]
  intro y hy
  change ((G).nextTurn π x).toMeasure {y} ≠ 0 at hy
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hy
  have hn := ((G).nextTurn_history_of_mem_support π x y
    ((PMF.mem_support_iff _ _).2 hy)).2.1
  change PMF.pure (dqNextState m x.1.current x.2) y.1.current ≠ 0 at hn
  by_contra hne
  exact hn (PMF.pure_apply_of_ne _ _ hne)

theorem dq_ae_adjacent (π : (G).Profile) (h : (G).History) :
    ∀ᵐ ω ∂(G).lawFrom h π, ∀ n,
      (ω (n+1)).1.current = dqNextState m (ω n).1.current (ω n).2 := by
  apply ae_all_iff.2
  intro n
  let u : (Finset.Iic n → (G).Turn) × (G).Turn → Prop := fun z =>
    z.2.1.current = dqNextState m (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1.current
      (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
  have hu : ∀ᵐ z ∂(((G).lawFrom h π).map (Preorder.frestrictLe n) ⊗ₘ
      (G).turnKernel π n), u z := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (Set.to_countable _).measurableSet
    · exact ae_of_all _ fun z => dq_ae_next_kernel m count π (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  have he : ((G).lawFrom h π).map (Preorder.frestrictLe n) ⊗ₘ (G).turnKernel π n =
      ((G).lawFrom h π).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [he] at hu
  exact ae_of_ae_map (by fun_prop) hu

omit [NeZero m] in
theorem dqNextState_perm (s : DQState m) (A : ∀ i, dqAction m i s)
    (t : State) (a b : Fin m) (hs : s = dqTerminal t a b) :
    dqNextState m s A = dqTerminal t a b := by
  subst s
  rfl

omit [NeZero m] in
theorem dqNextState_from_gadget (s : DQState m) (A : ∀ i, dqAction m i s)
    (t : State) (hs : s = dqGadget t) : ∃ a b : Fin m, dqNextState m s A = dqTerminal t a b := by
  subst s
  exact ⟨(dqReadGadget m t A).1,(dqReadGadget m t A).2,rfl⟩

theorem dq_ae_permanent (π : (G).Profile) (h : (G).History) :
    ∀ᵐ ω ∂(G).lawFrom h π, ∀ k s a b,
      (ω k).1.current = some (.inr (s,a,b)) →
        (ω (k+1)).1.current = some (.inr (s,a,b)) :=
  (dq_ae_adjacent m count π h).mono fun _ hω k s a b hk ↦
    (hω k).trans (dqNextState_perm m _ _ s a b hk)

theorem dq_eventually_constant (π : (G).Profile) (h : (G).History) :
    ∀ᵐ ω ∂(G).lawFrom h π, ∃ s : DQState m, ∀ᶠ n in atTop, (ω n).1.current = s := by
  filter_upwards [dq_ae_adjacent m count π h, dq_ae_permanent m count π h] with ω hs hp
  have hterminal (k : ℕ) (s : State) (a b : Fin m)
      (hk : (ω k).1.current = dqTerminal s a b) :
      ∃ t : DQState m, ∀ᶠ n in atTop, (ω n).1.current = t := by
    refine ⟨dqTerminal s a b, (eventually_ge_atTop k).mono ?_⟩
    intro n hn
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction l with
    | zero => simpa using hk
    | succ l ih => exact hp (k+l) s a b ih
  by_cases hlive : ∀ n, (ω n).1.current = dqLive
  · exact ⟨dqLive, Eventually.of_forall hlive⟩
  · push Not at hlive
    obtain ⟨k,hk⟩ := hlive
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hk
    cases w with
    | inl t =>
      obtain ⟨a,b,he⟩ := dqNextState_from_gadget m _ _ t hw
      exact hterminal (k+1) t a b ((hs k).trans he)
    | inr w =>
      rcases w with ⟨t,a,b⟩
      exact hterminal k t a b hw

theorem dq_ae_reward_converges (π : (G).Profile) (h : (G).History) (i : DQPlayer) :
    ∀ᵐ ω ∂(G).lawFrom h π, Tendsto (fun k ↦ (G).stageReward i (ω k)) atTop
      (𝓝 (((G).rewardProcess i).pathLiminf ω)) := by
  filter_upwards [dq_eventually_constant m count π h] with ω hω
  obtain ⟨s,he⟩ := hω
  have hr' : Tendsto (fun k ↦ (G).stageReward i (ω k)) atTop (𝓝 (dqPrize m count i s)) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    exact he.mono (fun k hk ↦ by change dqPrize m count i (ω k).1.current = dqPrize m count i s; rw [hk])
  have hL : ((G).rewardProcess i).pathLiminf ω = dqPrize m count i s := hr'.cesaro.liminf_eq
  rw [hL]
  exact hr'

theorem dq_expected_reward_converges (π : (G).Profile) (h : (G).History) (i : DQPlayer) :
    Tendsto (fun k ↦ ∫ ω, (G).stageReward i (ω k) ∂(G).lawFrom h π) atTop
      (𝓝 ((G).expectedPathLiminfFrom h π i)) := by
  let X := (G).rewardProcess i
  change Tendsto (fun k ↦ ∫ ω, X.reward k ω ∂(G).lawFrom h π) atTop
    (𝓝 (X.expectedPathLiminf ((G).lawFrom h π)))
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ X.bound)
    (fun k ↦ (X.measurable_reward k).aestronglyMeasurable) (integrable_const _)
    (fun k ↦ ae_of_all _ (X.norm_reward_le k)) (dq_ae_reward_converges m count π h i)

theorem dq_expected_converges (π : (G).Profile) (h : (G).History) (i : DQPlayer) :
    Tendsto ((G).expectedAverageFrom h π i) atTop
      (𝓝 ((G).expectedPathLiminfFrom h π i)) := by
  apply Transfer.of_ae_convergence
  filter_upwards [dq_ae_reward_converges m count π h i] with ω hω
  exact ⟨_,hω.cesaro⟩

#print axioms dq_revise_calendar
#print axioms dq_joint_live
#print axioms dq_joint_gadget
#print axioms dq_eventually_constant
#print axioms dq_expected_converges

end
end Cardozo
