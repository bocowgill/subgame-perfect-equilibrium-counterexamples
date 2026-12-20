module

public import FormalConjecturesForMathlib.GameTheory.StochasticGame.SubgamePerfect
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
Cardozo, arXiv:2612.27767v1, Appendix C, the fixed five-player instance.
The table is rational; an action vector encodes a subset of the five players.
-/

open StochasticGame
open scoped Classical

namespace Cardozo

abbrev Player := Fin 5

abbrev State := Player → Bool

def live : State := fun _ => false

def bits (s : State) (i : Player) : ℚ := if s i then 1 else 0

def prizeQ (s : State) (i : Player) : ℚ :=
  if s = live then
    if i = 0 then 1 else -1
  else if i = 0 then
    if ∀ j : Player, j ≠ 0 → s j = false then 0
    else 1 - (if s 3 && s 4 then 1000000 else 0) + bits s 0 / 100
  else if s 0 then
    if s i then 1
    else if i = 1 then 2
    else if i = 2 then (if ∀ j : Player, j ≠ 0 → s j = false then 201 / 200 else 1)
    else if i = 3 then 20
    else 2
  else if i = 1 then
    if s 1 then 0 else 4 * bits s 2 + 2 * bits s 3 - bits s 4
  else if i = 2 then (bits s 1 + bits s 4) / 4 - bits s 3
  else if i = 3 then
    if s 3 then 8 * bits s 4 else -bits s 1 - bits s 2 + 4 * bits s 4
  else
    if s 4 then 0 else 2 * bits s 1 - bits s 2 + 4 * bits s 3

def prize (s : State) (i : Player) : ℝ := (prizeQ s i : ℝ)

def nextState (s a : State) : State := if s = live then a else s

noncomputable def game : Game Player State where
  Action := fun _ _ => Bool
  actionFintype := fun _ _ => inferInstance
  actionNonempty := fun _ _ => inferInstance
  transition := fun s a => PMF.pure (nextState s a)
  reward := fun i s _ => prize s i

@[simp] theorem next_live (a : State) : nextState live a = a := by
  simp [nextState]

theorem next_permanent {s : State} (hs : s ≠ live) (a : State) : nextState s a = s := by
  simp [nextState, hs]

@[simp] theorem stagePrize (s a : State) (i : Player) : game.reward i s a = prize s i := rfl

@[simp] theorem transition (s a : State) :
    game.transition s a = PMF.pure (nextState s a) := rfl

noncomputable def tolerance : ℝ := 1 / 10^14

theorem tolerance_pos : 0 < tolerance := by norm_num [tolerance]

end Cardozo
