# Counterexamples to subgame-perfect equilibrium payoff existence in finite stochastic games

**Bo Cowgill**

An important refinement of Nash equilibrium in stochastic games is subgame perfection. A single behavioral strategy profile must give approximate Nash incentives from every feasible public history, including histories reached with probability zero under the profile. In the uniform version, each history may have its own finite horizon threshold, beyond which every unilateral behavioral deviation must satisfy the incentive bound. An equilibrium payoff is selected before the approximation tolerance.

[Formal Conjectures #7960](https://github.com/google-deepmind/formal-conjectures/issues/7960) and [PR #7968](https://github.com/google-deepmind/formal-conjectures/pull/7968) formulate eight existence questions of this kind, varying the payoff evaluation and the memory allowed for the equilibrium profile. Additional subgame-perfect variants are posed in [we-solve Econ-1(a)–(d)](https://we-solve.github.io/problems/equilibrium-payoffs-in-finite-multiplayer-stochastic-games/). Deviations are unrestricted throughout.

We apply the example developed by Marcos Cardozo in [*Subgame perfect equilibria in finite quitting games*, Appendix C, Proposition 3 (2026)](https://arxiv.org/html/2612.27767v1#A3) to resolve 20 explicitly posed subgame-perfect existence questions and four discounted-only corollaries. This includes the eight original FC conjectures. A single ordinary quitting game with five players, two actions per player, and deterministic state transitions refutes each of these existence claims. We also apply the example to the terminal subgame-perfect question in we-solve Econ-10(d), ordinary stationary Nash equilibrium, signed recursive games, deterministic games awarding one unit prize per stage, and stochastic games with binary rewards or qualitative objectives, including a deterministic-transition seven-player construction. We formalize the counterexample and its applications in Lean, using the stochastic-game definitions of the original questions.

OpenAI Codex helped formalize the result in Lean.

## Results

| Payoff criterion | Unrestricted | Finite memory | Stationary | Markov |
| --- | --- | --- | --- | --- |
| Uniform expected average | False | False | False | False |
| Expected pathwise lower limit | False | False | False | False |
| Lower limit of expected averages | False | False | False | False |
| Convergent expected average, deviations evaluated by upper limits | False | False | False | False |
| Joint Cesàro–discounted uniformity | False | False | False | False |
| Uniform normalized discounting alone | False | False | False | False |

Each of the 24 cells has an individually named, proved Lean refutation of the all-start existence claim. The first five rows are the 20 combinations explicitly posed in [we-solve Econ-1(a)–(d)](https://we-solve.github.io/problems/equilibrium-payoffs-in-finite-multiplayer-stochastic-games/). The final row supplies four discounted-only corollaries. The first four rows in the first two strategy columns retain the eight exact FC #7960 statements.

The stronger common counterexample theorem establishes failure of every row even when a single live initial state is prescribed. The general refutations cover all-start and prescribed-start payoff existence for unrestricted, stationary, clocked Markov, finite-memory, and periodic Markov witnessing profiles. The joint criterion requires the same payoff target and same profile across both evaluations, with one cutoff for sufficiently large horizons and another for sufficiently small discount rates. The continuation cutoffs may depend on the recorded history.

The game has one live state and 31 permanent states, one for each nonempty set of players choosing to quit. Its perpetual payoff vector is $(1,-1,-1,-1,-1)$. A realized play receives the live reward until absorption and the permanent reward thereafter. All trajectory averages converge, even under arbitrary behavioral deviations, and the rewards are bounded. The expectation of the pathwise limit therefore equals the limit of expected averages. Abel summation identifies the normalized discounted limit with the same value. A fixed positive tolerance rules out every continuation criterion in the table.

The formal proof excludes all these profiles at $\varepsilon=1/(2\cdot10^{14})$. Cardozo's paper proves a regret lower bound of $10^{-14}$ for the selected parameters and a more general family of examples. Our formalization treats the fixed five-player instance and the smaller tolerance sufficient for the refutations.

## Further consequences

| Result | Scope |
| --- | --- |
| Terminal quitting-game subgame perfection | Negative answer to the terminal subgame-perfect part of [we-solve Econ-10(d)](https://we-solve.github.io/problems/ordinary-uniform-approximate-equilibria-in-quitting-games/), with the original first-exit payoff and perpetual continuation payoff, tested at every survival history. |
| Ordinary stationary approximate Nash equilibrium | Failure of ordinary stationary payoff existence from the live initial state under all six evaluations, with unrestricted deviations. The stationarity restriction is on the witnessing profile. |
| Signed recursive games | Failure of subgame-perfect existence under all six evaluations even when every live reward is zero. Absorbing rewards may have either sign. |
| Deterministic games awarding one unit prize per stage | Failure of subgame-perfect existence for all six evaluations and all profile classes in the table. An affine normalization and exact finite prize schedule give one six-player game with deterministic transitions, nonnegative rewards, and exactly one unit awarded every stage. The sixth player has only one action. |

The terminal question is an additional explicitly posed problem. The other entries are consequences of the same underlying counterexample. We make no priority claim for previously known forms of stationary ordinary nonexistence. The prize schedule uses the history embedding and deviation transfer of the related [deterministic-game reduction](https://github.com/bocowgill/deterministic-game-reduction/tree/e9a0f5e69cf0c16140c53b5ef0776ae6935b7f11), extended here to all feasible source histories. The prize game's excluded tolerance is $1/(2\cdot10^{21})$.

## Qualitative objectives

A further application gives one five-player game with one live state and 32 permanent winner-set states. The players independently choose whether to quit at the live state. The first nonempty quitting coalition triggers a public lottery over the winner set. Player 0 earns one while play remains live and the other four players earn zero. After exit, each winner earns one forever and every other player earns zero. The absorbing state is permanent and each player has only one action there.

| Class | Verified nonexistence result |
| --- | --- |
| Binary stage rewards | All six evaluations in the table above, with every realized reward sequence eventually constant almost surely under every behavioral profile. |
| Büchi objectives | Approximate subgame-perfect equilibrium in satisfaction probabilities. |
| Co-Büchi objectives | Approximate subgame-perfect equilibrium in satisfaction probabilities. |
| Parity objectives | Approximate subgame-perfect equilibrium with two priorities, zero and one. |
| Mixed reachability and safety | Player 0 has a safety objective, and the other four players have reachability objectives. The full history prefix enters each test. |

All five results hold even from a single prescribed live initial state. They allow unrestricted behavioral strategies and deviations at all feasible histories rooted there. The common positive excluded tolerance is $\varepsilon_*=1/(2\cdot10^{14}\cdot1000001)$. The proof first modifies the perpetual payoff in Cardozo's table to $(1.01,-1,-1,-2,-1)$ while preserving the obstruction, normalizes the payoff ranges to probabilities, and proves equality of the actual lottery-game terminal payoff with the normalized stopping-time payoff. It then identifies the qualitative satisfaction probabilities with that same payoff. See [Cardozo's Supplement, Propositions S2–S3](https://arxiv.org/html/2612.27767v1#A4.S4) and the [proof overview](PROOF.md#five-qualitative-consequences).

These five applications are further corollaries of the same example. We found no separately posed open conjecture matching their exact classes in a bounded review of the literature. In particular, [we-solve Econ-25](https://we-solve.github.io/problems/subgame-perfect-equilibrium-in-concurrent-reachability-games/) concerns two-player pure reachability, and [Econ-79](https://we-solve.github.io/problems/pure-positional-equilibria-in-multiplayer-reachability-games/) and [Econ-100](https://we-solve.github.io/problems/pure-positional-equilibria-in-multiplayer-safety-games/) concern deterministic turn-based pure positional equilibria. General Borel-payoff subgame-perfect nonexistence is already known from [Flesch et al. (2014)](https://doi.org/10.1007/s00182-014-0412-3).

### Deterministic qualitative games

The same five qualitative restrictions can also be achieved with **deterministic transitions and exactly seven players**. Two auxiliary strategic players choose residues independently after the first quit. One receives a permanent reward of one when their residues match and the other receives one when they differ. Each original player's winning label is determined by whether the sum of residues modulo a common denominator lies in an initial segment of the appropriate size. Both auxiliary players are forced to wait during the live game. Original players have only one action at the auxiliary game.

At every feasible exit history the two auxiliary players' incentive inequalities bound the error of the induced distribution relative to uniformity. The bound applies to histories reached with probability zero. If the incentive tolerance is $\eta$, the original players' expected exit prizes differ from the normalized table by at most $2m\eta$, where $m\ge2$ is a common integer denominator. The same bound applies after arbitrary unilateral deviations by an original player. This follows from independence of the auxiliary players' action laws at each fixed public history. The resulting source regret is at most $(1+4m)\eta$. With $\eta=\varepsilon_*/[2(1+4m)]$, the source terminal obstruction gives the contradiction.

Thus binary state rewards, Büchi, co-Büchi, two-priority parity, and mixed reachability–safety all have seven-player deterministic-transition counterexamples from a prescribed live initial state. In the mixed case, player 0 has safety and the other six players have reachability objectives. The binary result again covers all six evaluation criteria and unrestricted behavioral deviations. The game has no random state transitions and every realized reward sequence is eventually constant. The related use of deterministic matching games to implement terminal lotteries appears in [Bouyer, Markey and Stan (2014), §7](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351). Our formalized transfer uses approximate incentives at every exit history to control the full subgame-perfect regret.

This is a further restriction of the qualitative subgame-perfect counterexample class. The review found no distinct source-posed open conjecture resolved by the deterministic embodiment. In particular, the perfect-information conjecture of [Kuipers et al. (2016)](https://doi.org/10.1007/s00182-015-0502-x) uses one active player per decision state, and [Solan's 2018 orbit question](https://mathoverflow.net/questions/313977/a-community-effort-equilibrium-in-quitting-games) has a constant local equilibrium orbit in Cardozo's table. See the [proof and source boundaries](PROOF.md#deterministic-qualitative-counterexamples-with-seven-players).

## Related open questions

Moustakas's [*Topological recurrence and approximate equilibria in absorbing games*, p. 35 (2026)](https://hexagonmath.org/pdf/2612.02549v1#page=35) asks about periodic subgame-perfect approximation in exit games with a fixed perpetual payoff. Cardozo explicitly answers that question negatively in his introduction. The ordinary-quitting counterexample theorem here formalizes the same obstruction using the FC history law and the fixed perpetual payoff vector. The narrower question in [Otte (2026), p. 34](https://hexagonmath.org/pdf/2612.02039v1#page=34) concerns the payoff restrictions of Ashkenazi-Golan, Krasikov, Rainer and Solan (2026). Cardozo's Theorem 1(ii) gives an affirmative answer under their restriction. The positive theorem is outside the scope of this formalization.

The unrestricted ordinary Nash payoff existence questions, rate-specific equilibria, and the distinct finite-deviation selection criterion Econ-1(e) are outside the scope of these results.

## Lean formalization

- [Challenge.lean](Challenge.lean) contains the 24 individually named all-start refutations and twenty-five supporting and further-consequence declarations, including the eight exact FC negations. It reproduces the relevant FC definitions with Mathlib imports and states the additional payoff and strategy-class variants.
- [Solution.lean](Solution.lean) proves all 49 declarations. [CardozoTable.lean](CardozoTable.lean) defines the actual game. [CardozoDiscountBridge.lean](CardozoDiscountBridge.lean) proves the Abel limit and transfer from prescribed-start subgame incentives. [ExtendedQuestions.lean](ExtendedQuestions.lean) states the additional definitions. [CardozoTerminalQuitting.lean](CardozoTerminalQuitting.lean), [CardozoStationaryOrdinary.lean](CardozoStationaryOrdinary.lean), [CardozoSignedRecursive.lean](CardozoSignedRecursive.lean) and [CardozoUnitPrize.lean](CardozoUnitPrize.lean) prove the four further consequences above. [CardozoQualitative.lean](CardozoQualitative.lean) proves the five additional qualitative consequences, including the actual-history and probability bridges. [CardozoDetQualReduction.lean](CardozoDetQualReduction.lean) proves the five seven-player deterministic consequences, with explicit enforcement and payoff transfer.
- [Proof overview](PROOF.md) explains the reconstruction and the implications in the original game model.
- [Comparator configuration](comparator.json) selects the 24 headline refutations and twenty-five supporting and further-consequence declarations together.
- [Reproduction instructions](REPLAY.md) document the pinned toolchain and checks.

The source definitions are pinned to `d860b206163d47532efabe7ad8caa4ec4ba69a9d`, the head of PR #7968. The development preserves the original order of the payoff, tolerance, profile and horizon quantifiers. The new definitions use a payoff vector before the tolerance and allow the profile to depend on the tolerance. The subgame tests retain the entire history, including profile-null histories.

The development passed serial Lean 4.35.0 checks, including the exact block payoff relation and pathwise and discounted limits for the prize game, and the modified perpetual payoff, rational lottery, qualitative event, deterministic auxiliary matching-game bounds and prescribed-start transfers. All 49 selected declarations depend transitively only on `propext`, `Classical.choice`, and `Quot.sound`. The bundled Comparator accepted their separately exported compiled statement closures. [Verification record](verification.json)

The original counterexample is due to Marcos Cardozo. The formalization and application to these specified conjectures are the contribution of this repository.
