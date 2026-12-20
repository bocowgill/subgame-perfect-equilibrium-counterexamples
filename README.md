# Eight counterexamples to subgame-perfect equilibrium payoff existence in finite stochastic games

**Bo Cowgill**

An important refinement of Nash equilibrium in stochastic games is subgame perfection. A single behavioral strategy profile must give approximate Nash incentives from every feasible public history, including histories reached with probability zero under the profile. In the uniform version, each history may have its own finite horizon threshold, beyond which every unilateral behavioral deviation must satisfy the incentive bound. An equilibrium payoff is selected before the approximation tolerance.

[Formal Conjectures #7960](https://github.com/google-deepmind/formal-conjectures/issues/7960) and [PR #7968](https://github.com/google-deepmind/formal-conjectures/pull/7968) formulate eight existence questions of this kind, varying the payoff evaluation and the memory allowed for the equilibrium profile. The deviations are unrestricted throughout.

We apply the example developed by Marcos Cardozo in [*Subgame perfect equilibria in finite quitting games*, Appendix C, Proposition 3 (2026)](https://arxiv.org/html/2612.27767v1#A3) to close all eight open conjectures. A single game with five players, two actions per player, and deterministic state transitions refutes each existence claim. We formalize the counterexample in Lean using the stochastic-game definitions of the original questions.

OpenAI Codex helped formalize the result in Lean.

## Results

| Payoff criterion | Unrestricted equilibrium strategies | Clocked finite-memory equilibrium strategies |
| --- | --- | --- |
| Uniform expected average | False | False |
| Expected pathwise lower limit | False | False |
| Lower limit of expected averages | False | False |
| Convergent expected average, deviations evaluated by upper limits | False | False |

The game has one live state and 31 permanent states, one for each nonempty set of players choosing to quit. A realized play receives the live reward until absorption and the permanent reward thereafter. All trajectory averages converge, even under arbitrary behavioral deviations, and the rewards are bounded. The expectation of the pathwise limit therefore equals the limit of expected averages. The same game rules out every evaluation above.

At the fixed tolerance $\varepsilon=1/(2\cdot10^{14})$, the formal proof excludes any unrestricted behavioral profile satisfying the pathwise-liminf Nash incentive bound after all feasible histories. The original paper proves a regret lower bound of $10^{-14}$ for the selected parameters and a more general family of counterexamples. Our formalization treats the fixed five-player instance and the smaller tolerance, which suffices for the eight negative answers.

## Lean formalization

- [Challenge.lean](Challenge.lean) states the exact eight negations using the relevant FC definitions reproduced with Mathlib imports.
- [Solution.lean](Solution.lean) proves all eight claims, with the actual game in [CardozoTable.lean](CardozoTable.lean) and the full proof chain in the accompanying modules.
- [Proof overview](PROOF.md) explains the reconstruction and the implications in the original game model.
- [Comparator configuration](comparator.json) selects the eight theorems together.
- [Reproduction instructions](REPLAY.md) document the pinned toolchain and checks.

The source definitions are pinned to `d860b206163d47532efabe7ad8caa4ec4ba69a9d`, the head of PR #7968. The development preserves the original order of the payoff, tolerance, profile and horizon quantifiers. The proof covers all feasible histories and arbitrary behavioral deviations. The finite-memory questions use the same obstruction.

The complete development was replayed in Lean 4.35.0. All eight refutations depend transitively on `propext`, `Classical.choice`, and `Quot.sound`. The bundled Comparator accepted the separately exported closures of their compiled statement types. [Verification record](verification.json)

The original counterexample is due to Marcos Cardozo. The formalization and application to the eight specified conjectures are the contribution of this repository.
