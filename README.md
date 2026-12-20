# Counterexamples to subgame-perfect equilibrium payoff existence in finite stochastic games

**Bo Cowgill**

Does every finite stochastic game admit a subgame-perfect equilibrium payoff? Subgame perfection requires a strategy profile to give approximate Nash incentives after every feasible public history, including histories reached with probability zero. Uniform subgame perfection requires the same profile to work at every sufficiently long horizon from each history.

We establish negative answers to the eight existence questions in [Formal Conjectures #7960](https://github.com/google-deepmind/formal-conjectures/issues/7960) and further variants of the problem. The five-player quitting-game counterexample also leads to nonexistence results for games with simpler payoffs and deterministic transitions. [Cardozo (2026), Proposition 3](https://arxiv.org/html/2612.27767v1#A3)

**Working paper forthcoming.** OpenAI Codex helped me formalize these results in Lean.

## Results

Subgame-perfect equilibrium payoff existence fails under each of the following combinations of payoff evaluation and strategy class.

| Payoff evaluation | Unrestricted | Finite memory | Stationary | Markov |
| --- | --- | --- | --- | --- |
| Uniform expected average | False | False | False | False |
| Expected pathwise lower limit | False | False | False | False |
| Lower limit of expected averages | False | False | False | False |
| Convergent expected average (upper-limit deviations) | False | False | False | False |
| Joint average and discounted uniformity | False | False | False | False |
| Uniform discounted payoff | False | False | False | False |

The first five rows cover 20 questions posed in [we-solve Econ-1](https://we-solve.github.io/problems/equilibrium-payoffs-in-finite-multiplayer-stochastic-games/), including the eight FC questions. The last row gives four corollaries. These results hold even from a prescribed initial state, with unrestricted behavioral deviations.

### Further consequences

| Class of games or equilibria | Result |
| --- | --- |
| Ordinary quitting games | Negative answer to the terminal subgame-perfect question in [we-solve Econ-10(d)](https://we-solve.github.io/problems/ordinary-uniform-approximate-equilibria-in-quitting-games/). |
| Stationary ordinary Nash equilibrium | Nonexistence under all six payoff evaluations. |
| Signed recursive games | Subgame-perfect nonexistence even when all live rewards are zero. |
| Deterministic games with one unit prize per stage | Subgame-perfect nonexistence in a six-player game. |
| Binary stage rewards and qualitative objectives | Subgame-perfect nonexistence for binary rewards, Büchi, co-Büchi, two-priority parity, and mixed reachability and safety objectives, including in deterministic games with exactly seven players. |

The counterexamples exclude equilibrium at a fixed positive approximation tolerance. The qualitative games have eventually constant states almost surely under every behavioral profile.

## Lean formalization

All **49 selected declarations** passed Lean verification and Comparator statement comparison. Their only transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`.

- [Theorem statements](Challenge.lean)
- [Lean proofs](Solution.lean)
- [Mathematical proof and references](PROOF.md)
- [Verification record](verification.json)
- [Reproduction instructions](REPLAY.md)
