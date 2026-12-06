# ProbShields

A Lean 4 / Mathlib formalization of the paper

> L. Heck, F. Macák, R. Andriushchenko, M. Češka, S. Junges.
> *Shields to Guarantee Probabilistic Safety in MDPs.* [arXiv:2605.10888](https://arxiv.org/abs/2605.10888)

The paper studies **shields**: runtime monitors that override an agent's choices in a Markov
decision process (MDP) so that the probability of reaching a bad state stays below a threshold
`ν`. This repository machine-checks its definitions and results. Along the way, the
formalization found several claims that are false as stated. Each of these is refuted in Lean
by a concrete counterexample, and a corrected version is proven.

**Status:**
- Every in-scope result is formalized: about 4,900 lines across 25 files.
- There is no `sorry`.
- The proofs use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## At a glance

| Outcome | Results |
|---|---|
| Proven as stated (possibly with mild, documented hypotheses) | Lemmas 1, 4, 6, 8, 9, 11, 12, 13, 14; Theorems 1, 3, 5, 6, 7, 8; Theorem 4 (optimistic shield, and (S+) of the pessimistic one) |
| **Refuted** by a counterexample, with a fixed version proven | Theorem 2 (P+), Lemma 2 (`ν = 0` part), Theorem 4 pessimistic (P−) |
| **Refuted** | Conjecture 1 (`σ_pess = ⨅` saturated shields) |
| Not formalized | Lemma 7 (a meta-theoretic statement about independence of the axiom of choice) |

The full mapping from paper results to Lean declarations is in the header of
[`ProbShields/Paper.lean`](ProbShields/Paper.lean). This is the place to start reading.

## Findings

These are the places where the paper and the formalization diverge.

1. **Theorem 2 (P+) and Lemma 2 (`ν = 0`).**
   - **What goes wrong:** `σ_Safe` also overrides a safe policy on histories the policy never
     visits. So a 0-safe policy need not be allowed
     (`Thm2Counter.safeShield_not_permissive`, `Thm2Counter.opt_ne_safe`).
   - **Fix:** a modified shield `MDP.safeShieldAS` that does not act on histories of
     probability zero (`SafeAS.lean`). With it, the results hold, including
     `Allow(σ_opt) = Allow(σ'_Safe) = Safe` (`MDP.lemma2_fixed_shield`).
2. **Theorem 4, pessimistic shield, (P−).**
   - **What goes wrong:** after its first intervention, `σ_pess` judges choices against the
     *shielded* history. Under the paper's definition of (P−) it can therefore block a choice
     that no unsafe continuation of the original policy uses
     (`PessCounter.pessShield_not_weakPermissive`).
   - **Fix:** a corrected definition `WeakPermissive'`, where the unsafe witness must agree
     with what the shield actually observes. `σ_pess` satisfies it
     (`MDP.pessShield_weakPermissive'`), and Lemma 4 (P+ ⇒ P−′) still holds
     (`weakPermissive'_of_strongPermissive`).
3. **Conjecture 1.** It is false on the same counterexample MDP: every saturated shield allows
   a policy that `σ_pess` blocks (`PessCounter.conjecture1_false`).
4. **Smaller gaps:**
   - Theorem 1 needs the policy set to be non-empty, and its proof is replaced by induction on
     histories.
   - Lemmas 13 and 14 need bad states to be absorbing (`MDP.BadAbsorbing`).
   - The proof of (S+) for `σ_pess` applies Lemma 14 to `T(π)` instead of `π`.

## Modelling choices

These choices are also documented in [`ProbShields/Basic.lean`](ProbShields/Basic.lean).

- **MDP:** state and action spaces are finite, and every action is enabled in every state.
- **Paths and histories:** stored as lists in reverse order, so the head is the most recent
  step.
- **Reachability probability:** defined as the supremum of bounded-horizon reachability. This
  avoids constructing the path measure.
- **Probabilities:** take values in `ℝ≥0∞`.
- **Canonical shields:** formalized for the projection to safe actions (`MDP.projSafe`).
  Saturation (Theorems 5 and 7, Lemma 6) is taken within this lattice of canonical shields.

## Repository layout

| File | Contents |
|---|---|
| `Basic`, `Canonical`, `Lattice` | MDPs, policies, shields, allowed policies; Theorem 1, Lemma 1, Theorem 6, Lemma 8 |
| `Impossibility` | Theorem 3 (no shield is both safe and permissive) |
| `Values`, `Bellman` | `V_min`, `V_max`, Bellman equation |
| `Thm2`, `Thm2Counter`, `SafeAS` | `σ_Safe`: Theorem 2, its counterexample and the fixed shield |
| `Risk`, `OptWeak`, `Pess`, `PessCounter` | Optimistic and pessimistic shields: Theorem 4, Lemmas 13–14, (P−) counterexample |
| `Lemma2`, `Lemma5` | Inclusion of allowed sets; the δ-shield |
| `Saturated`, `Convex`, `Thm7`, `Lemma12` | Saturated shields: Theorem 5, Lemma 6, Theorem 7 |
| `Constructed`, `Lemma9`, `Lemma11` | Constructing saturated shields: Theorem 8, Lemmas 9 and 11 |
| `Conjecture` | Refutation of Conjecture 1 |
| `Fixes` | Fixed versions of broken claims, corrected (P−) |
| `Paper` | Index of all results |

## Building

You need [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.37.0-rc2`)
and Mathlib are pinned by `lean-toolchain` and `lake-manifest.json`.

```bash
git clone https://github.com/wirscheundwolde/ProbShields.git
cd ProbShields
lake exe cache get   # download prebuilt Mathlib
lake build
```

To check the axioms used by a result, add a line to a Lean file such as:

```lean
#print axioms ProbShields.MDP.pessShield_weakPermissive'
```

## How this was made

The formalization was produced with AI assistance: Claude Code with the
[lean4-skills](https://github.com/cameronfreer/lean4-skills) plugin, working from the paper PDF.
It is not an official artifact of the paper and is not endorsed by its authors. Lean's kernel
checks every proof. The
**statements**, however, are human-reviewable translations of the paper. If you rely on a
result, read its Lean statement against the paper. The index in `Paper.lean` notes every
known deviation.

## Citing

If you use this formalization, please cite the paper above and link to this repository.
