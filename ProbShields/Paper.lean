/-
Index: results of "Shields to Guarantee Probabilistic Safety in MDPs" (arXiv:2605.10888)
and their Lean counterparts.

* Lemma 1   — `ProbShields.Shield.mix_allow_subset`
* Theorem 1 — `ProbShields.existsUnique_canonical`
* Theorem 3 — `ProbShields.Fig2.no_safe_permissive_shield`
* Lemma 4   — `ProbShields.weakSafe_of_strongSafe`, `ProbShields.weakPermissive_of_strongPermissive`
* Theorem 6 — `ProbShields.CShield.completeLattice`, `CShield.sup_fix_iff`, `CShield.inf_fix_iff`
* Lemma 8   — `ProbShields.CShield.top_bot`
* Lemma 2   — inclusions: `ProbShields.MDP.allow_safe_subset_pess`,
  `ProbShields.MDP.allow_pess_subset_opt`
* Lemma 2   — `ν = 0 ⇒ σ_opt = σ_Safe` REFUTED: `ProbShields.Thm2Counter.opt_ne_safe`
* Lemma 5   — `ProbShields.Lemma5.deltaShield_not_weakPermissive`,
  `ProbShields.Lemma5.deltaShield_not_weakSafe`
* Lemma 12  — `ProbShields.MDP.lemma12`
* Lemma 6   — `ProbShields.MDP.saturated_convex` (binary convex combinations; saturation within
  canonical shields, `MDP.Saturated`)
* Lemma 7   — not formalized: a meta-theoretic claim (independence of the axiom of choice)
* Lemma 9   — `ProbShields.MDP.joinJ_safe_iff` (value `MDP.VJ` of Def. 13, prefix closure
  `MDP.closeJ`)
* Lemma 11  — `ProbShields.Fig2.onlineT_unsafe` (step-wise transformer `MDP.onlineT`)
* Theorem 8 — `ProbShields.MDP.construct_saturated_safe` (point shields `MDP.point`, safe
  extension `MDP.safeExt`, constructed shields `MDP.construct`; also `σ_Safe` is (S+) for all
  `ν ≥ V_min(s₀)`: `MDP.safeShield_strongSafe'`)
* Theorem 7 — `ProbShields.MDP.pess_le_saturated`, `ProbShields.MDP.opt_eq_sSup_saturated`
  (allow sets; needs absorbing bad states and `V_min(s₀) ≤ ν`)
* Theorem 5 — `ProbShields.MDP.exists_saturated` (Zorn over safe canonical shields; assumes some
  safe canonical shield exists, e.g. `exists_saturated_of_Vmin_zero`); chain step
  `MDP.sSup_chain_safe`
* Lemma 13  — `ProbShields.MDP.irisk_le` (additive form; assumes bad states absorbing).
  Incurred risk `MDP.irisk` and the budget test of `MDP.optShield` are real-valued as in the
  paper (`irisk ≤ ν - V_min(s₀)` read in the extended reals). The truncated `ℝ≥0∞` forms
  `MDP.iriskE`/`MDP.optShieldE` agree with them for absorbing bad states and `V_min(s₀) ≤ ν`
  (`MDP.irisk_eq`, `MDP.optShield_eq`); `MDP.opt_allow_safe_zero` now assumes absorbing bad states.
* Theorem 4 — optimistic shield (P+): `ProbShields.MDP.optShield_strongPermissive`
* Theorem 4 — optimistic shield (S−): `ProbShields.MDP.optShield_weakSafe`
* Lemma 14  — `ProbShields.MDP.isafety_le` (additive form; assumes bad states absorbing)
* Theorem 4 — pessimistic shield (S+): `ProbShields.MDP.pessShield_strongSafe`
  (proof differs from the paper: Lemma 14 is applied to T(π), not π)
* Theorem 4 — pessimistic shield (P−) REFUTED:
  `ProbShields.PessCounter.pessShield_not_weakPermissive` (the shield measures incurred safety on
  T(π)'s history, not π's)
* Bellman equation for V_min (infrastructure) — `ProbShields.MDP.Vmin_bellman`
* Theorem 2 — (S+) part: `ProbShields.MDP.safeShield_strongSafe`
* Theorem 2 — (P+) part REFUTED as stated: `ProbShields.Thm2Counter.safeShield_not_permissive`
  (a safe policy may act unsafely on paths it never visits; σ_Safe still overrides it there)
* Conjecture 1 (`σ_pess = ⨅ SatShields`) REFUTED: `ProbShields.PessCounter.conjecture1_false`
  (every saturated shield allows a policy that σ_pess blocks; uses Lemma 6 and the general
  `MDP.saturated_keep_of_safe`)

## Broken claims and their fixed versions (all in `ProbShields/Fixes.lean` unless noted)

* Theorem 2, fixed by changing the shield (`ProbShields/SafeAS.lean`): `MDP.safeShieldAS` does
  not intervene on histories of probability zero (`histPr h = 0`). It satisfies (S+) for all
  `ν ≥ V_min(s₀)` (`MDP.safeShieldAS_strongSafe`) and (P+) for `ν = 0`
  (`MDP.safeShieldAS_strongPermissive`). With it, Lemma 2 (`ν = 0`) becomes
  `Allow(σ_opt) = Allow(σ'_Safe) = Safe` (`MDP.lemma2_fixed_shield`).
* Theorem 2 (P+), alternative fix keeping σ_Safe. Broken: `Allow` demands `T(π) = π` on *every*
  path, including paths `π` never visits. Fix: for `ν = 0`, σ_Safe leaves every safe policy
  unchanged on every path the policy reaches with positive probability —
  `ProbShields.MDP.safeShield_permissive_as`.
* Lemma 2, `ν = 0` part. Broken: the three shields need not be equal (same reason). Fix: the
  inclusions hold, and every policy allowed by σ_opt (hence σ_pess, σ_Safe) is 0-safe and is left
  unchanged by σ_Safe on its positive-probability paths — `ProbShields.MDP.lemma2_fixed`
  (with `MDP.opt_allow_safe_zero`). Assumes `V_min(s₀) = 0` (needed for any 0-safe policy).
* Theorem 4, pessimistic (P−), fixed by correcting the definition of (P−): the unsafe witness must
  agree with what the shield observes — the shielded choices `T(π)` before `τ` and the proposed
  `π(τ)` at `τ` — not with `π`'s original earlier choices, which the shield cannot see
  (`ProbShields.WeakPermissive'`). Then σ_pess satisfies (P−'):
  `ProbShields.MDP.pessShield_weakPermissive'`, and Lemma 4 (P+ ⇒ P−') still holds:
  `ProbShields.weakPermissive'_of_strongPermissive`.
* Theorem 4, pessimistic (P−), alternative fix keeping the paper's (P−). Broken: after a first
  intervention, σ_pess judges choices on the *shielded* history, so it may block choices that no
  unsafe continuation of `π` uses. Fix: (P−) holds at the first intervention —
  `ProbShields.MDP.pess_weakPermissive_first`
  (core: `MDP.exists_unsafe_of_isafety`, a converse of Lemma 14 via ε-worst-case continuations).
* Theorem 4, pessimistic (S+). The claim is true but the paper's proof is flawed; the Lean proof
  applies Lemma 14 to `T(π)` — `ProbShields.MDP.pessShield_strongSafe`.
* Theorem 1. Fixed by adding the hypothesis that the policy set is non-empty (`Thm1Hyp.nonempty`);
  the paper's proof was circular and is replaced by induction on histories.
* Lemmas 13, 14 (and the parts of Theorem 4 built on them). Fixed by assuming that bad states are
  absorbing (`MDP.BadAbsorbing`).
* Theorem 5. Stated relative to the existence of a safe canonical shield; for `ν ≥ V_min(s₀)`
  this holds because σ_Safe is safe (`MDP.safeShield_strongSafe'`), and every safe policy lies in
  a saturated shield (`MDP.exists_saturated_allow`).
-/
import ProbShields.Basic
import ProbShields.Canonical
import ProbShields.Impossibility
import ProbShields.Lattice
import ProbShields.Values
import ProbShields.Thm2Counter
import ProbShields.Bellman
import ProbShields.Thm2
import ProbShields.Risk
import ProbShields.Pess
import ProbShields.OptWeak
import ProbShields.Lemma2
import ProbShields.PessCounter
import ProbShields.Lemma5
import ProbShields.Saturated
import ProbShields.Lemma12
import ProbShields.Convex
import ProbShields.Thm7
import ProbShields.Constructed
import ProbShields.Lemma11
import ProbShields.Lemma9
import ProbShields.Conjecture
import ProbShields.Fixes
import ProbShields.SafeAS
