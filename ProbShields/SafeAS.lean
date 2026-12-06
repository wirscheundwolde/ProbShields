/-
Theorem 2 fixed by changing the shield, not `Allow`.

`σ_Safe` fails (P+) only because it also projects on histories that have probability zero under
the recorded choices (paths the policy never visits). The corrected shield `σ'_Safe` leaves the
choice unchanged on such histories (`histPr h = 0`), and projects to safe actions otherwise.
It satisfies (S+) for every `ν ≥ V_min(s₀)` and (P+) for `ν = 0` — the statement of Theorem 2.
Consequently, for `ν = 0`, `Allow(σ_opt) = Allow(σ'_Safe) = Safe` (Lemma 2, `ν = 0`, fixed).
-/
import ProbShields.Fixes

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- The corrected safe shield: no intervention on probability-zero histories. -/
noncomputable def MDP.safeShieldAS : Shield S Act := fun h d =>
  open Classical in
  if M.histPr h = 0 then d else restrict d (M.ActSafe (M.last (Hist.path h)))

lemma MDP.safeShieldAS_idem (h : Hist S Act) (d : PMF Act) :
    M.safeShieldAS h (M.safeShieldAS h d) = M.safeShieldAS h d := by
  unfold MDP.safeShieldAS
  split_ifs
  · rfl
  · exact restrict_idem _ _

/-- **Theorem 2 (S+)** for the corrected shield, for every `ν ≥ V_min(s₀)`. -/
theorem MDP.safeShieldAS_strongSafe (ν : ℝ≥0∞) (hν : M.Vmin M.s₀ ≤ ν) :
    StrongSafe M M.safeShieldAS ν := by
  intro π
  have hρ := Shield.T_mem_allow_of_idem M.safeShieldAS_idem π
  generalize M.safeShieldAS.T π = ρ at hρ ⊢
  show M.prob ρ ≤ ν
  refine le_trans (M.prob_le_Vmin_of_safe_as fun τ hp hb => ?_) hν
  have e := (Shield.mem_allow_iff _).1 hρ τ
  unfold MDP.safeShieldAS at e
  rw [if_neg (by rw [M.histPr_histOf]; exact hp), path_histOf] at e
  have := restrict_support_subset (d := ρ τ) (M.actSafe_nonempty hb)
  rwa [e] at this

/-- **Theorem 2 (P+)** for the corrected shield (`ν = 0`). -/
theorem MDP.safeShieldAS_strongPermissive : StrongPermissive M M.safeShieldAS 0 := by
  intro π hπ
  rw [Shield.mem_allow_iff]; intro τ
  unfold MDP.safeShieldAS
  split_ifs with h0
  · rfl
  rw [M.histPr_histOf] at h0
  rw [path_histOf]
  exact restrict_of_support
    (M.support_safe_of_reach_zero (M.reach_zero_of_pathPr (le_antisymm hπ zero_le) τ h0))

/-- **Lemma 2 (`ν = 0`)**, with the corrected safe shield: `σ_opt` and `σ'_Safe` allow exactly
the `0`-safe policies. -/
theorem MDP.lemma2_fixed_shield (habs : M.BadAbsorbing) (h0 : M.Vmin M.s₀ = 0) :
    (M.optShield 0).Allow = M.Safe 0 ∧ M.safeShieldAS.Allow = M.Safe 0 := by
  have hS : M.safeShieldAS.Allow ⊆ M.Safe 0 := fun π hπ => by
    have := M.safeShieldAS_strongSafe 0 h0.le π
    rwa [show M.safeShieldAS.T π = π from hπ] at this
  exact ⟨Set.Subset.antisymm (fun _ hπ => M.opt_allow_safe_zero habs h0 hπ)
      (M.optShield_strongPermissive habs 0),
    Set.Subset.antisymm hS M.safeShieldAS_strongPermissive⟩

end ProbShields
