/-
Lemma 2: `Allow(σ_Safe) ⊆ Allow(σ_pess) ⊆ Allow(σ_opt)`.
The second claim of Lemma 2 (`ν = 0 ⇒ σ_pess = σ_opt = σ_Safe`) fails as stated: on the MDP of
`Thm2Counter`, `σ_opt` allows a policy that `σ_Safe` does not.
-/
import ProbShields.OptWeak
import ProbShields.Thm2Counter

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

lemma restrict_of_support {d : PMF Act} {X : Set Act} (hd : d.support ⊆ X) :
    restrict d X = d := by
  classical
  have hex : ∃ a ∈ X, a ∈ d.support := by
    obtain ⟨a, ha⟩ := d.support_nonempty
    exact ⟨a, hd ha, ha⟩
  unfold restrict
  rw [dif_pos hex]
  ext a
  rw [PMF.filter_apply]
  have hind : ∀ a, X.indicator d a = d a := fun a => by
    by_cases ha : a ∈ X
    · simp [ha]
    · have : a ∉ d.support := fun h => ha (hd h)
      simp [ha, (PMF.apply_eq_zero_iff _ _).2 this]
  simp only [hind]
  rw [d.tsum_coe, inv_one, mul_one]

/-- **Lemma 2**, first inclusion. -/
theorem MDP.allow_safe_subset_pess (ν : ℝ≥0∞) : M.safeShield.Allow ⊆ (M.pessShield ν).Allow := by
  intro π hπ
  rw [Shield.mem_allow_iff] at hπ ⊢
  intro τ
  have e := hπ τ
  unfold MDP.safeShield at e
  unfold MDP.pessShield
  split_ifs
  · rfl
  · exact e

/-- **Lemma 2**, second inclusion. -/
theorem MDP.allow_pess_subset_opt (habs : M.BadAbsorbing) (ν : ℝ≥0∞)
    (hν : M.Vmin M.s₀ ≤ ν) : (M.pessShield ν).Allow ⊆ (M.optShield ν).Allow := by
  intro π hπ
  have hsafe : π ∈ M.Safe ν := by
    have := M.pessShield_strongSafe habs ν hν π
    rwa [show (M.pessShield ν).T π = π from hπ] at this
  exact M.optShield_strongPermissive habs ν hsafe

end ProbShields

namespace ProbShields.Thm2Counter

open St

lemma badAbsorbing : M.BadAbsorbing := by
  intro s hs a s' hP
  simp only [mem_bad] at hs
  subst hs
  by_contra h
  have h' : s' ≠ bad := h
  exact hP (by rw [show M.P bad a = PMF.pure bad from rfl, PMF.pure_apply, if_neg h'])

/-- **Lemma 2**, second claim, fails: for `ν = 0`, `σ_opt` allows a policy `σ_Safe` rejects. -/
theorem opt_ne_safe : π ∈ (M.optShield 0).Allow ∧ π ∉ M.safeShield.Allow :=
  ⟨M.optShield_strongPermissive badAbsorbing 0 π_safe, safeShield_not_permissive.2.2⟩

end ProbShields.Thm2Counter
