/-
Corrected versions of the claims that fail as stated.

* **Theorem 2 (P+)**, fixed: with `Allow` requiring `T(π) = π` on *all* paths, (P+) fails because
  `σ_Safe` overrides choices on paths that `π` never visits. Fix: `σ_Safe` leaves every
  `0`-safe policy unchanged on every path that the policy reaches with positive probability
  (`MDP.safeShield_permissive_as`).
* **Lemma 2 (`ν = 0`)**, fixed: the three shields need not coincide, but every policy allowed by
  `σ_opt` (hence by `σ_pess`, `σ_Safe`) is `0`-safe, and is therefore left unchanged by
  `σ_Safe` on its positive-probability paths (`MDP.opt_allow_safe_zero`, `MDP.lemma2_fixed`).
* **Theorem 4, pessimistic (P−)**, fixed: (P−) holds at the *first* intervention of `σ_pess`
  (before the shielded history and the policy's own history diverge):
  `MDP.pess_weakPermissive_first`.
-/
import ProbShields.Lemma2
import ProbShields.Thm7

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- Probability of following the finite path `τ` under `π`. -/
noncomputable def MDP.pathPr (π : Policy S Act) : FinPath S Act → ℝ≥0∞
  | [] => 1
  | (a, s) :: τ => MDP.pathPr π τ * π τ a * M.P (M.last τ) a s

lemma MDP.histPr_histOf (π : Policy S Act) : ∀ τ, M.histPr (histOf π τ) = M.pathPr π τ
  | [] => rfl
  | (a, s) :: τ => by
    simp only [histOf, MDP.histPr, MDP.pathPr, path_histOf, MDP.histPr_histOf π τ]

/-- A risk-free policy has risk zero on every path it reaches with positive probability. -/
lemma MDP.reach_zero_of_pathPr {π : Policy S Act} (hπ : M.prob π = 0) :
    ∀ τ, M.pathPr π τ ≠ 0 → M.reach π τ = 0
  | [], _ => hπ
  | (a, s) :: τ, hp => by
    simp only [MDP.pathPr, ne_eq, mul_eq_zero, not_or] at hp
    obtain ⟨⟨hτ, ha⟩, hP⟩ := hp
    have h0 := MDP.reach_zero_of_pathPr hπ τ hτ
    rw [M.reach_eq] at h0
    split_ifs at h0
    · exact absurd h0 one_ne_zero
    have h1 := (Finset.sum_eq_zero_iff.1 h0) a (Finset.mem_univ _)
    have h2 := (mul_eq_zero.1 h1).resolve_left ha
    have h3 := (Finset.sum_eq_zero_iff.1 h2) s (Finset.mem_univ _)
    exact (mul_eq_zero.1 h3).resolve_left hP

/-- At a path of risk zero, a policy only plays safe actions. -/
lemma MDP.support_safe_of_reach_zero {π : Policy S Act} {τ : FinPath S Act}
    (h : M.reach π τ = 0) : (π τ).support ⊆ M.ActSafe (M.last τ) := by
  have hV : M.Vmin (M.last τ) = 0 := le_antisymm ((M.Vmin_le_reach π τ).trans h.le) zero_le
  rw [M.reach_eq] at h
  split_ifs at h
  · exact absurd h one_ne_zero
  intro a ha
  have ha' : π τ a ≠ 0 := (PMF.mem_support_iff _ _).1 ha
  have h1 := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff.1 h) a (Finset.mem_univ _))).resolve_left ha'
  show ∑ s', M.P (M.last τ) a s' * M.Vmin s' = M.Vmin (M.last τ)
  rw [hV]
  refine le_antisymm (le_of_le_of_eq (Finset.sum_le_sum fun s' _ => ?_) h1) zero_le
  gcongr
  simpa using M.Vmin_le_reach π ((a, s') :: τ)

/-- **Theorem 2 (P+), fixed.** `σ_Safe` leaves a `0`-safe policy unchanged on every path the
policy reaches with positive probability. -/
theorem MDP.safeShield_permissive_as {π : Policy S Act} (hπ : π ∈ M.Safe 0) (τ : FinPath S Act)
    (hτ : M.pathPr π τ ≠ 0) : M.safeShield.T π τ = π τ := by
  have hr := M.reach_zero_of_pathPr (le_antisymm hπ zero_le) τ hτ
  show restrict (π τ) (M.ActSafe (M.last (Hist.path (M.safeShield.hist π τ)))) = π τ
  rw [path_hist]
  exact restrict_of_support (M.support_safe_of_reach_zero hr)

/-- A policy playing only safe actions on its positive-probability paths has risk `≤ V_min`. -/
lemma MDP.prob_le_Vmin_of_safe_as {π : Policy S Act}
    (h : ∀ τ, M.pathPr π τ ≠ 0 → M.last τ ∉ M.bad → (π τ).support ⊆ M.ActSafe (M.last τ)) :
    M.prob π ≤ M.Vmin M.s₀ := by
  classical
  let f : FinPath S Act → ℝ≥0∞ := fun τ => if M.pathPr π τ ≠ 0 then M.Vmin (M.last τ) else 1
  have hsuper : ∀ τ, (if M.last τ ∈ M.bad then 1 else
      ∑ b, π τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)) ≤ f τ := by
    intro τ
    by_cases hp : M.pathPr π τ ≠ 0
    · have hf : f τ = M.Vmin (M.last τ) := if_pos hp
      rw [hf]
      by_cases hb : M.last τ ∈ M.bad
      · rw [if_pos hb, M.Vmin_bad hb]
      rw [if_neg hb, ← M.sum_safe_Vmin (h τ hp hb)]
      refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
      by_cases hb0 : π τ b = 0
      · simp [hb0]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases hP : M.P (M.last τ) b s' = 0
      · simp [hP]
      · have : M.pathPr π ((b, s') :: τ) ≠ 0 := by
          simp only [MDP.pathPr]; exact mul_ne_zero (mul_ne_zero hp hb0) hP
        simp only [f, if_pos this, MDP.last_cons]
    · have hf : f τ = 1 := if_neg hp
      rw [hf]
      split_ifs
      · exact le_rfl
      · calc ∑ b, π τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)
            ≤ ∑ b, π τ b * ∑ s', M.P (M.last τ) b s' * 1 := by
              gcongr with b _ s' _
              simp only [f]; split_ifs
              · exact M.Vmin_le_one _
              · exact le_rfl
          _ = 1 := by simp [pmf_sum_one]
  have := M.reach_le_of_super π f hsuper []
  show M.reach π [] ≤ M.Vmin M.s₀
  simpa [f, MDP.pathPr] using this

/-- For `ν = 0`: every policy allowed by `σ_opt` is `0`-safe. -/
theorem MDP.opt_allow_safe_zero (h0 : M.Vmin M.s₀ = 0) {π : Policy S Act}
    (hπ : π ∈ (M.optShield 0).Allow) : π ∈ M.Safe 0 := by
  show M.prob π ≤ 0
  rw [← h0]
  refine M.prob_le_Vmin_of_safe_as fun τ hp hb => ?_
  have e := (Shield.mem_allow_iff _).1 hπ τ
  unfold MDP.optShield at e
  split_ifs at e with hr
  · -- incurred risk zero: `Q_min(π τ) = V_min`
    rw [h0, tsub_zero, nonpos_iff_eq_zero] at hr
    have hq : M.Qmin (M.last τ) (π τ) ≤ M.Vmin (M.last τ) := by
      have hterm : M.histPr (histOf π τ) * (M.Qmin (M.last τ) (π τ) - M.Vmin (M.last τ)) = 0 := by
        cases τ with
        | nil => simpa [MDP.irisk, histOf, MDP.histPr] using hr
        | cons x τ₀ =>
          obtain ⟨a, s⟩ := x
          have : M.irisk (histOf π τ₀) (π τ₀) + M.histPr (histOf π ((a, s) :: τ₀)) *
              (M.Qmin s (π ((a, s) :: τ₀)) - M.Vmin s) = 0 := hr
          exact (add_eq_zero.1 this).2
      rw [M.histPr_histOf] at hterm
      exact tsub_eq_zero_iff_le.1 ((mul_eq_zero.1 hterm).resolve_left hp)
    intro a ha
    have ha' : π τ a ≠ 0 := (PMF.mem_support_iff _ _).1 ha
    have hge : ∀ b, M.Vmin (M.last τ) ≤ ∑ s', M.P (M.last τ) b s' * M.Vmin s' := fun b => by
      rw [M.Vmin_bellman hb]; exact iInf_le _ b
    show ∑ s', M.P (M.last τ) a s' * M.Vmin s' = M.Vmin (M.last τ)
    refine le_antisymm ?_ (hge a)
    by_contra hlt
    rw [not_le] at hlt
    have hVt : M.Vmin (M.last τ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one _)
    have : M.Vmin (M.last τ) < M.Qmin (M.last τ) (π τ) := by
      set V := M.Vmin (M.last τ)
      set X : Act → ℝ≥0∞ := fun b => ∑ s', M.P (M.last τ) b s' * M.Vmin s'
      have hsplit : M.Qmin (M.last τ) (π τ) = V + ∑ b, π τ b * (X b - V) := by
        calc M.Qmin (M.last τ) (π τ) = ∑ b, π τ b * X b := rfl
          _ = ∑ b, (π τ b * V + π τ b * (X b - V)) := Finset.sum_congr rfl fun b _ => by
              rw [← mul_add, add_tsub_cancel_of_le (hge b)]
          _ = V + ∑ b, π τ b * (X b - V) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_one, one_mul]
      rw [hsplit]
      refine ENNReal.lt_add_right hVt (ne_of_gt (lt_of_lt_of_le ?_
        (Finset.single_le_sum (f := fun b => π τ b * (X b - V)) (fun _ _ => zero_le)
          (Finset.mem_univ a))))
      exact ENNReal.mul_pos ha' (tsub_pos_of_lt hlt).ne'
    exact absurd hq (not_le.2 this)
  · have := M.support_of_proj (x := histOf π τ) e (by simpa using hb)
    simpa using this

/-- **Lemma 2 (`ν = 0`), fixed.** `Allow(σ_Safe) ⊆ Allow(σ_pess) ⊆ Allow(σ_opt)`, and every
policy allowed by `σ_opt` is left unchanged by `σ_Safe` on its positive-probability paths. -/
theorem MDP.lemma2_fixed (habs : M.BadAbsorbing) (h0 : M.Vmin M.s₀ = 0) :
    M.safeShield.Allow ⊆ (M.pessShield 0).Allow ∧
    (M.pessShield 0).Allow ⊆ (M.optShield 0).Allow ∧
    ∀ π ∈ (M.optShield 0).Allow, ∀ τ, M.pathPr π τ ≠ 0 → M.safeShield.T π τ = π τ :=
  ⟨M.allow_safe_subset_pess 0, M.allow_pess_subset_opt habs 0 h0.le,
    fun _ hπ τ hτ => M.safeShield_permissive_as (M.opt_allow_safe_zero h0 hπ) τ hτ⟩

end ProbShields
