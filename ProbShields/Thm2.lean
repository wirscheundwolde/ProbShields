/-
Theorem 2, (S+) part: for `ν = 0` the shield `σ_Safe` is strongly safe.
(The (P+) part fails as stated; see `Thm2Counter.lean`.)
-/
import ProbShields.Bellman

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]

lemma restrict_support_subset {d : PMF Act} {X : Set Act} (hX : X.Nonempty) :
    (restrict d X).support ⊆ X := by
  classical
  intro a ha
  unfold restrict at ha
  split_ifs at ha with h h'
  · rw [PMF.support_filter] at ha; exact ha.1
  · rw [PMF.mem_support_iff, uniformOn_apply] at ha
    split_ifs at ha with hm
    · simpa using hm
    · exact absurd rfl ha
  · obtain ⟨a, ha⟩ := hX
    exact absurd ⟨a, by simpa using ha⟩ h'

/-- Safe actions exist in every non-bad state (the minimum in the Bellman equation is
attained). -/
lemma MDP.actSafe_nonempty {s : S} (hs : s ∉ M.bad) : (M.ActSafe s).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ
    (fun a => ∑ s', M.P s a s' * M.Vmin s') Finset.univ_nonempty
  refine ⟨a, ?_⟩
  show _ = _
  rw [M.Vmin_bellman hs]
  exact le_antisymm (le_iInf fun b => ha b (Finset.mem_univ b)) (iInf_le _ a)

omit [Fintype S] [Fintype Act] [Nonempty Act] in
lemma path_hist (σ : Shield S Act) (π : Policy S Act) (τ : FinPath S Act) :
    Hist.path (σ.hist π τ) = τ := by
  rw [Shield.hist_eq_histOf, path_histOf]

/-- Under `σ_Safe`, states with `V_min = 0` only lead to states with `V_min = 0`. -/
lemma MDP.reachN_safeShield (π : Policy S Act) (n : ℕ) :
    ∀ τ, M.Vmin (M.last τ) = 0 → M.reachN (M.safeShield.T π) n τ = 0 := by
  have hnb : ∀ s, M.Vmin s = 0 → s ∉ M.bad := fun s h hb => by
    rw [M.Vmin_bad hb] at h; exact one_ne_zero h
  induction n with
  | zero => intro τ hτ; rw [MDP.reachN_zero, if_neg (hnb _ hτ)]
  | succ n ih =>
    intro τ hτ
    rw [MDP.reachN_succ, if_neg (hnb _ hτ)]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : M.safeShield.T π τ a = 0
    · rw [ha, zero_mul]
    have haS : a ∈ M.ActSafe (M.last τ) := by
      have := restrict_support_subset (d := π τ) (M.actSafe_nonempty (hnb _ hτ))
      simp only [Shield.T, MDP.safeShield, path_hist] at ha ⊢
      exact this ((PMF.mem_support_iff _ _).2 ha)
    have hzero : ∑ s', M.P (M.last τ) a s' * M.Vmin s' = 0 := by
      have := haS; simp only [MDP.ActSafe, Set.mem_ofPred_eq] at this; rw [this, hτ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s' _ => ?_)
    have h := (Finset.sum_eq_zero_iff.1 hzero) s' (Finset.mem_univ _)
    rcases mul_eq_zero.1 h with h | h
    · rw [h, zero_mul]
    · rw [ih ((a, s') :: τ) h, mul_zero]

/-- **Theorem 2**, (S+) part. -/
theorem MDP.safeShield_strongSafe (h0 : M.Vmin M.s₀ = 0) : StrongSafe M M.safeShield 0 := by
  intro π
  show M.prob _ ≤ 0
  simp only [MDP.prob, MDP.reach]
  exact (ENNReal.iSup_eq_zero.2 fun n => M.reachN_safeShield π n [] h0).le

end ProbShields
