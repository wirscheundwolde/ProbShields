/-
Theorem 2 claims that for `ν = 0` the shield `σ_Safe` satisfies (S+) and (P+).
With policies defined on *all* finite paths and `Allow σ = {π | T_σ(π) = π}` (Def. 5), the
(P+) part fails: a safe policy may play an unsafe action on a path it never visits itself,
and `σ_Safe` still overrides it there.

MDP: `c0 --false--> good`, `c0 --true--> c1`, `c1 --true--> bad`, `c1 --false--> good`.
The policy plays `false` everywhere except `true` on the (unvisited) path `c0 true c1`.
-/
import ProbShields.Values

open scoped ENNReal

namespace ProbShields.Thm2Counter

inductive St | c0 | c1 | good | bad
  deriving DecidableEq

open St

instance : Fintype St :=
  ⟨{c0, c1, good, bad}, by intro x; cases x <;> simp⟩

noncomputable def P : St → Bool → PMF St
  | c0, b => PMF.pure (if b then c1 else good)
  | c1, b => PMF.pure (if b then bad else good)
  | good, _ => PMF.pure good
  | bad, _ => PMF.pure bad

noncomputable def M : MDP St Bool := ⟨c0, P, {bad}⟩

instance : DecidablePred (· ∈ M.bad) := fun s => inferInstanceAs (Decidable (s = bad))

@[simp] lemma mem_bad (s : St) : s ∈ M.bad ↔ s = bad := Iff.rfl

lemma Vmin_good : M.Vmin good = 0 :=
  M.Vmin_absorbing (by simp) fun _ => rfl

lemma Vmin_bad : M.Vmin bad = 1 := M.Vmin_bad (by simp)

/-- Playing `false` everywhere. -/
noncomputable def πsafe : Policy St Bool := fun _ => PMF.pure false

/-- From a state whose `false` successor is `good`, `πsafe` never reaches `bad`. -/
lemma reachN_false (N : MDP St Bool) [DecidablePred (· ∈ N.bad)] (hN : N.bad = {bad})
    (hPN : N.P = P) (π : Policy St Bool) (n : ℕ) (τ : FinPath St Bool)
    (hτ : N.last τ = c0 ∨ N.last τ = c1) (hπ : π τ = PMF.pure false) :
    N.reachN π n τ = 0 := by
  have hgood : ∀ n τ, N.last τ = good → N.reachN π n τ = 0 :=
    fun n τ h => N.reachN_absorbing (s := good) (by simp [hN]) (fun _ => by rw [hPN]; rfl) π n τ h
  cases n with
  | zero => unfold MDP.reachN; rcases hτ with h | h <;> simp [h, hN]
  | succ n =>
    unfold MDP.reachN
    have hnb : N.last τ ∉ N.bad := by rcases hτ with h | h <;> simp [h, hN]
    rw [if_neg hnb]
    simp only [Fintype.sum_bool, hπ]
    have hP' : N.P (N.last τ) false = PMF.pure good := by
      rw [hPN]; rcases hτ with h | h <;> rw [h] <;> rfl
    simp [PMF.pure_apply, hP', hgood n ((false, good) :: τ) rfl]

lemma Vmin_c1 : M.Vmin c1 = 0 := by
  refine le_antisymm ((iInf_le _ πsafe).trans (le_of_eq ?_)) zero_le
  simp only [MDP.prob, MDP.reach]
  exact ENNReal.iSup_eq_zero.2 fun n =>
    reachN_false (M.from c1) rfl rfl πsafe n [] (Or.inr rfl) rfl

lemma actSafe_c1 : M.ActSafe c1 = {false} := by
  ext b
  cases b <;> simp [MDP.ActSafe, Vmin_c1, Vmin_good, Vmin_bad, show M.P c1 = P c1 from rfl, P,
    PMF.pure_apply]

/-- The safe policy that plays the unsafe action `true` at `c1`, but only after `c0 true c1`,
a path it never takes. -/
noncomputable def π : Policy St Bool := fun τ =>
  if τ = [(true, c1)] then PMF.pure true else PMF.pure false

lemma π_safe : π ∈ M.Safe 0 := by
  show M.prob π ≤ 0
  simp only [MDP.prob, MDP.reach]
  exact (ENNReal.iSup_eq_zero.2 fun n =>
    reachN_false M rfl rfl π n [] (Or.inl rfl) (by simp [π])).le

/-- **Theorem 2 fails for (P+)**: although `V_min(s₀) = 0 ≤ ν = 0`, the shield `σ_Safe` does
not allow the safe policy `π`. -/
theorem safeShield_not_permissive :
    M.Vmin M.s₀ = 0 ∧ π ∈ M.Safe 0 ∧ π ∉ M.safeShield.Allow := by
  classical
  refine ⟨?_, π_safe, fun hA => ?_⟩
  · refine le_antisymm ((iInf_le _ πsafe).trans (le_of_eq ?_)) zero_le
    simp only [MDP.prob, MDP.reach]
    exact ENNReal.iSup_eq_zero.2 fun n =>
      reachN_false (M.from c0) rfl rfl πsafe n [] (Or.inl rfl) rfl
  have e := DFunLike.congr_fun (congrFun hA [(true, c1)]) true
  have hpath : Hist.path (M.safeShield.hist π [(true, c1)]) = [(true, c1)] := by
    rw [Shield.hist_eq_histOf, path_histOf]
  have hπ : π [(true, c1)] = PMF.pure true := by simp [π]
  simp only [Shield.T, MDP.safeShield, hpath, hπ] at e
  have hl : M.last [(true, c1)] = c1 := rfl
  rw [hl, actSafe_c1] at e
  unfold restrict at e
  rw [dif_neg (by simp [PMF.support_pure])] at e
  split_ifs at e with hX
  · rw [uniformOn_apply] at e
    simp at e
  · exact hX ⟨false, by simp⟩

end ProbShields.Thm2Counter
