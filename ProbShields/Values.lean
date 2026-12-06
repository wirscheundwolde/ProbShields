/-
Values `V_min`, `V_max`, safe actions `ActSafe`, the restriction `d|_X`, and the shield
`σ_Safe` (Example 1).
-/
import ProbShields.Basic

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)

/-- The MDP `M` started in state `s`. -/
def MDP.from (s : S) : MDP S Act := { M with s₀ := s }

variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)]

instance (s : S) : DecidablePred (· ∈ (M.from s).bad) := ‹DecidablePred (· ∈ M.bad)›

/-- `V_min(s) = inf_π Pr^{M^π}(s ⊨ ◇ bad)`. -/
noncomputable def MDP.Vmin (s : S) : ℝ≥0∞ := ⨅ π : Policy S Act, (M.from s).prob π

/-- `V_max(s) = sup_π Pr^{M^π}(s ⊨ ◇ bad)`. -/
noncomputable def MDP.Vmax (s : S) : ℝ≥0∞ := ⨆ π : Policy S Act, (M.from s).prob π

/-- Safe actions: those that preserve `V_min`. -/
def MDP.ActSafe (s : S) : Set Act := {a | ∑ s', M.P s a s' * M.Vmin s' = M.Vmin s}

/-- `Q_dir(s, d)` for a value function `V`. -/
noncomputable def MDP.Q (V : S → ℝ≥0∞) (s : S) (d : PMF Act) : ℝ≥0∞ :=
  ∑ a, d a * ∑ s', M.P s a s' * V s'

/-- The uniform distribution on a nonempty finset. -/
noncomputable def uniformOn {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  open Classical in
  PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      classical
      rw [Finset.sum_ite_of_true (fun _ h => h), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (by simp))
    (fun a ha => by simp [ha])

lemma uniformOn_apply {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformOn s hs a = open Classical in if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformOn]

/-- The restriction `d|_X`: `d` conditioned on `X`, or uniform on `X` if `d` gives `X` no mass.
(If `X` is empty we return `d`; this case does not occur for `X = ActSafe s`.) -/
noncomputable def restrict (d : PMF Act) (X : Set Act) : PMF Act :=
  open Classical in
  if h : ∃ a ∈ X, a ∈ d.support then d.filter X h
  else if hX : (Finset.univ.filter (· ∈ X)).Nonempty then uniformOn _ hX else d

/-- The shield `σ_Safe` of Example 1. -/
noncomputable def MDP.safeShield : Shield S Act := fun h d =>
  restrict d (M.ActSafe (M.last (Hist.path h)))

@[simp] lemma MDP.from_s₀ (s : S) : (M.from s).s₀ = s := rfl
@[simp] lemma MDP.from_P (s : S) : (M.from s).P = M.P := rfl
@[simp] lemma MDP.from_bad (s : S) : (M.from s).bad = M.bad := rfl

omit [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] in
@[simp] lemma MDP.last_cons (x : Act × S) (τ : FinPath S Act) : M.last (x :: τ) = x.2 := rfl

omit [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] in
@[simp] lemma MDP.last_nil : M.last [] = M.s₀ := rfl

lemma MDP.reachN_of_bad (π : Policy S Act) (n : ℕ) {τ : FinPath S Act} (hτ : M.last τ ∈ M.bad) :
    M.reachN π n τ = 1 := by
  unfold MDP.reachN; simp [hτ]

/-- From an absorbing non-bad state, bad states are never reached. -/
lemma MDP.reachN_absorbing {s : S} (hs : s ∉ M.bad) (hP : ∀ a, M.P s a = PMF.pure s)
    (π : Policy S Act) (n : ℕ) : ∀ τ, M.last τ = s → M.reachN π n τ = 0 := by
  induction n with
  | zero => intro τ hτ; unfold MDP.reachN; simp [hτ, hs]
  | succ n ih =>
    intro τ hτ
    unfold MDP.reachN
    simp only [hτ, hs, ite_false, hP]
    refine Finset.sum_eq_zero fun a _ => ?_
    classical
    simp [PMF.pure_apply, ih ((a, s) :: τ) rfl]

lemma MDP.prob_absorbing {s : S} (hs : s ∉ M.bad) (hP : ∀ a, M.P s a = PMF.pure s)
    (π : Policy S Act) : (M.from s).prob π = 0 := by
  simp only [MDP.prob, MDP.reach]
  refine ENNReal.iSup_eq_zero.2 fun n => ?_
  exact (M.from s).reachN_absorbing (s := s) hs hP π n [] rfl

lemma MDP.Vmin_absorbing [Nonempty Act] {s : S} (hs : s ∉ M.bad) (hP : ∀ a, M.P s a = PMF.pure s) :
    M.Vmin s = 0 := by
  haveI : Nonempty (Policy S Act) := ⟨fun _ => PMF.pure (Classical.arbitrary Act)⟩
  simp [MDP.Vmin, M.prob_absorbing hs hP]

lemma MDP.Vmin_bad [Nonempty Act] {s : S} (hs : s ∈ M.bad) : M.Vmin s = 1 := by
  simp only [MDP.Vmin, MDP.prob, MDP.reach]
  have : ∀ π n, (M.from s).reachN π n [] = 1 := fun π n => (M.from s).reachN_of_bad π n hs
  apply le_antisymm
  · exact (iInf_le _ fun _ => PMF.pure (Classical.arbitrary Act)).trans
      (iSup_le fun n => (this _ n).le)
  · exact le_iInf fun π => (this π 0).symm.le.trans
      (le_iSup (fun n => (M.from s).reachN π n []) 0)

end ProbShields
