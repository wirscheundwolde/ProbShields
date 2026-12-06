/-
Section 5: saturated shields. Theorem 5 (existence, via Zorn's lemma) for canonical shields
with the projection to safe actions.

As in the paper's proof, saturation is established within the lattice of canonical shields:
no safe canonical shield allows strictly more policies.
-/
import ProbShields.Lattice
import ProbShields.Lemma2

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- The projection to safe actions, `d ↦ d|_{ActSafe(last h)}`. -/
noncomputable def MDP.projSafe : Hist S Act → PMF Act → PMF Act := fun h d =>
  restrict d (M.ActSafe (M.last (Hist.path h)))

omit [Fintype S] [DecidablePred (· ∈ M.bad)] in
lemma restrict_idem (d : PMF Act) (X : Set Act) : restrict (restrict d X) X = restrict d X := by
  classical
  by_cases hX : X.Nonempty
  · refine restrict_of_support ?_
    unfold restrict
    split_ifs with h1 h2
    · rw [PMF.support_filter]; exact Set.inter_subset_left
    · intro a ha
      rw [PMF.mem_support_iff, uniformOn_apply] at ha
      split_ifs at ha with hm
      · simpa using hm
      · exact absurd rfl ha
    · exfalso; obtain ⟨a, ha⟩ := hX; exact h2 ⟨a, by simpa using ha⟩
  · have : X = ∅ := Set.not_nonempty_iff_eq_empty.1 hX
    subst this
    simp [restrict]

lemma MDP.projSafe_idem (h : Hist S Act) (d : PMF Act) :
    M.projSafe h (M.projSafe h d) = M.projSafe h d := restrict_idem _ _

/-- Safe policies, as a predicate on canonical shields. -/
def MDP.SafeShield (ν : ℝ≥0∞) (σ : Shield S Act) : Prop := StrongSafe M σ ν

/-- For canonical shields, strong safety means every allowed policy is safe. -/
lemma MDP.strongSafe_iff_allow (ν : ℝ≥0∞) {σ : Shield S Act} (hσ : Canonical M.projSafe σ) :
    StrongSafe M σ ν ↔ σ.Allow ⊆ M.Safe ν := by
  constructor
  · intro h π hπ
    have := h π
    rwa [show σ.T π = π from hπ] at this
  · intro h π
    exact h (hσ.T_mem_allow M.projSafe M.projSafe_idem π)

/-- Bounded-horizon reachability only depends on the policy at short paths. -/
lemma MDP.reachN_congr {π π' : Policy S Act} (N : ℕ)
    (h : ∀ τ : FinPath S Act, τ.length < N → π τ = π' τ) :
    ∀ n τ, τ.length + n ≤ N → M.reachN π n τ = M.reachN π' n τ := by
  intro n
  induction n with
  | zero => intro τ _; simp [MDP.reachN_zero]
  | succ n ih =>
    intro τ hτ
    rw [M.reachN_succ, M.reachN_succ, h τ (by omega)]
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [ih _ (by simp; omega)]

/-- The supremum of a nonempty chain of safe canonical shields is safe. -/
lemma MDP.sSup_chain_safe (ν : ℝ≥0∞) (c : Set (CShield M.projSafe))
    (hc : IsChain (fun σ σ' : CShield M.projSafe => σ.1.Allow ⊆ σ'.1.Allow) c)
    (hne : c.Nonempty) (hsafe : ∀ σ ∈ c, StrongSafe M σ.1 ν) :
    StrongSafe M (sSupShield c) ν := by
  classical
  intro π
  have hρ : (sSupShield c).T π ∈ (sSupShield c).Allow :=
    (canonical_sSup M.projSafe_idem c).T_mem_allow M.projSafe M.projSafe_idem π
  generalize (sSupShield c).T π = ρ at hρ ⊢
  show M.prob ρ ≤ ν
  refine iSup_le fun N => ?_
  have hchoice : ∀ τ, ∃ σ ∈ c, σ.1 (histOf ρ τ) (ρ τ) = ρ τ := by
    intro τ
    have e := (Shield.mem_allow_iff _).1 hρ τ
    unfold sSupShield at e
    split_ifs at e with hex
    · exact hex
    · obtain ⟨σ, hσ⟩ := hne
      refine ⟨σ, hσ, ?_⟩
      rcases σ.2.mem (histOf ρ τ) (ρ τ) with e' | e'
      · exact e'
      · exact e'.trans e
  choose f hfc hff using hchoice
  have hub : ∀ t : Finset (FinPath S Act), ∃ m ∈ c, ∀ τ ∈ t, (f τ).1.Allow ⊆ m.1.Allow := by
    intro t
    induction t using Finset.induction_on with
    | empty => obtain ⟨σ, hσ⟩ := hne; exact ⟨σ, hσ, by simp⟩
    | insert τ t _ ih =>
      obtain ⟨m, hm, hmt⟩ := ih
      by_cases he : f τ = m
      · refine ⟨m, hm, ?_⟩
        intro τ' hτ'
        rcases Finset.mem_insert.1 hτ' with rfl | h'
        · rw [he]
        · exact hmt τ' h'
      rcases hc (hfc τ) hm he with h1 | h1
      · refine ⟨m, hm, ?_⟩
        intro τ' hτ'
        rcases Finset.mem_insert.1 hτ' with rfl | h'
        · exact h1
        · exact hmt τ' h'
      · refine ⟨f τ, hfc τ, ?_⟩
        intro τ' hτ'
        rcases Finset.mem_insert.1 hτ' with rfl | h'
        · exact subset_rfl
        · exact (hmt τ' h').trans h1
  have hfin : {τ : FinPath S Act | τ.length < N}.Finite := List.finite_length_lt _ N
  obtain ⟨m, hm, hmt⟩ := hub hfin.toFinset
  have hkeep : ∀ τ : FinPath S Act, τ.length < N → m.1 (histOf ρ τ) (ρ τ) = ρ τ := by
    intro τ hτ
    have hsub := hmt τ (by simpa using hτ)
    rcases ((f τ).2.fix_iff M.projSafe M.projSafe_idem _ _).1 (hff τ) with e | ⟨π', hπ', hcons, hd⟩
    · exact (m.2.fix_iff M.projSafe M.projSafe_idem _ _).2 (Or.inl e)
    · exact (m.2.fix_iff M.projSafe M.projSafe_idem _ _).2 (Or.inr ⟨π', hsub hπ', hcons, hd⟩)
  have hhist : ∀ τ : FinPath S Act, τ.length ≤ N → m.1.hist ρ τ = histOf ρ τ := by
    intro τ
    induction τ with
    | nil => intro _; rfl
    | cons x τ ih =>
      obtain ⟨a, s⟩ := x
      intro hτ
      simp only [List.length_cons] at hτ
      show (m.1 (m.1.hist ρ τ) (ρ τ), a, s) :: m.1.hist ρ τ = (ρ τ, a, s) :: histOf ρ τ
      rw [ih (by omega), hkeep τ (by omega)]
  have hT : ∀ τ : FinPath S Act, τ.length < N → ρ τ = m.1.T ρ τ := by
    intro τ hτ
    show ρ τ = m.1 (m.1.hist ρ τ) (ρ τ)
    rw [hhist τ hτ.le, hkeep τ hτ]
  rw [M.reachN_congr N hT N [] (by simp)]
  exact (le_iSup (fun n => M.reachN (m.1.T ρ) n []) N).trans (hsafe m hm ρ)

/-- **Theorem 5.** If some canonical shield (for the projection to safe actions) is safe, then
there is a safe canonical shield that is saturated: no safe canonical shield allows strictly
more policies. -/
theorem MDP.exists_saturated (ν : ℝ≥0∞)
    (h₀ : ∃ σ₀ : CShield M.projSafe, StrongSafe M σ₀.1 ν) :
    ∃ σ : CShield M.projSafe, StrongSafe M σ.1 ν ∧
      ∀ π, π ∉ σ.1.Allow → ¬ ∃ σ' : CShield M.projSafe, StrongSafe M σ'.1 ν ∧
        σ.1.Allow ∪ {π} ⊆ σ'.1.Allow := by
  let _ := CShield.partialOrder (proj := M.projSafe) M.projSafe_idem
  obtain ⟨σ₀, h₀⟩ := h₀
  obtain ⟨m, -, hmax⟩ := zorn_le_nonempty₀ {σ : CShield M.projSafe | StrongSafe M σ.1 ν}
    (fun c hcs hc y hy => ⟨CShield.sSup' M.projSafe_idem c,
      M.sSup_chain_safe ν c hc ⟨y, hy⟩ fun σ hσ => hcs hσ,
      fun z hz => allow_subset_sSup hz⟩) σ₀ h₀
  refine ⟨m, hmax.1, fun π hπ ⟨σ', hσ', hsub⟩ => hπ ?_⟩
  have hle : m ≤ σ' := fun x hx => hsub (Or.inl hx)
  exact hmax.2 hσ' hle (hsub (Or.inr rfl))

/-- With `V_min(s₀) = 0`, the safe-action shield is a safe canonical shield, so a saturated
shield exists for every threshold. -/
theorem MDP.exists_saturated_of_Vmin_zero (ν : ℝ≥0∞) (h0 : M.Vmin M.s₀ = 0) :
    ∃ σ : CShield M.projSafe, StrongSafe M σ.1 ν ∧
      ∀ π, π ∉ σ.1.Allow → ¬ ∃ σ' : CShield M.projSafe, StrongSafe M σ'.1 ν ∧
        σ.1.Allow ∪ {π} ⊆ σ'.1.Allow :=
  M.exists_saturated ν ⟨⟨fun h d => M.projSafe h d, canonical_proj⟩,
    fun π => (show M.prob _ ≤ 0 from M.safeShield_strongSafe h0 π).trans zero_le⟩

end ProbShields
