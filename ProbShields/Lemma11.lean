/-
Lemma 11: updating the constructed shield along the path (instead of per episode) does not
guarantee safety. On the MDP of Fig. 2 (with `p ≤ ν < 2p`), every shield built along the way is
safe, yet the step-wise transformer `T'` leaves the unsafe policy `{s₁ ↦ β, s₂ ↦ δ}` unchanged.
-/
import ProbShields.Constructed
import ProbShields.Impossibility

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- The history of `T'(π)` along `τ`, together with the shield `σ_t` built so far. -/
noncomputable def MDP.onlineAux (ν : ℝ≥0∞) (σ₀ : CShield M.projSafe) (π : Policy S Act) :
    FinPath S Act → Hist S Act × CShield M.projSafe
  | [] => ([], σ₀)
  | (a, s) :: τ =>
    let r := MDP.onlineAux ν σ₀ π τ
    let σ' := M.safeExt ν r.2 (M.point r.1 (π τ))
    ((σ'.1 r.1 (π τ), a, s) :: r.1, σ')

/-- The step-wise transformer `T'` of Lemma 11: `T'(π)(τ_t) = σ_{t+1}(h_t, d_t)` with
`σ_{t+1} = σ_t ⊕_safe σ_{(h_t, d_t)}`. -/
noncomputable def MDP.onlineT (ν : ℝ≥0∞) (σ₀ : CShield M.projSafe) (π : Policy S Act) :
    Policy S Act := fun τ =>
  let r := M.onlineAux ν σ₀ π τ
  (M.safeExt ν r.2 (M.point r.1 (π τ))).1 r.1 (π τ)

lemma CShield.keep_of_proj {σ : CShield M.projSafe} {x : Hist S Act} {e : PMF Act}
    (he : M.projSafe x e = e) : σ.1 x e = e :=
  (σ.2.mem x e).elim id fun h => h.trans he

/-- All shields built by `T'` are safe (if the start is). -/
lemma MDP.onlineAux_safe {ν : ℝ≥0∞} {σ₀ : CShield M.projSafe} (h₀ : StrongSafe M σ₀.1 ν)
    (π : Policy S Act) : ∀ τ, StrongSafe M (M.onlineAux ν σ₀ π τ).2.1 ν
  | [] => h₀
  | (_, _) :: τ => M.safeExt_safe (MDP.onlineAux_safe h₀ π τ) _

end ProbShields

namespace ProbShields.Fig2

open St

variable {p : ℝ≥0∞} {hp : p + p ≤ 1}

lemma P_mid (t : St) (ht : t = s1 ∨ t = s2) (a : Bool) :
    (M p hp).P t a = PMF.pure (if a then bad else good) := by
  rcases ht with rfl | rfl <;> rfl

lemma sum_pure (x : St) (V : St → ℝ≥0∞) : ∑ s', (PMF.pure x : PMF St) s' * V s' = V x := by
  classical
  simp [PMF.pure_apply]

lemma Vmin_good : (M p hp).Vmin good = 0 :=
  MDP.Vmin_absorbing _ (by simp) fun _ => rfl

lemma Vmin_mid (t : St) (ht : t = s1 ∨ t = s2) : (M p hp).Vmin t = 0 := by
  have hnb : t ∉ (M p hp).bad := by rcases ht with rfl | rfl <;> simp
  refine le_antisymm ?_ zero_le
  rw [(M p hp).Vmin_bellman hnb]
  refine (iInf_le _ false).trans (le_of_eq ?_)
  rw [P_mid t ht, sum_pure]; simpa using Vmin_good

lemma true_not_safe (t : St) (ht : t = s1 ∨ t = s2) : true ∉ (M p hp).ActSafe t := by
  intro h
  have h' : ∑ s', (M p hp).P t true s' * (M p hp).Vmin s' = (M p hp).Vmin t := h
  rw [P_mid t ht, sum_pure, Vmin_mid t ht] at h'
  simp [(M p hp).Vmin_bad (s := bad) (by simp)] at h'

lemma false_safe_s0 : false ∈ (M p hp).ActSafe s0 := by
  show ∑ s', (M p hp).P s0 false s' * (M p hp).Vmin s' = (M p hp).Vmin s0
  rw [(M p hp).Vmin_bellman (s := s0) (by simp)]
  simp

/-- Shields whose kept choices at histories ending in `t` are safe-action projections. -/
def Good (t : St) (σ : CShield (M p hp).projSafe) : Prop :=
  ∀ x e, (M p hp).last (Hist.path x) = t → σ.1 x e = e → (M p hp).projSafe x e = e

lemma good_safeC (t : St) : Good t (M p hp).safeC := fun _ _ _ h => h

lemma good_point (t : St) (ht0 : t ≠ s0) (h : Hist St Bool) (d : PMF Bool) (hl : h.length ≤ 1)
    (ht : (M p hp).last (Hist.path h) ≠ t) : Good t ((M p hp).point h d) := by
  intro x e hx k
  change (M p hp).pointShield h d x e = e at k
  unfold MDP.pointShield at k
  split_ifs at k with hon
  · exfalso
    rcases hon with ⟨rfl, -⟩ | ⟨a, s, hsuf⟩
    · exact ht hx
    · have := hsuf.length_le
      simp only [List.length_cons] at this
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx0
      exact ht0 hx.symm
  · exact k

lemma good_join (t : St) {σ σ' : CShield (M p hp).projSafe} (h₁ : Good t σ) (h₂ : Good t σ') :
    Good t ((M p hp).join σ σ') := by
  intro x e hx k
  change sSupShield _ x e = e at k
  unfold sSupShield at k
  split_ifs at k with hex
  · obtain ⟨τ, hτ, kτ⟩ := hex
    rcases hτ with rfl | rfl
    · exact h₁ x e hx kτ
    · exact h₂ x e hx kτ
  · exact k

lemma good_safeExt (t : St) (ν : ℝ≥0∞) {σ σ' : CShield (M p hp).projSafe} (h₁ : Good t σ)
    (h₂ : Good t σ') : Good t ((M p hp).safeExt ν σ σ') := by
  unfold MDP.safeExt; split_ifs
  · exact good_join t h₁ h₂
  · exact h₁

/-- Allowed policies of a `Good t` shield never play `true` at `t` after one step. -/
lemma good_zero (t : St) (ht : t = s1 ∨ t = s2) {σ : CShield (M p hp).projSafe}
    (hσ : Good t σ) {ρ : Policy St Bool} (hρ : ρ ∈ σ.1.Allow) (a : Bool) :
    ρ [(a, t)] true = 0 := by
  have k := (Shield.mem_allow_iff _).1 hρ [(a, t)]
  have e := hσ _ _ (by simp) k
  have hnb : (M p hp).last (Hist.path (histOf ρ [(a, t)])) ∉ (M p hp).bad := by
    rcases ht with rfl | rfl <;> simp
  have hs := (M p hp).support_of_proj e hnb
  simp only [path_histOf, last_cons] at hs
  by_contra h0
  exact true_not_safe t ht (hs ((PMF.mem_support_iff _ _).2 h0))

lemma good_safe (t : St) (ht : t = s1 ∨ t = s2) (ν : ℝ≥0∞) (hν : p ≤ ν)
    {σ : CShield (M p hp).projSafe} (hσ : Good t σ) : StrongSafe (M p hp) σ.1 ν := by
  rw [(M p hp).strongSafe_iff_allow ν σ.2]
  intro ρ hρ
  show (M p hp).prob ρ ≤ ν
  rw [prob_eq_val]
  have hz := good_zero t ht hσ hρ
  calc val p ρ ≤ ∑ a, ρ [] a * p := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_right ?_ _
        rcases ht with rfl | rfl
        · rw [hz a, mul_zero, zero_add]
          exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
        · rw [hz a, mul_zero, add_zero]
          exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
    _ = p := by rw [← Finset.sum_mul, pmf_sum_one, one_mul]
    _ ≤ ν := hν

/-- `T'` at the root keeps `false` (it is a safe action). -/
lemma onlineT_root (ν : ℝ≥0∞) :
    (M p hp).onlineT ν (M p hp).safeC (ml true true) [] = PMF.pure false := by
  apply CShield.keep_of_proj
  show restrict (PMF.pure false) ((M p hp).ActSafe s0) = PMF.pure false
  exact restrict_of_support (by simpa [PMF.support_pure] using false_safe_s0)

lemma onlineT_mid (ν : ℝ≥0∞) (hν : p ≤ ν) (t : St) (ht : t = s1 ∨ t = s2) (a : Bool) :
    (M p hp).onlineT ν (M p hp).safeC (ml true true) [(a, t)] = PMF.pure true := by
  classical
  set σ₁ := (M p hp).safeExt ν (M p hp).safeC ((M p hp).point [] (PMF.pure false))
  have hr : (M p hp).onlineAux ν (M p hp).safeC (ml true true) [(a, t)] =
      ([(PMF.pure false, a, t)], σ₁) := by
    show ((σ₁.1 [] (ml true true []), a, t) :: [], σ₁) = _
    have : σ₁.1 [] (ml true true []) = PMF.pure false := onlineT_root ν
    rw [this]
  have hml : ml true true [(a, t)] = PMF.pure true := by
    rcases ht with rfl | rfl <;> rfl
  -- the other middle state
  obtain ⟨u, hu, hut⟩ : ∃ u, (u = s1 ∨ u = s2) ∧ u ≠ t := by
    rcases ht with rfl | rfl
    · exact ⟨s2, Or.inr rfl, by decide⟩
    · exact ⟨s1, Or.inl rfl, by decide⟩
  have hu0 : u ≠ s0 := by rcases hu with rfl | rfl <;> decide
  have g₁ : Good u σ₁ := good_safeExt u ν (good_safeC u)
    (good_point u hu0 [] _ (by simp) (by exact hu0.symm))
  have g₂ : Good u ((M p hp).point [(PMF.pure false, a, t)] (PMF.pure true)) :=
    good_point u hu0 _ _ (by simp) (by exact hut.symm)
  have hsafe := good_safe u hu ν hν (good_join u g₁ g₂)
  show ((M p hp).safeExt ν (((M p hp).onlineAux ν (M p hp).safeC (ml true true) [(a, t)])).2
      ((M p hp).point ((M p hp).onlineAux ν (M p hp).safeC (ml true true) [(a, t)]).1
        (ml true true [(a, t)]))).1
      ((M p hp).onlineAux ν (M p hp).safeC (ml true true) [(a, t)]).1
      (ml true true [(a, t)]) = _
  rw [hr, hml]
  simp only
  unfold MDP.safeExt
  rw [if_pos hsafe]
  exact (M p hp).keep_mono ((M p hp).allow_join_right _ _) ((M p hp).point_keeps _ _)

/-- **Lemma 11.** Every shield built by the step-wise transformer is safe, but `T'` maps the
unsafe policy `π = {s₁ ↦ β, s₂ ↦ δ}` to a policy reaching `bad` with probability `2p > ν`. -/
theorem onlineT_unsafe (ν : ℝ≥0∞) (h1 : p ≤ ν) (h2 : ν < p + p) :
    (∀ τ, StrongSafe (M p hp) ((M p hp).onlineAux ν (M p hp).safeC (ml true true) τ).2.1 ν) ∧
    (M p hp).prob ((M p hp).onlineT ν (M p hp).safeC (ml true true)) = p + p ∧
    (M p hp).onlineT ν (M p hp).safeC (ml true true) ∉ (M p hp).Safe ν := by
  have hv : (M p hp).prob ((M p hp).onlineT ν (M p hp).safeC (ml true true)) = p + p := by
    rw [prob_eq_val, val, Fintype.sum_bool, onlineT_root]
    simp [PMF.pure_apply, onlineT_mid ν h1 s1 (Or.inl rfl), onlineT_mid ν h1 s2 (Or.inr rfl)]
  refine ⟨(M p hp).onlineAux_safe ((M p hp).safeShield_strongSafe' ν ?_) _, hv, ?_⟩
  · exact (iInf_le _ (ml false false)).trans (by
      show (M p hp).prob _ ≤ ν
      rw [prob_eq_val, val_ml]; simp)
  · intro h
    have : (M p hp).prob _ ≤ ν := h
    rw [hv] at this
    exact absurd (this.trans_lt h2) (lt_irrefl _)

end ProbShields.Fig2
