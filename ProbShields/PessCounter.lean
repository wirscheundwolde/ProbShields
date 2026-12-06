/-
Theorem 4 claims the pessimistic shield satisfies (P−). This fails: the shield evaluates the
incurred safety on the history of `T(π)`, which differs from `π`'s history once the shield has
overridden an earlier choice.

MDP (ν = 1/2):
* `s0`: action `e` → `s3`; every other action → `s1`.
* `s1`: action `w` → `bad`; every other action → `good`.
* `s3`: every action → `bad` w.p. 1/4, `good` w.p. 3/4.
Policy `π`: at `s0` play `a`/`e` with prob. 1/2 each; after `s0 a s1` play `z`/`w` with prob.
1/4 / 3/4. The shield blocks at `s0` (projecting to `a`) and then blocks at `s0 a s1`, yet every
policy agreeing with `π` on `s0` and `s0 a s1` reaches `bad` with probability exactly 1/2.
-/
import ProbShields.Pess

open scoped ENNReal

namespace ProbShields.PessCounter

inductive St | s0 | s1 | s3 | good | bad
  deriving DecidableEq

inductive A | a | e | z | w
  deriving DecidableEq

open St A

instance : Fintype St := ⟨{s0, s1, s3, good, bad}, by intro x; cases x <;> simp⟩
instance : Fintype A := ⟨{a, e, z, w}, by intro x; cases x <;> simp⟩
instance : Nonempty A := ⟨a⟩

lemma sum_St {M : Type*} [AddCommMonoid M] (g : St → M) :
    ∑ s, g s = g s0 + (g s1 + (g s3 + (g good + g bad))) := by
  show ∑ s ∈ {s0, s1, s3, good, bad}, g s = _
  simp

lemma sum_A {M : Type*} [AddCommMonoid M] (g : A → M) :
    ∑ x, g x = g a + (g e + (g z + g w)) := by
  show ∑ x ∈ {a, e, z, w}, g x = _
  simp

/-- `bad` w.p. 1/4, `good` w.p. 3/4. -/
noncomputable def coin : PMF St :=
  PMF.ofFintype (fun s => if s = bad then 4⁻¹ else if s = good then 1 - 4⁻¹ else 0) (by
    rw [sum_St]; simp [tsub_add_cancel_of_le (show (4⁻¹ : ℝ≥0∞) ≤ 1 by norm_num)])

noncomputable def P : St → A → PMF St
  | s0, x => PMF.pure (if x = e then s3 else s1)
  | s1, x => PMF.pure (if x = w then bad else good)
  | s3, _ => coin
  | good, _ => PMF.pure good
  | bad, _ => PMF.pure bad

noncomputable def M : MDP St A := ⟨s0, P, {bad}⟩

instance : DecidablePred (· ∈ M.bad) := fun s => inferInstanceAs (Decidable (s = bad))

@[simp] lemma mem_bad (s : St) : s ∈ M.bad ↔ s = bad := Iff.rfl

/-- `π(s0)`. -/
noncomputable def d0 : PMF A :=
  PMF.ofFintype (fun x => if x = a ∨ x = e then 2⁻¹ else 0) (by
    rw [sum_A]; simp [ENNReal.inv_two_add_inv_two])

/-- `π(s0 a s1)`. -/
noncomputable def d1 : PMF A :=
  PMF.ofFintype (fun x => if x = z then 4⁻¹ else if x = w then 1 - 4⁻¹ else 0) (by
    rw [sum_A]; simp [add_tsub_cancel_of_le (show (4⁻¹ : ℝ≥0∞) ≤ 1 by norm_num)])

noncomputable def π : Policy St A := fun τ =>
  if τ = [] then d0 else if τ = [(a, s1)] then d1 else PMF.pure z

/-! ### Reachability in this MDP, for `M` and its restarts `M.from s` -/

section Reach
variable (N : MDP St A) [DecidablePred (· ∈ N.bad)] (hN : N.bad = {bad}) (hP : N.P = P)
include hN hP

lemma reach_bad' (ρ : Policy St A) (τ : FinPath St A) (h : N.last τ = bad) : N.reach ρ τ = 1 := by
  rw [N.reach_eq, if_pos (by simp [hN, h])]

lemma reach_good' (ρ : Policy St A) (τ : FinPath St A) (h : N.last τ = good) :
    N.reach ρ τ = 0 := by
  simp only [MDP.reach]
  exact ENNReal.iSup_eq_zero.2 fun n => N.reachN_absorbing (s := good) (by simp [hN])
    (fun _ => by rw [hP]; rfl) ρ n τ h

lemma reach_s1' (ρ : Policy St A) (τ : FinPath St A) (h : N.last τ = s1) :
    N.reach ρ τ = ρ τ w := by
  classical
  rw [N.reach_eq, if_neg (by simp [hN, h]), hP, h]
  have : ∀ x, ∑ s', P s1 x s' * N.reach ρ ((x, s') :: τ) = if x = w then 1 else 0 := by
    intro x
    simp only [P, PMF.pure_apply]
    by_cases hx : x = w
    · simp [hx, reach_bad' N hN hP ρ ((w, bad) :: τ) rfl]
    · simp [hx, reach_good' N hN hP ρ ((x, good) :: τ) rfl]
  simp [this]

lemma reach_s3' (ρ : Policy St A) (τ : FinPath St A) (h : N.last τ = s3) :
    N.reach ρ τ = 4⁻¹ := by
  rw [N.reach_eq, if_neg (by simp [hN, h]), hP, h]
  have : ∀ x, ∑ s', P s3 x s' * N.reach ρ ((x, s') :: τ) = 4⁻¹ := by
    intro x
    rw [sum_St]
    simp [P, coin, PMF.ofFintype_apply, reach_bad' N hN hP ρ ((x, bad) :: τ) rfl,
      reach_good' N hN hP ρ ((x, good) :: τ) rfl]
  simp [this, ← Finset.sum_mul, pmf_sum_one]

lemma reach_s0' (ρ : Policy St A) (h : N.last [] = s0) :
    N.reach ρ [] = ∑ x, ρ [] x * (if x = e then 4⁻¹ else ρ [(x, s1)] w) := by
  classical
  rw [N.reach_eq, if_neg (by simp [hN, h]), hP, h]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp only [P, PMF.pure_apply]
  by_cases hx : x = e
  · simp [hx, reach_s3' N hN hP ρ [(e, s3)] rfl]
  · simp [hx, reach_s1' N hN hP ρ [(x, s1)] rfl]

end Reach

/-! ### Values -/

/-- Constant deterministic policy. -/
noncomputable def const (x : A) : Policy St A := fun _ => PMF.pure x

lemma prob_from (s : St) (ρ : Policy St A) : (M.from s).prob ρ = (M.from s).reach ρ [] := rfl

lemma Vmin_s3 : M.Vmin s3 = 4⁻¹ := by
  simp [MDP.Vmin, prob_from, reach_s3' (M.from s3) rfl rfl _ [] rfl]

lemma Vmax_s3 : M.Vmax s3 = 4⁻¹ := by
  simp [MDP.Vmax, prob_from, reach_s3' (M.from s3) rfl rfl _ [] rfl]

lemma Vmin_s1 : M.Vmin s1 = 0 := by
  refine le_antisymm ((iInf_le _ (const z)).trans (le_of_eq ?_)) zero_le
  rw [prob_from, reach_s1' (M.from s1) rfl rfl _ [] rfl]; simp [const, PMF.pure_apply]

lemma Vmax_s1 : M.Vmax s1 = 1 := by
  refine le_antisymm (M.Vmax_le_one _) ((le_of_eq ?_).trans (le_iSup _ (const w)))
  rw [prob_from, reach_s1' (M.from s1) rfl rfl _ [] rfl]; simp [const]

lemma Vmin_s0 : M.Vmin s0 = 0 := by
  refine le_antisymm ((iInf_le _ (const z)).trans (le_of_eq ?_)) zero_le
  rw [prob_from, reach_s0' (M.from s0) rfl rfl _ rfl]
  rw [sum_A]; simp [const, PMF.pure_apply]

lemma Vmax_s0 : M.Vmax s0 = 1 := by
  refine le_antisymm (M.Vmax_le_one _) ((le_of_eq ?_).trans (le_iSup _ (const w)))
  rw [prob_from, reach_s0' (M.from s0) rfl rfl _ rfl]
  rw [sum_A]; simp [const, PMF.pure_apply]

lemma Vmin_good : M.Vmin good = 0 := M.Vmin_absorbing (by simp) fun _ => rfl
lemma Vmin_bad : M.Vmin bad = 1 := M.Vmin_bad (by simp)
lemma Vmax_good : M.Vmax good = 0 := by
  simp [MDP.Vmax, M.prob_absorbing (s := good) (by simp) fun _ => rfl]
lemma Vmax_bad : M.Vmax bad = 1 := M.Vmax_bad (by simp)

lemma actSafe_s0 : M.ActSafe s0 = {x | x ≠ e} := by
  ext x
  simp only [MDP.ActSafe, Set.mem_ofPred_eq, show M.P s0 x = P s0 x from rfl, P, Vmin_s0]
  by_cases hx : x = e <;> simp [hx, PMF.pure_apply, Vmin_s3, Vmin_s1]

lemma actSafe_s1 : M.ActSafe s1 = {x | x ≠ w} := by
  ext x
  simp only [MDP.ActSafe, Set.mem_ofPred_eq, show M.P s1 x = P s1 x from rfl, P, Vmin_s1]
  by_cases hx : x = w <;> simp [hx, PMF.pure_apply, Vmin_bad, Vmin_good]

/-- **Theorem 4, (P−) for the pessimistic shield, fails.** -/
theorem pessShield_not_weakPermissive : ¬ WeakPermissive M (M.pessShield 2⁻¹) 2⁻¹ := by
  classical
  intro hWP
  -- a PMF supported on a single point is the Dirac distribution
  have pure_of_support : ∀ (p : PMF A) (x : A), (∀ y, y ≠ x → p y = 0) → p = PMF.pure x := by
    intro p x hp
    ext y
    by_cases hy : y = x
    · subst hy
      have := pmf_sum_one p
      rw [Finset.sum_eq_single y (fun b _ hb => hp b hb) (by simp)] at this
      simp [this]
    · simp [hp y hy, PMF.pure_apply, hy]
  -- the restriction of `d` to `X` is supported on `X ∩ supp d`
  have restrict_eq : ∀ (d : PMF A) (X : Set A) (x : A), x ∈ X → d x ≠ 0 →
      (∀ y, y ≠ x → y ∈ X → d y = 0) → restrict d X = PMF.pure x := by
    intro d X x hxX hx hy
    have hex : ∃ b ∈ X, b ∈ d.support := ⟨x, hxX, (PMF.mem_support_iff _ _).2 hx⟩
    unfold restrict
    rw [dif_pos hex]
    refine pure_of_support _ x fun y hyx => ?_
    by_cases hyX : y ∈ X <;> simp [PMF.filter_apply, hyX, hy y hyx]
  have d0_apply : ∀ x, d0 x = if x = a ∨ x = e then 2⁻¹ else 0 := fun x => by
    simp [d0, PMF.ofFintype_apply]
  have d1_apply : ∀ x, d1 x = if x = z then 4⁻¹ else if x = w then 1 - 4⁻¹ else 0 := fun x => by
    simp [d1, PMF.ofFintype_apply]
  have h34 : (1 : ℝ≥0∞) - 4⁻¹ ≠ 0 := by
    rw [ne_eq, tsub_eq_zero_iff_le, not_le]; norm_num
  -- the shield's first decision: block and project to `a`
  have hT0 : (M.pessShield 2⁻¹).T π [] = PMF.pure a := by
    show M.pessShield 2⁻¹ [] d0 = PMF.pure a
    unfold MDP.pessShield
    rw [show M.last (Hist.path ([] : Hist St A)) = s0 from rfl]
    rw [if_neg]
    · refine restrict_eq _ _ a (by simp [actSafe_s0]) (by simp [d0_apply]) fun y hy hyX => ?_
      have : y ≠ e := by simpa [actSafe_s0] using hyX
      simp [d0_apply, hy, this]
    · simp only [MDP.isafety, MDP.Qmax, MDP.Q, show M.s₀ = s0 from rfl, Vmax_s0,
        ENNReal.one_sub_inv_two]
      rw [sum_A]
      simp only [d0_apply, show ∀ x, M.P s0 x = P s0 x from fun _ => rfl, P, PMF.pure_apply]
      rw [sum_St, sum_St, sum_St, sum_St]
      simp [Vmax_s1, Vmax_s3]
      have hc : (2⁻¹ : ℝ≥0∞) + 2⁻¹ * 4⁻¹ ≤ 1 := by
        calc (2⁻¹ : ℝ≥0∞) + 2⁻¹ * 4⁻¹ ≤ 2⁻¹ + 2⁻¹ := by
              gcongr; exact mul_le_of_le_one_right' (by norm_num)
          _ = 1 := ENNReal.inv_two_add_inv_two
      refine ENNReal.sub_lt_of_lt_add hc ?_
      rw [← add_assoc, ENNReal.inv_two_add_inv_two]
      exact ENNReal.lt_add_right ENNReal.one_ne_top (by simp)
  -- the shield's second decision: block and project to `z`
  have hT1 : (M.pessShield 2⁻¹).T π [(a, s1)] = PMF.pure z := by
    show M.pessShield 2⁻¹ ((M.pessShield 2⁻¹).hist π [(a, s1)]) (π [(a, s1)]) = PMF.pure z
    have hh : (M.pessShield 2⁻¹).hist π [(a, s1)] = [(PMF.pure a, a, s1)] := by
      show [((M.pessShield 2⁻¹).T π [], a, s1)] = _
      rw [hT0]
    rw [hh, show π [(a, s1)] = d1 by simp [π]]
    unfold MDP.pessShield
    rw [show M.last (Hist.path [(PMF.pure a, a, s1)]) = s1 from rfl]
    rw [if_neg]
    · refine restrict_eq _ _ z (by simp [actSafe_s1]) (by simp [d1_apply]) fun y hy hyX => ?_
      have : y ≠ w := by simpa [actSafe_s1] using hyX
      simp [d1_apply, hy, this]
    · have hQ0 : M.Qmax s0 (PMF.pure a) = 1 := by
        simp only [MDP.Qmax, MDP.Q, PMF.pure_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [sum_St]
        simp [show M.P s0 a = P s0 a from rfl, P, PMF.pure_apply, Vmax_s1]
      have hQ1 : M.Qmax s1 d1 = 1 - 4⁻¹ := by
        simp only [MDP.Qmax, MDP.Q]
        rw [sum_A]
        simp only [show ∀ x, M.P s1 x = P s1 x from fun _ => rfl, P, PMF.pure_apply]
        rw [sum_St, sum_St, sum_St, sum_St]
        simp [d1_apply, Vmax_good, Vmax_bad]
      have hPr : M.histPr [(PMF.pure a, a, s1)] = 1 := by
        simp [MDP.histPr, show M.P (M.last (Hist.path ([] : Hist St A))) a = P s0 a from rfl, P,
          PMF.pure_apply]
      simp only [MDP.isafety, show M.s₀ = s0 from rfl, Vmax_s0, hQ0, hQ1, hPr, Vmax_s1,
        tsub_self, zero_add, one_mul, ENNReal.one_sub_inv_two]
      rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top (by norm_num)]
      rw [not_le]
      exact ENNReal.inv_lt_inv.2 (by norm_num)
  have hne : (M.pessShield 2⁻¹).T π [(a, s1)] ≠ π [(a, s1)] := by
    rw [hT1]
    intro h
    have := DFunLike.congr_fun h w
    simp [π, d1_apply, PMF.pure_apply, h34.symm] at this
  obtain ⟨πu, hu, hag⟩ := hWP π [(a, s1)] hne
  apply hu
  show M.prob πu ≤ 2⁻¹
  have h0 : πu [] = d0 := by rw [hag [] (by simp)]; simp [π]
  have h1 : πu [(a, s1)] = d1 := by rw [hag _ (List.suffix_refl _)]; simp [π]
  show M.reach πu [] ≤ 2⁻¹
  rw [reach_s0' M rfl rfl πu rfl, sum_A, h0, h1]
  simp [d0_apply, d1_apply]
  rw [← mul_add, tsub_add_cancel_of_le (by norm_num), mul_one,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

end ProbShields.PessCounter
