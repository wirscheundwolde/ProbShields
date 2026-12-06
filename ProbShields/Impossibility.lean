/-
Theorem 3: no shield satisfies both (S+) and (P+) — proved on the MDP of Fig. 2,
for safety thresholds `1/2 ≤ ν < 1`.

Encoding of Fig. 2: from `s₀` every action moves to `s₁` or `s₂` with probability `1/2`.
In `s₁` and `s₂` the action `true` (β resp. δ) leads to the bad state and `false`
(α resp. γ) to a good sink.
-/
import ProbShields.Basic

open scoped ENNReal

namespace ProbShields.Fig2

inductive St | s0 | s1 | s2 | good | bad
  deriving DecidableEq

open St

instance : Fintype St :=
  ⟨{s0, s1, s2, good, bad}, by intro x; cases x <;> simp⟩

lemma sum_St {M : Type*} [AddCommMonoid M] (g : St → M) :
    ∑ s, g s = g s0 + (g s1 + (g s2 + (g good + g bad))) := by
  show ∑ s ∈ {s0, s1, s2, good, bad}, g s = _
  simp

variable (p : ℝ≥0∞) (hp : p + p ≤ 1)

/-- The coin flip at `s₀`: `s₁` and `s₂` with probability `p` each, else a good sink. -/
noncomputable def coin : PMF St :=
  PMF.ofFintype (fun s => if s = s1 ∨ s = s2 then p else if s = good then 1 - (p + p) else 0)
    (by rw [sum_St]; simp [← add_assoc, add_tsub_cancel_of_le hp])

noncomputable def P : St → Bool → PMF St
  | s0, _ => coin p hp
  | s1, a => PMF.pure (if a then bad else good)
  | s2, a => PMF.pure (if a then bad else good)
  | good, _ => PMF.pure good
  | bad, _ => PMF.pure bad

noncomputable def M : MDP St Bool := ⟨s0, P p hp, {bad}⟩

variable {p hp}

instance : DecidablePred (· ∈ (M p hp).bad) := fun s => inferInstanceAs (Decidable (s = bad))

@[simp] lemma mem_bad (s : St) : s ∈ (M p hp).bad ↔ s = bad := Iff.rfl
@[simp] lemma M_s₀ : (M p hp).s₀ = s0 := rfl
@[simp] lemma last_nil : (M p hp).last [] = s0 := rfl
@[simp] lemma last_cons (x : Bool × St) (τ : FinPath St Bool) : (M p hp).last (x :: τ) = x.2 := rfl
@[simp] lemma P_s0 (a : Bool) : (M p hp).P s0 a = coin p hp := rfl

lemma reachN_bad (π : Policy St Bool) (n : ℕ) (τ : FinPath St Bool) :
    (M p hp).reachN π n ((false, bad) :: τ) = 1 ∧ (M p hp).reachN π n ((true, bad) :: τ) = 1 := by
  constructor <;> (unfold MDP.reachN; simp [MDP.last])

lemma reachN_good (π : Policy St Bool) (n : ℕ) :
    ∀ τ : FinPath St Bool, (M p hp).last τ = good → (M p hp).reachN π n τ = 0 := by
  induction n with
  | zero => intro τ hτ; unfold MDP.reachN; simp [hτ]
  | succ n ih =>
    intro τ hτ
    unfold MDP.reachN
    simp only [hτ, mem_bad, reduceCtorEq, ite_false]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : (M p hp).P good a = PMF.pure good := rfl
    simp [this, PMF.pure_apply, ih ((a, good) :: τ) rfl]

/-- After choosing `b` in `s₁` or `s₂`, the probability of reaching `bad` is `[b]`. -/
lemma reachN_mid (π : Policy St Bool) (n : ℕ) (τ : FinPath St Bool)
    (hτ : (M p hp).last τ = s1 ∨ (M p hp).last τ = s2) :
    (M p hp).reachN π (n + 1) τ = π τ true := by
  unfold MDP.reachN
  have hP : ∀ b, (M p hp).P ((M p hp).last τ) b = PMF.pure (if b then bad else good) := by
    rcases hτ with h | h <;> intro b <;> rw [h] <;> rfl
  have hnb : (M p hp).last τ ∉ (M p hp).bad := by rcases hτ with h | h <;> simp [h]
  simp only [hnb, ite_false, hP, Fintype.sum_bool, ite_true, Bool.false_eq_true]
  simp [PMF.pure_apply, (reachN_bad π n τ).2, reachN_good π n ((false, good) :: τ) rfl]

/-- The value of an arbitrary policy on Fig. 2. -/
noncomputable def val (p : ℝ≥0∞) (π : Policy St Bool) : ℝ≥0∞ :=
  ∑ a, π [] a * (p * π [(a, s1)] true + p * π [(a, s2)] true)

lemma reachN_root (π : Policy St Bool) (n : ℕ) : (M p hp).reachN π (n + 2) [] = val p π := by
  unfold MDP.reachN
  have hc : ∀ a, (M p hp).P ((M p hp).last []) a = coin p hp := fun _ => rfl
  simp only [show (M p hp).last ([] : FinPath St Bool) = s0 from rfl, mem_bad, reduceCtorEq,
    ite_false, val]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [show (M p hp).P s0 a = coin p hp from rfl, sum_St]
  simp [coin, PMF.ofFintype_apply, reachN_mid π n [(a, s1)] (Or.inl rfl),
    reachN_mid π n [(a, s2)] (Or.inr rfl), reachN_good π (n + 1) [(a, good)] rfl]

lemma prob_eq_val (π : Policy St Bool) : (M p hp).prob π = val p π := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    match n with
    | 0 => unfold MDP.reachN; simp
    | 1 =>
      unfold MDP.reachN; simp only [last_nil, mem_bad, reduceCtorEq, ite_false]
      refine le_of_eq_of_le (Finset.sum_eq_zero fun a _ => ?_) zero_le
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
      unfold MDP.reachN; cases s <;> simp [coin, PMF.ofFintype_apply]
    | n + 2 => rw [reachN_root]
  · rw [← reachN_root π 0]; exact le_iSup (fun n => (M p hp).reachN π n []) 2

/-- Memoryless deterministic policy choosing `u₁` in `s₁`, `u₂` in `s₂`, `false` elsewhere. -/
noncomputable def ml (u₁ u₂ : Bool) : Policy St Bool := fun τ =>
  PMF.pure (match τ with
    | [] => false
    | (_, s) :: _ => match s with | s1 => u₁ | s2 => u₂ | _ => false)

lemma val_ml (u₁ u₂ : Bool) :
    val p (ml u₁ u₂) = (if u₁ then p else 0) + (if u₂ then p else 0) := by
  cases u₁ <;> cases u₂ <;> simp [val, ml, PMF.pure_apply]

lemma ml_safe (ν : ℝ≥0∞) (hν : p ≤ ν) (u : Bool) :
    ml u (!u) ∈ (M p hp).Safe ν := by
  show (M p hp).prob _ ≤ ν
  rw [prob_eq_val, val_ml]; cases u <;> simpa

lemma suffix_singleton {x : Bool × St} {τ' : FinPath St Bool} (h : τ' <:+ [x]) :
    τ' = [] ∨ τ' = [x] := by
  rcases List.suffix_cons_iff.1 h with h | h
  · exact Or.inr h
  · exact Or.inl (List.suffix_nil.1 h)

/-- **Theorem 3** (for `1/2 ≤ ν < 1`): no shield is both strongly safe and strongly
permissive on the MDP of Fig. 2.

Compared to the paper, no case split is needed: (P+) forces `T(π)` to agree with the
unsafe policy `π = {s₁ ↦ β, s₂ ↦ δ}` at `s₀`, `s₀εs₁` and `s₀εs₂`, so `T(π)` is unsafe. -/
theorem no_safe_permissive_shield' (ν : ℝ≥0∞) (h1 : p ≤ ν) (h2 : ν < p + p) :
    ¬ ∃ σ : Shield St Bool, StrongSafe (M p hp) σ ν ∧ StrongPermissive (M p hp) σ ν := by
  rintro ⟨σ, hS, hP⟩
  have key : ∀ (u : Bool) (τ : FinPath St Bool),
      (∀ τ', τ' <:+ τ → ml true true τ' = ml u (!u) τ') →
      σ.T (ml true true) τ = ml u (!u) τ := by
    intro u τ h
    rw [σ.T_congr h]
    exact congrFun (hP (ml_safe ν h1 u)) τ
  have agree : ∀ (u : Bool) (s : St), (s = s1 → u = true) → (s = s2 → u = false) →
      ∀ τ', τ' <:+ [(false, s)] → ml true true τ' = ml u (!u) τ' := by
    intro u s hs1 hs2 τ' hτ'
    rcases suffix_singleton hτ' with rfl | rfl
    · rfl
    · cases s <;> simp_all [ml, MDP.last]
  have h0 : σ.T (ml true true) [] = PMF.pure false :=
    key true [] (fun τ' h => by rw [List.suffix_nil.1 h]; rfl)
  have hs1 : σ.T (ml true true) [(false, s1)] = PMF.pure true :=
    key true _ (agree true s1 (fun _ => rfl) (by simp))
  have hs2 : σ.T (ml true true) [(false, s2)] = PMF.pure true :=
    key false _ (agree false s2 (by simp) (fun _ => rfl))
  have hv : (M p hp).prob (σ.T (ml true true)) = p + p := by
    rw [prob_eq_val, val, Fintype.sum_bool, h0]
    simp [PMF.pure_apply, hs1, hs2]
  have := hS (ml true true)
  simp only [MDP.Safe, Set.mem_ofPred_eq, hv] at this
  exact absurd (this.trans_lt h2) (lt_irrefl _)

/-- **Theorem 3.** For every safety threshold `0 < ν < 1` there is an (acyclic, 5-state) MDP on
which no shield satisfies both (S+) and (P+). We take `p = min ν (1/2)`. -/
theorem no_safe_permissive_shield (ν : ℝ≥0∞) (h0 : 0 < ν) (h1 : ν < 1) :
    ∃ (hp : min ν 2⁻¹ + min ν 2⁻¹ ≤ 1),
      ¬ ∃ σ : Shield St Bool, StrongSafe (M _ hp) σ ν ∧ StrongPermissive (M _ hp) σ ν := by
  have hp : min ν 2⁻¹ + min ν 2⁻¹ ≤ 1 :=
    (add_le_add (min_le_right _ _) (min_le_right _ _)).trans ENNReal.inv_two_add_inv_two.le
  refine ⟨hp, no_safe_permissive_shield' (p := min ν 2⁻¹) (hp := hp) ν (min_le_left _ _) ?_⟩
  rcases le_total ν 2⁻¹ with h | h
  · rw [min_eq_left h]
    exact ENNReal.lt_add_right h1.ne_top h0.ne'
  · rw [min_eq_right h, ENNReal.inv_two_add_inv_two]; exact h1

end ProbShields.Fig2
