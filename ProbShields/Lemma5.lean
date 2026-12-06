/-
Lemma 5: for `0 < δ, ν < 1` the δ-shield of Example 2 satisfies neither (S−) nor (P−).

One-step MDP: from `s0`, action `false` (α) reaches `bad` w.p. `p`, action `true` (β) w.p. `q`;
otherwise `good`. (P−) fails for `p = ν, q = 0` (Fig. 8); (S−) fails for `p = ν`,
`q = min 1 (ν / δ)` (a simplification of Fig. 9).
-/
import ProbShields.Lemma2

open scoped ENNReal

namespace ProbShields

/-- The (multiplicative) δ-shield of Example 2. -/
noncomputable def MDP.deltaShield {S Act : Type*} (M : MDP S Act) [Fintype S] [Fintype Act]
    [DecidablePred (· ∈ M.bad)] (δ : ℝ≥0∞) : Shield S Act := fun h d =>
  open Classical in
  if M.Qmin (M.last (Hist.path h)) d * δ ≤ M.Vmin (M.last (Hist.path h)) then d
  else restrict d (M.ActSafe (M.last (Hist.path h)))

namespace Lemma5

inductive St | s0 | good | bad
  deriving DecidableEq

open St

instance : Fintype St := ⟨{s0, good, bad}, by intro x; cases x <;> simp⟩

lemma sum_St {M : Type*} [AddCommMonoid M] (g : St → M) :
    ∑ s, g s = g s0 + (g good + g bad) := by
  show ∑ s ∈ {s0, good, bad}, g s = _
  simp

/-- `bad` with probability `r`, else `good`. -/
noncomputable def coin (r : ℝ≥0∞) (hr : r ≤ 1) : PMF St :=
  PMF.ofFintype (fun s => if s = bad then r else if s = good then 1 - r else 0) (by
    rw [sum_St]; simpa using tsub_add_cancel_of_le hr)

variable (p q : ℝ≥0∞) (hp : p ≤ 1) (hq : q ≤ 1)

noncomputable def P : St → Bool → PMF St
  | s0, false => coin p hp
  | s0, true => coin q hq
  | good, _ => PMF.pure good
  | bad, _ => PMF.pure bad

noncomputable def M : MDP St Bool := ⟨s0, P p q hp hq, {bad}⟩

variable {p q hp hq}

instance : DecidablePred (· ∈ (M p q hp hq).bad) := fun s =>
  inferInstanceAs (Decidable (s = bad))

@[simp] lemma mem_bad (s : St) : s ∈ (M p q hp hq).bad ↔ s = bad := Iff.rfl

lemma reach_one_step (N : MDP St Bool) [DecidablePred (· ∈ N.bad)] (hN : N.bad = {bad})
    (hP : N.P = P p q hp hq) (h0 : N.s₀ = s0) (ρ : Policy St Bool) :
    N.reach ρ [] = ρ [] false * p + ρ [] true * q := by
  have hgood : ∀ τ, N.last τ = good → N.reach ρ τ = 0 := fun τ h => by
    simp only [MDP.reach]
    exact ENNReal.iSup_eq_zero.2 fun n => N.reachN_absorbing (s := good) (by simp [hN])
      (fun _ => by rw [hP]; rfl) ρ n τ h
  have hbad : ∀ τ, N.last τ = bad → N.reach ρ τ = 1 := fun τ h => by
    rw [N.reach_eq, if_pos (by simp [hN, h])]
  rw [N.reach_eq, if_neg (by simp [hN, h0]), Fintype.sum_bool, hP]
  simp only [MDP.last_nil, h0, P]
  rw [sum_St, sum_St]
  simp [coin, PMF.ofFintype_apply, hgood [(false, good)] rfl, hbad [(false, bad)] rfl,
    hgood [(true, good)] rfl, hbad [(true, bad)] rfl, add_comm]

lemma prob_eq (ρ : Policy St Bool) : (M p q hp hq).prob ρ = ρ [] false * p + ρ [] true * q :=
  reach_one_step _ rfl rfl rfl ρ

/-- Constant deterministic policy. -/
noncomputable def const (b : Bool) : Policy St Bool := fun _ => PMF.pure b

lemma prob_const (b : Bool) : (M p q hp hq).prob (const b) = if b then q else p := by
  cases b <;> simp [prob_eq, const, PMF.pure_apply]

lemma prob_from_s0 (ρ : Policy St Bool) :
    ((M p q hp hq).from s0).prob ρ = ρ [] false * p + ρ [] true * q :=
  reach_one_step _ rfl rfl rfl ρ

lemma Vmin_good : (M p q hp hq).Vmin good = 0 := MDP.Vmin_absorbing _ (by simp) fun _ => rfl
lemma Vmin_bad : (M p q hp hq).Vmin bad = 1 := MDP.Vmin_bad _ (by simp)

lemma sum_coin (r : ℝ≥0∞) (hr : r ≤ 1) :
    ∑ s', coin r hr s' * (M p q hp hq).Vmin s' = r := by
  rw [sum_St]; simp [coin, PMF.ofFintype_apply, Vmin_good, Vmin_bad]

lemma Qmin_pure (b : Bool) :
    (M p q hp hq).Qmin s0 (PMF.pure b) = if b then q else p := by
  classical
  simp only [MDP.Qmin, MDP.Q, PMF.pure_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  cases b
  · exact sum_coin p hp
  · exact sum_coin q hq

/-- **Lemma 5**, (P−) part (Fig. 8): no policy is unsafe, yet the δ-shield alters one. -/
theorem deltaShield_not_weakPermissive (δ ν : ℝ≥0∞) (hδ : 0 < δ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ¬ WeakPermissive (M ν 0 hν1 zero_le) ((M ν 0 hν1 zero_le).deltaShield δ) ν := by
  classical
  intro hWP
  have hV : (M ν 0 hν1 zero_le).Vmin s0 = 0 :=
    le_antisymm ((iInf_le _ (const true)).trans (by simp [prob_from_s0, const])) zero_le
  have hSafe : (M ν 0 hν1 zero_le).ActSafe s0 = {true} := by
    ext b
    simp only [MDP.ActSafe, Set.mem_ofPred_eq, Set.mem_singleton_iff, hV]
    cases b
    · rw [show (M ν 0 hν1 zero_le).P s0 false = coin ν hν1 from rfl, sum_coin]
      simp [hν0.ne']
    · rw [show (M ν 0 hν1 zero_le).P s0 true = coin 0 zero_le from rfl, sum_coin]
      simp
  have hne : ((M ν 0 hν1 zero_le).deltaShield δ).T (const false) [] ≠ const false [] := by
    show (M ν 0 hν1 zero_le).deltaShield δ [] (PMF.pure false) ≠ PMF.pure false
    unfold MDP.deltaShield
    rw [show (M ν 0 hν1 zero_le).last (Hist.path []) = s0 from rfl, Qmin_pure, hV, if_neg]
    · rw [hSafe]
      intro h
      have := DFunLike.congr_fun h false
      unfold restrict at this
      rw [dif_neg (by simp [PMF.support_pure])] at this
      split_ifs at this with hX
      · rw [uniformOn_apply] at this; simp at this
      · exact hX ⟨true, by simp⟩
    · simp only [if_false, nonpos_iff_eq_zero, mul_eq_zero, not_or]
      exact ⟨hν0.ne', hδ.ne'⟩
  obtain ⟨πu, hu, -⟩ := hWP (const false) [] hne
  apply hu
  show (M ν 0 hν1 zero_le).prob πu ≤ ν
  rw [prob_eq, mul_zero, add_zero]
  exact mul_le_of_le_one_left' (PMF.coe_le_one _ _)

/-- **Lemma 5**, (S−) part (cf. Fig. 9): the δ-shield lets an unsafe first choice through. -/
theorem deltaShield_not_weakSafe (δ ν : ℝ≥0∞) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hν0 : 0 < ν)
    (hν1 : ν < 1) :
    ¬ WeakSafe (M ν (min 1 (ν / δ)) hν1.le (min_le_left _ _))
      ((M ν (min 1 (ν / δ)) hν1.le (min_le_left _ _)).deltaShield δ) ν := by
  classical
  set x := min 1 (ν / δ)
  intro hWS
  have hδtop : δ ≠ ⊤ := ne_top_of_lt hδ1
  have hx : ν < x := by
    rcases le_total 1 (ν / δ) with h | h
    · rw [show x = 1 from min_eq_left h]; exact hν1
    · rw [show x = ν / δ from min_eq_right h]
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hδ0.ne') (Or.inl hδtop)]
      calc ν * δ = δ * ν := mul_comm _ _
        _ < 1 * ν := ENNReal.mul_lt_mul_left hν0.ne' (ne_top_of_lt hν1) hδ1
        _ = ν := one_mul ν
  have hxδ : x * δ ≤ ν := by
    calc x * δ ≤ ν / δ * δ := by gcongr; exact min_le_right _ _
      _ = ν := ENNReal.div_mul_cancel hδ0.ne' hδtop
  have hV : (M ν x hν1.le (min_le_left _ _)).Vmin s0 = ν := by
    refine le_antisymm ((iInf_le _ (const false)).trans (by simp [prob_from_s0, const])) ?_
    refine le_iInf fun ρ => ?_
    rw [prob_from_s0]
    calc ν = ρ [] false * ν + ρ [] true * ν := by
          rw [← add_mul, show ρ [] false + ρ [] true = 1 by
            simpa [Fintype.sum_bool, add_comm] using pmf_sum_one (ρ []), one_mul]
      _ ≤ _ := by gcongr
  have hT : ((M ν x hν1.le (min_le_left _ _)).deltaShield δ).T (const true) [] =
      PMF.pure true := by
    show (M ν x hν1.le (min_le_left _ _)).deltaShield δ [] (PMF.pure true) = PMF.pure true
    unfold MDP.deltaShield
    rw [show (M ν x hν1.le (min_le_left _ _)).last (Hist.path []) = s0 from rfl, Qmin_pure, hV,
      if_pos (by simpa using hxδ)]
  obtain ⟨πs, hs, hag⟩ := hWS (const true) []
  have h0 : πs [] = PMF.pure true := (hag [] (List.suffix_refl _)).trans hT
  have hle : (M ν x hν1.le (min_le_left _ _)).prob πs ≤ ν := hs
  rw [prob_eq, h0] at hle
  simp only [PMF.pure_apply, Bool.false_eq_true, ite_false, zero_mul, zero_add, ite_true,
    one_mul] at hle
  exact absurd hle (not_le.2 hx)

end Lemma5

end ProbShields
