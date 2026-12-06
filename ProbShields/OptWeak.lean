/-
Theorem 4, optimistic shield, (S−).
-/
import ProbShields.Pess

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- A memoryless policy playing a safe action wherever one exists. -/
noncomputable def MDP.πmin : Policy S Act := fun τ =>
  open Classical in
  if h : (M.ActSafe (M.last τ)).Nonempty then PMF.pure h.some
  else PMF.pure (Classical.arbitrary Act)

lemma MDP.Qmin_of_safe {s : S} {d : PMF Act} (hd : d.support ⊆ M.ActSafe s) :
    M.Qmin s d = M.Vmin s := by
  calc M.Qmin s d = ∑ a, d a * M.Vmin s := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : d a = 0
        · simp [ha]
        · congr 1; exact hd ((PMF.mem_support_iff _ _).2 ha)
    _ = M.Vmin s := by rw [← Finset.sum_mul, pmf_sum_one, one_mul]

lemma MDP.Qmin_sub_Vmin_restrict (s : S) (d : PMF Act) :
    M.Qmin s (restrict d (M.ActSafe s)) - M.Vmin s = 0 := by
  by_cases hb : s ∈ M.bad
  · rw [M.Vmin_bad hb]; exact tsub_eq_zero_of_le (M.Qmin_le_one _ _)
  · rw [M.Qmin_of_safe (restrict_support_subset (M.actSafe_nonempty hb)), tsub_self]

/-- Along every history, the optimistic shield keeps the incurred risk within budget. -/
lemma MDP.iriskE_optShieldE_le (ν : ℝ≥0∞) (π : Policy S Act) :
    ∀ τ, M.iriskE ((M.optShieldE ν).hist π τ) ((M.optShieldE ν).T π τ) ≤ ν - M.Vmin M.s₀ := by
  classical
  -- one step: if the risk before the last choice is within budget, so is the risk after
  have step : ∀ (h : Hist S Act) (d : PMF Act),
      (match h with | [] => 0 | (d', _, _) :: h' => M.iriskE h' d') ≤ ν - M.Vmin M.s₀ →
      M.iriskE h (M.optShieldE ν h d) ≤ ν - M.Vmin M.s₀ := by
    intro h d hstrict
    unfold MDP.optShieldE
    split_ifs with hd
    · exact hd
    · cases h with
      | nil =>
        simp only [MDP.iriskE, Hist.path, List.map_nil, MDP.last_nil]
        rw [M.Qmin_sub_Vmin_restrict]; exact zero_le
      | cons x h' =>
        obtain ⟨d', a, s⟩ := x
        simp only [MDP.iriskE, Hist.path, List.map_cons, MDP.last_cons]
        rw [M.Qmin_sub_Vmin_restrict, mul_zero, add_zero]
        exact hstrict
  intro τ
  induction τ with
  | nil => exact step [] _ zero_le
  | cons x τ ih =>
    obtain ⟨a, s⟩ := x
    exact step (((M.optShieldE ν).T π τ, a, s) :: (M.optShieldE ν).hist π τ) _ ih

omit [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act] in
lemma histOf_congr {π π' : Policy S Act} {τ : FinPath S Act}
    (h : ∀ τ', τ' <:+ τ → π τ' = π' τ') : histOf π τ = histOf π' τ := by
  induction τ with
  | nil => rfl
  | cons x τ ih =>
    obtain ⟨a, s⟩ := x
    simp only [histOf, h τ (List.suffix_cons _ _),
      ih fun τ' ht => h τ' (ht.trans (List.suffix_cons _ _))]

omit [Nonempty Act] in
lemma MDP.reach_le_Q_add {π : Policy S Act} {τ : FinPath S Act} (hb : M.last τ ∉ M.bad)
    (a : Act) (s' : S) (hoff : ∀ b u, (b, u) ≠ (a, s') → M.reach π ((b, u) :: τ) ≤ M.Vmin u) :
    M.reach π τ ≤ M.Qmin (M.last τ) (π τ) +
      π τ a * M.P (M.last τ) a s' * (M.reach π ((a, s') :: τ) - M.Vmin s') := by
  classical
  have hle : ∀ b u, M.reach π ((b, u) :: τ) ≤ M.Vmin u + (if b = a then (if u = s' then
      M.reach π ((a, s') :: τ) - M.Vmin s' else 0) else 0) := by
    intro b u
    split_ifs with h1 h2
    · subst h1 h2; exact le_add_tsub
    · simpa using hoff b u (by simp [h2])
    · simpa using hoff b u (by simp [h1])
  rw [M.reach_eq, if_neg hb]
  calc _ ≤ ∑ b, π τ b * ∑ u, M.P (M.last τ) b u * (M.Vmin u + (if b = a then (if u = s' then
          M.reach π ((a, s') :: τ) - M.Vmin s' else 0) else 0)) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_right
          (Finset.sum_le_sum fun u _ => mul_le_mul_right (hle b u) _) _
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, MDP.Qmin,
          MDP.Q]
        ring

omit [Nonempty Act] in
lemma MDP.reach_le_Q {π : Policy S Act} {τ : FinPath S Act} (hb : M.last τ ∉ M.bad)
    (hoff : ∀ b u, M.reach π ((b, u) :: τ) ≤ M.Vmin u) :
    M.reach π τ ≤ M.Qmin (M.last τ) (π τ) := by
  rw [M.reach_eq, if_neg hb]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_right
    (Finset.sum_le_sum fun u _ => mul_le_mul_right (hoff b u) _) _

omit [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act] in
lemma suffix_eq_of_cons {τ τk : FinPath S Act} {x y : Act × S} (hx : x :: τk <:+ τ)
    (hy : y :: τk <:+ τ) : x = y := by
  have := List.suffix_of_suffix_length_le hx hy (by simp)
  have := this.eq_of_length (by simp)
  simpa using this

/-- **Theorem 4**, optimistic shield, (S−). -/
theorem MDP.optShieldE_weakSafe (habs : M.BadAbsorbing) (ν : ℝ≥0∞) (hν : M.Vmin M.s₀ ≤ ν) :
    WeakSafe M (M.optShieldE ν) ν := by
  classical
  intro π τ
  set ρ := (M.optShieldE ν).T π with hρ
  let π' : Policy S Act := fun τ' => if τ' <:+ τ then ρ τ' else M.πmin τ'
  have hπ'on : ∀ τ', τ' <:+ τ → π' τ' = ρ τ' := fun τ' h => by simp [π', h]
  refine ⟨π', ?_, fun τ' h => hπ'on τ' h⟩
  show M.prob π' ≤ ν
  -- (1) off the path `τ`, `π'` is safety-optimal
  have hoff : ∀ τ', ¬ τ' <:+ τ → M.reach π' τ' ≤ M.Vmin (M.last τ') := by
    have hsup := M.reach_le_of_super π' (fun τ' => if τ' <:+ τ then 1 else M.Vmin (M.last τ'))
      (fun τ' => ?_)
    · intro τ' h; simpa [h] using hsup τ'
    by_cases hon : τ' <:+ τ
    · simp only [hon, if_true]
      split_ifs
      · rfl
      · calc _ ≤ ∑ a, π' τ' a * ∑ s', M.P (M.last τ') a s' * 1 :=
              Finset.sum_le_sum fun a _ => mul_le_mul_right (Finset.sum_le_sum fun s' _ =>
                mul_le_mul_right (by split_ifs; exacts [le_rfl, M.Vmin_le_one _]) _) _
          _ = 1 := by simp [pmf_sum_one]
    · have hch : ∀ a s', ¬ ((a, s') :: τ') <:+ τ := fun a s' h =>
        hon ((List.suffix_cons _ _).trans h)
      simp only [hon, if_false, hch, MDP.last_cons]
      split_ifs with hb
      · rw [M.Vmin_bad hb]
      · obtain ⟨c, hc⟩ := M.actSafe_nonempty hb
        have hπ' : π' τ' = PMF.pure (M.actSafe_nonempty hb).some := by
          simp only [π', if_neg hon, MDP.πmin, dif_pos (M.actSafe_nonempty hb)]
        rw [hπ']
        simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        exact (M.actSafe_nonempty hb).some_mem.le
  -- (2) telescoping along the path
  let iS : FinPath S Act → ℝ≥0∞ := fun τ => match τ with
    | [] => 0
    | (_, _) :: τ' => M.iriskE (histOf π' τ') (π' τ')
  have hsplit : ∀ τ, M.iriskE (histOf π' τ) (π' τ) = iS τ + M.histPr (histOf π' τ) *
      (M.Qmin (M.last τ) (π' τ) - M.Vmin (M.last τ)) := by
    intro τ
    cases τ with
    | nil => simp [iS, histOf, MDP.iriskE, MDP.histPr]
    | cons x τ' => obtain ⟨a, s⟩ := x; rfl
  have hPr : ∀ a s' τ, M.histPr (histOf π' ((a, s') :: τ)) =
      M.histPr (histOf π' τ) * (π' τ a * M.P (M.last τ) a s') := by
    intro a s' τ
    simp only [histOf, MDP.histPr, path_histOf, mul_assoc]
  have G : ∀ τk, τk <:+ τ → M.prob π' ≤ M.Vmin M.s₀ + iS τk + M.histPr (histOf π' τk) *
      (M.reach π' τk - M.Vmin (M.last τk)) := by
    intro τk
    induction τk with
    | nil =>
      intro _
      simp only [iS, add_zero, histOf, MDP.histPr, one_mul, MDP.last_nil]
      exact le_add_tsub
    | cons x τk ih =>
      intro hx
      obtain ⟨a, s'⟩ := x
      refine (ih ((List.suffix_cons _ _).trans hx)).trans ?_
      show _ ≤ M.Vmin M.s₀ + M.iriskE (histOf π' τk) (π' τk) + M.histPr (histOf π' ((a, s') :: τk)) *
        (M.reach π' ((a, s') :: τk) - M.Vmin s')
      rw [hsplit τk, hPr]
      calc _ ≤ M.Vmin M.s₀ + iS τk + M.histPr (histOf π' τk) *
            ((M.Qmin (M.last τk) (π' τk) - M.Vmin (M.last τk)) +
              π' τk a * M.P (M.last τk) a s' * (M.reach π' ((a, s') :: τk) - M.Vmin s')) := by
            gcongr
            by_cases hb : M.last τk ∈ M.bad
            · rw [show M.reach π' τk = 1 by rw [M.reach_eq, if_pos hb], M.Vmin_bad hb,
                tsub_self]; exact zero_le
            refine tsub_le_iff_right.2 ((M.reach_le_Q_add hb a s' fun b u hne => ?_).trans ?_)
            · refine hoff _ fun h => hne (suffix_eq_of_cons h hx)
            · rw [add_assoc, add_comm _ (M.Vmin _), ← add_assoc]
              gcongr
              exact le_tsub_add
        _ = _ := by ring
  have hfin : M.prob π' ≤ M.Vmin M.s₀ + M.iriskE (histOf π' τ) (π' τ) := by
    refine (G τ (List.suffix_refl _)).trans ?_
    rw [hsplit τ, add_assoc]
    gcongr _ + (_ + _ * ?_)
    by_cases hb : M.last τ ∈ M.bad
    · rw [show M.reach π' τ = 1 by rw [M.reach_eq, if_pos hb], M.Vmin_bad hb, tsub_self]
      exact zero_le
    refine tsub_le_tsub_right (M.reach_le_Q hb fun b u => ?_) _
    exact hoff _ fun h => by have := h.length_le; simp at this
  have hhist : histOf π' τ = (M.optShieldE ν).hist π τ := by
    rw [Shield.hist_eq_histOf]; exact histOf_congr hπ'on
  rw [hhist, hπ'on τ (List.suffix_refl _)] at hfin
  refine hfin.trans ?_
  calc _ ≤ M.Vmin M.s₀ + (ν - M.Vmin M.s₀) := by gcongr; exact M.iriskE_optShieldE_le ν π τ
    _ = ν := add_tsub_cancel_of_le hν

/-- **Theorem 4**, optimistic shield, (S−). -/
theorem MDP.optShield_weakSafe (habs : M.BadAbsorbing) (ν : ℝ≥0∞) (hν : M.Vmin M.s₀ ≤ ν) :
    WeakSafe M (M.optShield ν) ν := by
  rw [M.optShield_eq habs hν]; exact M.optShieldE_weakSafe habs ν hν

end ProbShields
