/-
`V_max`, incurred safety (Def. 8), the pessimistic shield (Def. 10), Lemma 14 and
Theorem 4 (pess ⊨ S+).

The proof of (S+) differs from the paper's: we apply Lemma 14 to `T(π)` itself (the shield
evaluates `isafety` on histories of `T(π)`), and use that a policy playing only safe actions
reaches `bad` with probability at most `V_min(s₀)`.
-/
import ProbShields.Risk

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-! ### Combining policies -/

/-- Play `a` first, then follow `ρ s'` after reaching `s'`. -/
noncomputable def comb (a : Act) (ρ : S → Policy S Act) : Policy S Act := fun τ => match τ.reverse with
  | [] => PMF.pure a
  | (_, s') :: rest => ρ s' rest.reverse

omit [Fintype S] [Fintype Act] [Nonempty Act] in
lemma shift_comb (a : Act) (ρ : S → Policy S Act) (b : Act) (s' : S) :
    shift (comb a ρ) [(b, s')] = ρ s' := by
  funext τ; simp [shift, comb]

lemma MDP.prob_comb {s : S} (hs : s ∉ M.bad) (a : Act) (ρ : S → Policy S Act) :
    (M.from s).prob (comb a ρ) = ∑ s', M.P s a s' * (M.from s').prob (ρ s') := by
  classical
  rw [MDP.prob, MDP.reach_eq]
  simp only [MDP.last_nil, MDP.from_s₀, MDP.from_bad, hs, ite_false, MDP.from_P]
  rw [show comb a ρ [] = PMF.pure a from rfl]
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [MDP.reach_shift, shift_comb]; rfl

/-! ### `V_max` -/

lemma MDP.reach_le_Vmax (π : Policy S Act) (τ : FinPath S Act) :
    M.reach π τ ≤ M.Vmax (M.last τ) := by
  rw [M.reach_shift]; exact le_iSup (fun π => (M.from (M.last τ)).prob π) _

lemma MDP.Vmax_le_one (s : S) : M.Vmax s ≤ 1 :=
  iSup_le fun π => iSup_le fun n => (M.from s).reachN_le_one π n []

lemma MDP.Vmax_bad {s : S} (hs : s ∈ M.bad) : M.Vmax s = 1 := by
  refine le_antisymm (M.Vmax_le_one s) ?_
  refine le_trans ?_ (le_iSup _ fun _ => PMF.pure (Classical.arbitrary Act))
  rw [MDP.prob, MDP.reach, ← (M.from s).reachN_of_bad _ 0 (τ := []) (by simpa using hs)]
  exact le_iSup (fun n => (M.from s).reachN _ n []) 0

/-- One half of the Bellman equation for `V_max`. -/
lemma MDP.sum_le_Vmax {s : S} (hs : s ∉ M.bad) (a : Act) :
    ∑ s', M.P s a s' * M.Vmax s' ≤ M.Vmax s := by
  classical
  let g : S → Policy S Act → ℝ≥0∞ := fun s' ρ => M.P s a s' * (M.from s').prob ρ
  have h1 : ∀ s', M.P s a s' * M.Vmax s' = ⨆ ρ : S → Policy S Act, g s' (ρ s') := by
    intro s'
    rw [MDP.Vmax, ENNReal.mul_iSup]
    apply le_antisymm
    · exact iSup_le fun π => le_iSup_of_le (fun _ => π) le_rfl
    · exact iSup_le fun ρ => le_iSup_of_le (ρ s') le_rfl
  simp only [h1]
  rw [ENNReal.finsetSum_iSup fun ρ₁ ρ₂ => ⟨fun s' => if g s' (ρ₁ s') ≤ g s' (ρ₂ s') then ρ₂ s'
    else ρ₁ s', fun s' => by
      dsimp only
      split_ifs with h
      · exact ⟨h, le_rfl⟩
      · exact ⟨le_rfl, (not_le.1 h).le⟩⟩]
  exact iSup_le fun ρ => (M.prob_comb hs a ρ).symm.le.trans (le_iSup _ _)

/-- `Q_max(s, d)`. -/
noncomputable def MDP.Qmax (s : S) (d : PMF Act) : ℝ≥0∞ := M.Q M.Vmax s d

lemma MDP.Qmax_le_Vmax (habs : M.BadAbsorbing) (s : S) (d : PMF Act) :
    M.Qmax s d ≤ M.Vmax s := by
  by_cases hs : s ∈ M.bad
  · rw [M.Vmax_bad hs]
    calc M.Qmax s d ≤ ∑ a, d a * ∑ s', M.P s a s' * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_right
            (Finset.sum_le_sum fun s' _ => mul_le_mul_right (M.Vmax_le_one s') _) _
      _ = 1 := by simp [pmf_sum_one]
  · calc M.Qmax s d ≤ ∑ a, d a * M.Vmax s :=
          Finset.sum_le_sum fun a _ => mul_le_mul_right (M.sum_le_Vmax hs a) _
      _ = M.Vmax s := by rw [← Finset.sum_mul, pmf_sum_one, one_mul]

/-! ### Incurred safety and Lemma 14 -/

/-- Incurred safety `isafety(h, d)` (Def. 8). -/
noncomputable def MDP.isafety : Hist S Act → PMF Act → ℝ≥0∞
  | [], d => M.Vmax M.s₀ - M.Qmax M.s₀ d
  | (d', a, s) :: h, d => MDP.isafety h d' + M.histPr ((d', a, s) :: h) * (M.Vmax s - M.Qmax s d)

/-- One step of the telescoping argument for Lemma 14. -/
lemma MDP.safety_step (habs : M.BadAbsorbing) (π : Policy S Act) (τ : FinPath S Act) (a : Act)
    (s' : S) :
    (M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) +
        π τ a * M.P (M.last τ) a s' * (M.Vmax s' - M.reach π ((a, s') :: τ)) ≤
      M.Vmax (M.last τ) - M.reach π τ := by
  classical
  have hWtop : M.reach π τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((M.reach_le_Vmax π τ).trans (M.Vmax_le_one _))
  by_cases hb : M.last τ ∈ M.bad
  · have hW : M.reach π τ = 1 := by rw [M.reach_eq, if_pos hb]
    have hQ : M.Qmax (M.last τ) (π τ) = 1 := by
      have hrow : ∀ b, ∑ u, M.P (M.last τ) b u * M.Vmax u = 1 := by
        intro b
        calc ∑ u, M.P (M.last τ) b u * M.Vmax u = ∑ u, M.P (M.last τ) b u := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hP : M.P (M.last τ) b u = 0
              · simp [hP]
              · rw [M.Vmax_bad (habs _ hb b u hP), mul_one]
          _ = 1 := pmf_sum_one _
      simp [MDP.Qmax, MDP.Q, hrow, pmf_sum_one]
    rw [hW, M.Vmax_bad hb, hQ, tsub_self, zero_add]
    by_cases hP : M.P (M.last τ) a s' = 0
    · simp [hP]
    · have hs' := habs _ hb a s' hP
      have hW' : M.reach π ((a, s') :: τ) = 1 := by
        rw [M.reach_eq, if_pos (by simpa using hs')]
      rw [hW', M.Vmax_bad hs', tsub_self, mul_zero]
  have hle : ∀ b u, M.reach π ((b, u) :: τ) + (if b = a then (if u = s' then
      M.Vmax s' - M.reach π ((a, s') :: τ) else 0) else 0) ≤ M.Vmax u := by
    intro b u
    split_ifs with h1 h2
    · subst h1 h2; exact (add_tsub_cancel_of_le (M.reach_le_Vmax π ((b, u) :: τ))).le
    · simpa using M.reach_le_Vmax π ((b, u) :: τ)
    · simpa using M.reach_le_Vmax π ((b, u) :: τ)
  have key : M.reach π τ +
      π τ a * M.P (M.last τ) a s' * (M.Vmax s' - M.reach π ((a, s') :: τ)) ≤
        M.Qmax (M.last τ) (π τ) := by
    conv_lhs => rw [M.reach_eq, if_neg hb]
    calc _ = ∑ b, π τ b * ∑ u, M.P (M.last τ) b u * (M.reach π ((b, u) :: τ) +
          (if b = a then (if u = s' then
            M.Vmax s' - M.reach π ((a, s') :: τ) else 0) else 0)) := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
          ring
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_right
          (Finset.sum_le_sum fun u _ => mul_le_mul_right (hle b u) _) _
  refine ENNReal.le_sub_of_add_le_left hWtop ?_
  calc M.reach π τ + ((M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) +
        π τ a * M.P (M.last τ) a s' * (M.Vmax s' - M.reach π ((a, s') :: τ)))
      = (M.reach π τ + π τ a * M.P (M.last τ) a s' * (M.Vmax s' - M.reach π ((a, s') :: τ))) +
          (M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) := by ring
    _ ≤ M.Qmax (M.last τ) (π τ) + (M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) := by
        gcongr
    _ = M.Vmax (M.last τ) := add_tsub_cancel_of_le (M.Qmax_le_Vmax habs _ _)

/-- **Lemma 14** (additive form): `V_π(s₀) + isafety(h, π(path h)) ≤ V_max(s₀)` for every history
`h` consistent with `π`. -/
theorem MDP.isafety_le (habs : M.BadAbsorbing) (π : Policy S Act) (τ : FinPath S Act) :
    M.prob π + M.isafety (histOf π τ) (π τ) ≤ M.Vmax M.s₀ := by
  let iS : FinPath S Act → ℝ≥0∞ := fun τ => match τ with
    | [] => 0
    | (_, _) :: τ' => M.isafety (histOf π τ') (π τ')
  have hsplit : ∀ τ, M.isafety (histOf π τ) (π τ) = iS τ + M.histPr (histOf π τ) *
      (M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) := by
    intro τ
    cases τ with
    | nil => simp [iS, histOf, MDP.isafety, MDP.histPr]
    | cons x τ' => obtain ⟨a, s⟩ := x; rfl
  have hPr : ∀ a s' τ, M.histPr (histOf π ((a, s') :: τ)) =
      M.histPr (histOf π τ) * (π τ a * M.P (M.last τ) a s') := by
    intro a s' τ
    simp only [histOf, MDP.histPr, path_histOf, mul_assoc]
  have C : ∀ τ, M.prob π + iS τ + M.histPr (histOf π τ) *
      (M.Vmax (M.last τ) - M.reach π τ) ≤ M.Vmax M.s₀ := by
    intro τ
    induction τ with
    | nil =>
      simp only [iS, add_zero, histOf, MDP.histPr, one_mul, MDP.last_nil]
      exact (add_tsub_cancel_of_le (M.reach_le_Vmax π [])).le
    | cons x τ ih =>
      obtain ⟨a, s'⟩ := x
      refine le_trans ?_ ih
      show M.prob π + M.isafety (histOf π τ) (π τ) + M.histPr (histOf π ((a, s') :: τ)) *
        (M.Vmax s' - M.reach π ((a, s') :: τ)) ≤ _
      rw [hsplit τ, hPr]
      calc _ = M.prob π + iS τ + M.histPr (histOf π τ) *
            ((M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) +
              π τ a * M.P (M.last τ) a s' * (M.Vmax s' - M.reach π ((a, s') :: τ))) := by ring
        _ ≤ _ := by gcongr; exact M.safety_step habs π τ a s'
  obtain ⟨a⟩ := ‹Nonempty Act›
  refine le_trans ?_ (C τ)
  rw [hsplit, ← add_assoc]
  exact add_le_add_right (mul_le_mul_right
    (le_trans le_self_add (M.safety_step habs π τ a M.s₀)) _) _

/-! ### The pessimistic shield -/

/-- The pessimistic shield (Def. 10), with `b_max = V_max(s₀) - ν`. -/
noncomputable def MDP.pessShield (ν : ℝ≥0∞) : Shield S Act := fun h d =>
  open Classical in
  if M.Vmax M.s₀ - ν ≤ M.isafety h d then d else restrict d (M.ActSafe (M.last (Hist.path h)))

/-- Reachability is the least fixpoint: any super-solution bounds it. -/
lemma MDP.reach_le_of_super (π : Policy S Act) (f : FinPath S Act → ℝ≥0∞)
    (hf : ∀ τ, (if M.last τ ∈ M.bad then 1 else
      ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * f ((a, s') :: τ)) ≤ f τ) (τ : FinPath S Act) :
    M.reach π τ ≤ f τ := by
  refine iSup_le fun n => ?_
  induction n generalizing τ with
  | zero => rw [M.reachN_zero]; refine le_trans ?_ (hf τ); split_ifs <;> simp
  | succ n ih =>
    rw [M.reachN_succ]; refine le_trans ?_ (hf τ)
    split_ifs
    · rfl
    · exact Finset.sum_le_sum fun a _ => mul_le_mul_right
        (Finset.sum_le_sum fun s' _ => mul_le_mul_right (ih _) _) _

/-- **Theorem 4**, pessimistic shield, (S+) (under the paper's standing assumption
`V_min(s₀) ≤ ν`). -/
theorem MDP.pessShield_strongSafe (habs : M.BadAbsorbing) (ν : ℝ≥0∞)
    (hν : M.Vmin M.s₀ ≤ ν) : StrongSafe M (M.pessShield ν) ν := by
  classical
  intro π
  show M.prob _ ≤ ν
  set ρ := (M.pessShield ν).T π with hρdef
  by_cases hsw : ∃ τ, M.Vmax M.s₀ - ν ≤ M.isafety ((M.pessShield ν).hist π τ) (π τ)
  · -- some history switches to `π`: apply Lemma 14 to `ρ = T(π)` there
    obtain ⟨τ, hτ⟩ := hsw
    have hρτ : ρ τ = π τ := by
      show (M.pessShield ν) ((M.pessShield ν).hist π τ) (π τ) = π τ
      generalize (M.pessShield ν).hist π τ = h at hτ ⊢
      simp only [MDP.pessShield]; rw [if_pos hτ]
    have hh : (M.pessShield ν).hist π τ = histOf ρ τ := Shield.hist_eq_histOf _ _ _
    have h14 := M.isafety_le habs ρ τ
    rw [hρτ, ← hh] at h14
    have hle := add_le_add_right hτ (M.prob ρ) |>.trans h14
    by_cases hνV : ν ≤ M.Vmax M.s₀
    · have hVtop : M.Vmax M.s₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmax_le_one _)
      have := ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hVtop tsub_le_self) hle
      rwa [ENNReal.sub_sub_cancel hVtop hνV] at this
    · exact (M.reach_le_Vmax ρ []).trans (not_le.1 hνV).le
  · -- the shield always projects: `ρ` only plays safe actions
    push Not at hsw
    have hρ : ∀ τ, ρ τ = restrict (π τ) (M.ActSafe (M.last τ)) := by
      intro τ
      show (M.pessShield ν) ((M.pessShield ν).hist π τ) (π τ) = _
      have hs := hsw τ
      have hp := path_hist (M.pessShield ν) π τ
      generalize (M.pessShield ν).hist π τ = h at hs hp ⊢
      simp only [MDP.pessShield]; rw [if_neg (not_le.2 hs), hp]
    refine le_trans ?_ hν
    refine M.reach_le_of_super ρ (fun τ => M.Vmin (M.last τ)) (fun τ => ?_) []
    split_ifs with hb
    · rw [M.Vmin_bad hb]
    · calc ∑ a, ρ τ a * ∑ s', M.P (M.last τ) a s' * M.Vmin (M.last ((a, s') :: τ))
          = ∑ a, ρ τ a * M.Vmin (M.last τ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : ρ τ a = 0
            · simp [ha]
            · have : a ∈ M.ActSafe (M.last τ) := by
                rw [hρ τ] at ha
                exact restrict_support_subset (M.actSafe_nonempty hb)
                  ((PMF.mem_support_iff _ _).2 ha)
              congr 1
        _ = M.Vmin (M.last τ) := by rw [← Finset.sum_mul, pmf_sum_one, one_mul]
        _ ≤ _ := le_rfl

end ProbShields
