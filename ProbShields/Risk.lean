/-
Incurred risk (Def. 8), the optimistic shield (Def. 9), Lemma 13 and Theorem 4 (opt ⊨ P+).

We assume bad states are absorbing (`MDP.BadAbsorbing`); otherwise the incurred risk keeps
accumulating after a bad state was reached and Lemma 13 fails.
-/
import ProbShields.Thm2

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]

/-- Bad states are absorbing. -/
def MDP.BadAbsorbing : Prop := ∀ s ∈ M.bad, ∀ a s', M.P s a s' ≠ 0 → s' ∈ M.bad

/-- `Q_min(s, d)`. -/
noncomputable def MDP.Qmin (s : S) (d : PMF Act) : ℝ≥0∞ := M.Q M.Vmin s d

/-- `Pr(h)`: probability of the path of `h` under the choices recorded in `h`. -/
noncomputable def MDP.histPr : Hist S Act → ℝ≥0∞
  | [] => 1
  | (d, a, s) :: h => MDP.histPr h * d a * M.P (M.last (Hist.path h)) a s

/-- Incurred risk `irisk(h, d)` (Def. 8). -/
noncomputable def MDP.iriskE : Hist S Act → PMF Act → ℝ≥0∞
  | [], d => M.Qmin M.s₀ d - M.Vmin M.s₀
  | (d', a, s) :: h, d => MDP.iriskE h d' + M.histPr ((d', a, s) :: h) * (M.Qmin s d - M.Vmin s)

/-- The optimistic shield (Def. 9), with budget `b_min = ν - V_min(s₀)`. -/
noncomputable def MDP.optShieldE (ν : ℝ≥0∞) : Shield S Act := fun h d =>
  open Classical in
  if M.iriskE h d ≤ ν - M.Vmin M.s₀ then d else restrict d (M.ActSafe (M.last (Hist.path h)))

lemma pmf_sum_one {α : Type*} [Fintype α] (d : PMF α) : ∑ a, d a = 1 := by
  simpa using d.tsum_coe

lemma MDP.Qmin_le_one (s : S) (d : PMF Act) : M.Qmin s d ≤ 1 := by
  calc M.Qmin s d ≤ ∑ a, d a * ∑ s', M.P s a s' * 1 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_right
          (Finset.sum_le_sum fun s' _ => mul_le_mul_right (M.Vmin_le_one s') _) _
    _ = 1 := by simp [pmf_sum_one]

lemma MDP.Vmin_le_Qmin {s : S} (hs : s ∉ M.bad) (d : PMF Act) : M.Vmin s ≤ M.Qmin s d := by
  calc M.Vmin s = ∑ a, d a * M.Vmin s := by rw [← Finset.sum_mul, pmf_sum_one, one_mul]
    _ ≤ M.Qmin s d := Finset.sum_le_sum fun a _ => mul_le_mul_right (by
        rw [M.Vmin_bellman hs]; exact iInf_le _ a) _

/-- One step of the telescoping argument. -/
lemma MDP.risk_step (habs : M.BadAbsorbing) (π : Policy S Act) (τ : FinPath S Act) (a : Act)
    (s' : S) :
    (M.Qmin (M.last τ) (π τ) - M.Vmin (M.last τ)) +
        π τ a * M.P (M.last τ) a s' * (M.reach π ((a, s') :: τ) - M.Vmin s') ≤
      M.reach π τ - M.Vmin (M.last τ) := by
  classical
  by_cases hb : M.last τ ∈ M.bad
  · have hW : M.reach π τ = 1 := by rw [M.reach_eq, if_pos hb]
    rw [hW, M.Vmin_bad hb, tsub_self, tsub_eq_zero_of_le (M.Qmin_le_one _ _), zero_add]
    by_cases hP : M.P (M.last τ) a s' = 0
    · simp [hP]
    · have hs' := habs _ hb a s' hP
      have hW' : M.reach π ((a, s') :: τ) = 1 := by
        rw [M.reach_eq, if_pos (by simpa using hs')]
      rw [hW', M.Vmin_bad hs', tsub_self, mul_zero]
  have hVQ := M.Vmin_le_Qmin hb (π τ)
  have hle : ∀ b u, M.Vmin u + (if b = a then (if u = s' then
      M.reach π ((a, s') :: τ) - M.Vmin s' else 0) else 0) ≤ M.reach π ((b, u) :: τ) := by
    intro b u
    split_ifs with h1 h2
    · subst h1 h2; exact (add_tsub_cancel_of_le (M.Vmin_le_reach π ((b, u) :: τ))).le
    · simpa using M.Vmin_le_reach π ((b, u) :: τ)
    · simpa using M.Vmin_le_reach π ((b, u) :: τ)
  have key : M.Qmin (M.last τ) (π τ) +
      π τ a * M.P (M.last τ) a s' * (M.reach π ((a, s') :: τ) - M.Vmin s') ≤ M.reach π τ := by
    conv_rhs => rw [M.reach_eq, if_neg hb]
    calc _ = ∑ b, π τ b * ∑ u, M.P (M.last τ) b u * (M.Vmin u + (if b = a then (if u = s' then
          M.reach π ((a, s') :: τ) - M.Vmin s' else 0) else 0)) := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, MDP.Qmin,
            MDP.Q]
          ring
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_right
          (Finset.sum_le_sum fun u _ => mul_le_mul_right (hle b u) _) _
  refine ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one _)) ?_
  rw [← add_assoc, add_tsub_cancel_of_le hVQ]
  exact key

/-- **Lemma 13** (additive form): `V_min(s₀) + irisk(h, π(path h)) ≤ V_π(s₀)` for every history
`h` consistent with `π`. -/
theorem MDP.iriskE_le (habs : M.BadAbsorbing) (π : Policy S Act) (τ : FinPath S Act) :
    M.Vmin M.s₀ + M.iriskE (histOf π τ) (π τ) ≤ M.prob π := by
  -- risk accumulated strictly before the end of `τ`
  let iS : FinPath S Act → ℝ≥0∞ := fun τ => match τ with
    | [] => 0
    | (_, _) :: τ' => M.iriskE (histOf π τ') (π τ')
  have hsplit : ∀ τ, M.iriskE (histOf π τ) (π τ) = iS τ + M.histPr (histOf π τ) *
      (M.Qmin (M.last τ) (π τ) - M.Vmin (M.last τ)) := by
    intro τ
    cases τ with
    | nil => simp [iS, histOf, MDP.iriskE, MDP.histPr]
    | cons x τ' => obtain ⟨a, s⟩ := x; rfl
  have hPr : ∀ a s' τ, M.histPr (histOf π ((a, s') :: τ)) =
      M.histPr (histOf π τ) * (π τ a * M.P (M.last τ) a s') := by
    intro a s' τ
    simp only [histOf, MDP.histPr, path_histOf, mul_assoc]
  have C : ∀ τ, M.Vmin M.s₀ + iS τ + M.histPr (histOf π τ) *
      (M.reach π τ - M.Vmin (M.last τ)) ≤ M.prob π := by
    intro τ
    induction τ with
    | nil =>
      simp only [iS, add_zero, histOf, MDP.histPr, one_mul, MDP.last_nil]
      exact (add_tsub_cancel_of_le (M.Vmin_le_reach π [])).le
    | cons x τ ih =>
      obtain ⟨a, s'⟩ := x
      refine le_trans ?_ ih
      show M.Vmin M.s₀ + M.iriskE (histOf π τ) (π τ) + M.histPr (histOf π ((a, s') :: τ)) *
        (M.reach π ((a, s') :: τ) - M.Vmin s') ≤ _
      rw [hsplit τ, hPr]
      calc _ = M.Vmin M.s₀ + iS τ + M.histPr (histOf π τ) *
            ((M.Qmin (M.last τ) (π τ) - M.Vmin (M.last τ)) +
              π τ a * M.P (M.last τ) a s' * (M.reach π ((a, s') :: τ) - M.Vmin s')) := by ring
        _ ≤ _ := by gcongr; exact M.risk_step habs π τ a s'
  obtain ⟨a⟩ := ‹Nonempty Act›
  refine le_trans ?_ (C τ)
  rw [hsplit, ← add_assoc]
  exact add_le_add_right (mul_le_mul_right
    (le_trans le_self_add (M.risk_step habs π τ a M.s₀)) _) _

/-- **Theorem 4**, optimistic shield, (P+). -/
theorem MDP.optShieldE_strongPermissive (habs : M.BadAbsorbing) (ν : ℝ≥0∞) :
    StrongPermissive M (M.optShieldE ν) ν := by
  intro π hπ
  rw [Shield.mem_allow_iff]
  intro τ
  have h := (M.iriskE_le habs π τ).trans hπ
  simp only [MDP.optShieldE]
  rw [if_pos (ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one _)) h)]

/-! ### Incurred risk and the optimistic shield over `ℝ` (as in the paper)

`iriskE` / `optShieldE` above compute in `ℝ≥0∞`, where `Q_min - V_min` truncates at `0` and the
budget `ν - V_min(s₀)` truncates at `0`. The paper's definitions are real-valued; they agree with
the truncated ones when bad states are absorbing and `V_min(s₀) ≤ ν`. -/

/-- Incurred risk `irisk(h, d)` (Def. 8), real-valued. -/
noncomputable def MDP.irisk : Hist S Act → PMF Act → ℝ
  | [], d => (M.Qmin M.s₀ d).toReal - (M.Vmin M.s₀).toReal
  | (d', a, s) :: h, d =>
    MDP.irisk h d' + (M.histPr ((d', a, s) :: h)).toReal * ((M.Qmin s d).toReal - (M.Vmin s).toReal)

/-- The optimistic shield (Def. 9): keep `d` iff `irisk(h, d) ≤ ν - V_min(s₀)` (compared in the
extended reals, so `ν = ⊤` allows everything). -/
noncomputable def MDP.optShield (ν : ℝ≥0∞) : Shield S Act := fun h d =>
  open Classical in
  if ENNReal.ofReal (M.irisk h d + (M.Vmin M.s₀).toReal) ≤ ν then d
  else restrict d (M.ActSafe (M.last (Hist.path h)))

lemma MDP.Vmin_le_Qmin_of_absorbing (habs : M.BadAbsorbing) (s : S) (d : PMF Act) :
    M.Vmin s ≤ M.Qmin s d := by
  by_cases hb : s ∈ M.bad
  · rw [M.Vmin_bad hb]
    have hrow : ∀ a, ∑ s', M.P s a s' * M.Vmin s' = 1 := fun a => by
      calc ∑ s', M.P s a s' * M.Vmin s' = ∑ s', M.P s a s' := Finset.sum_congr rfl fun s' _ => by
            by_cases hP : M.P s a s' = 0
            · simp [hP]
            · rw [M.Vmin_bad (habs s hb a s' hP), mul_one]
        _ = 1 := pmf_sum_one _
    show 1 ≤ ∑ a, d a * ∑ s', M.P s a s' * M.Vmin s'
    simp [hrow, pmf_sum_one]
  · exact M.Vmin_le_Qmin hb d

omit [Fintype S] [Fintype Act] [Nonempty Act] in
lemma MDP.histPr_le_one : ∀ h : Hist S Act, M.histPr h ≤ 1
  | [] => le_rfl
  | (_, _, _) :: h => mul_le_one' (mul_le_one' (MDP.histPr_le_one h) (PMF.coe_le_one _ _))
      (PMF.coe_le_one _ _)

lemma MDP.histPr_ne_top (h : Hist S Act) : M.histPr h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M.histPr_le_one h)

lemma MDP.iriskE_ne_top : ∀ (h : Hist S Act) (d : PMF Act), M.iriskE h d ≠ ⊤
  | [], _ => ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (M.Qmin_le_one _ _))
  | (d', _, _) :: h, _ => ENNReal.add_ne_top.2 ⟨MDP.iriskE_ne_top h d', ENNReal.mul_ne_top
      (M.histPr_ne_top _) (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans
        (M.Qmin_le_one _ _)))⟩

/-- With absorbing bad states, the real incurred risk is the truncated one. -/
lemma MDP.irisk_eq (habs : M.BadAbsorbing) :
    ∀ (h : Hist S Act) (d : PMF Act), M.irisk h d = (M.iriskE h d).toReal
  | [], d => by
    rw [MDP.irisk, MDP.iriskE, ENNReal.toReal_sub_of_le (M.Vmin_le_Qmin_of_absorbing habs _ d)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Qmin_le_one _ _))]
  | (d', a, s) :: h, d => by
    rw [MDP.irisk, MDP.iriskE, MDP.irisk_eq habs h d', ENNReal.toReal_add (M.iriskE_ne_top h d')
      (ENNReal.mul_ne_top (M.histPr_ne_top _) (ne_top_of_le_ne_top ENNReal.one_ne_top
        (tsub_le_self.trans (M.Qmin_le_one _ _)))), ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le (M.Vmin_le_Qmin_of_absorbing habs _ d)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Qmin_le_one _ _))]

lemma MDP.ofReal_irisk_add (habs : M.BadAbsorbing) (h : Hist S Act) (d : PMF Act) :
    ENNReal.ofReal (M.irisk h d + (M.Vmin M.s₀).toReal) = M.iriskE h d + M.Vmin M.s₀ := by
  rw [M.irisk_eq habs, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (M.iriskE_ne_top h d),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one _))]

/-- With absorbing bad states and `V_min(s₀) ≤ ν`, the real optimistic shield is the truncated
one. -/
lemma MDP.optShield_eq (habs : M.BadAbsorbing) {ν : ℝ≥0∞} (hν : M.Vmin M.s₀ ≤ ν) :
    M.optShield ν = M.optShieldE ν := by
  funext h d
  have hc : ENNReal.ofReal (M.irisk h d + (M.Vmin M.s₀).toReal) ≤ ν ↔
      M.iriskE h d ≤ ν - M.Vmin M.s₀ := by
    rw [M.ofReal_irisk_add habs, ENNReal.le_sub_iff_add_le_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one _)) hν]
  unfold MDP.optShield MDP.optShieldE
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

/-- **Lemma 13** (additive form, over `ℝ`): `V_min(s₀) + irisk(h, π(path h)) ≤ V_π(s₀)`. -/
theorem MDP.irisk_le (habs : M.BadAbsorbing) (π : Policy S Act) (τ : FinPath S Act) :
    (M.Vmin M.s₀).toReal + M.irisk (histOf π τ) (π τ) ≤ (M.prob π).toReal := by
  have h := M.iriskE_le habs π τ
  rw [M.irisk_eq habs, ← ENNReal.toReal_add
    (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one _)) (M.iriskE_ne_top _ _)]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup_le fun n => M.reachN_le_one π n [])) h

/-- **Theorem 4**, optimistic shield, (P+). -/
theorem MDP.optShield_strongPermissive (habs : M.BadAbsorbing) (ν : ℝ≥0∞) :
    StrongPermissive M (M.optShield ν) ν := by
  intro π hπ
  rw [Shield.mem_allow_iff]
  intro τ
  simp only [MDP.optShield]
  rw [if_pos (by rw [M.ofReal_irisk_add habs, add_comm]; exact (M.iriskE_le habs π τ).trans hπ)]

end ProbShields
