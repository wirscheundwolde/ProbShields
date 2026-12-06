/-
Corrected versions of the claims that fail as stated.

* **Theorem 2 (P+)**, fixed: with `Allow` requiring `T(π) = π` on *all* paths, (P+) fails because
  `σ_Safe` overrides choices on paths that `π` never visits. Fix: `σ_Safe` leaves every
  `0`-safe policy unchanged on every path that the policy reaches with positive probability
  (`MDP.safeShield_permissive_as`).
* **Lemma 2 (`ν = 0`)**, fixed: the three shields need not coincide, but every policy allowed by
  `σ_opt` (hence by `σ_pess`, `σ_Safe`) is `0`-safe, and is therefore left unchanged by
  `σ_Safe` on its positive-probability paths (`MDP.opt_allow_safe_zero`, `MDP.lemma2_fixed`).
* **Theorem 4, pessimistic (P−)**, fixed: (P−) holds at the *first* intervention of `σ_pess`
  (before the shielded history and the policy's own history diverge):
  `MDP.pess_weakPermissive_first`.
-/
import ProbShields.Lemma2
import ProbShields.Thm7

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- Probability of following the finite path `τ` under `π`. -/
noncomputable def MDP.pathPr (π : Policy S Act) : FinPath S Act → ℝ≥0∞
  | [] => 1
  | (a, s) :: τ => MDP.pathPr π τ * π τ a * M.P (M.last τ) a s

lemma MDP.histPr_histOf (π : Policy S Act) : ∀ τ, M.histPr (histOf π τ) = M.pathPr π τ
  | [] => rfl
  | (a, s) :: τ => by
    simp only [histOf, MDP.histPr, MDP.pathPr, path_histOf, MDP.histPr_histOf π τ]

/-- A risk-free policy has risk zero on every path it reaches with positive probability. -/
lemma MDP.reach_zero_of_pathPr {π : Policy S Act} (hπ : M.prob π = 0) :
    ∀ τ, M.pathPr π τ ≠ 0 → M.reach π τ = 0
  | [], _ => hπ
  | (a, s) :: τ, hp => by
    simp only [MDP.pathPr, ne_eq, mul_eq_zero, not_or] at hp
    obtain ⟨⟨hτ, ha⟩, hP⟩ := hp
    have h0 := MDP.reach_zero_of_pathPr hπ τ hτ
    rw [M.reach_eq] at h0
    split_ifs at h0
    · exact absurd h0 one_ne_zero
    have h1 := (Finset.sum_eq_zero_iff.1 h0) a (Finset.mem_univ _)
    have h2 := (mul_eq_zero.1 h1).resolve_left ha
    have h3 := (Finset.sum_eq_zero_iff.1 h2) s (Finset.mem_univ _)
    exact (mul_eq_zero.1 h3).resolve_left hP

/-- At a path of risk zero, a policy only plays safe actions. -/
lemma MDP.support_safe_of_reach_zero {π : Policy S Act} {τ : FinPath S Act}
    (h : M.reach π τ = 0) : (π τ).support ⊆ M.ActSafe (M.last τ) := by
  have hV : M.Vmin (M.last τ) = 0 := le_antisymm ((M.Vmin_le_reach π τ).trans h.le) zero_le
  rw [M.reach_eq] at h
  split_ifs at h
  · exact absurd h one_ne_zero
  intro a ha
  have ha' : π τ a ≠ 0 := (PMF.mem_support_iff _ _).1 ha
  have h1 := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff.1 h) a (Finset.mem_univ _))).resolve_left ha'
  show ∑ s', M.P (M.last τ) a s' * M.Vmin s' = M.Vmin (M.last τ)
  rw [hV]
  refine le_antisymm (le_of_le_of_eq (Finset.sum_le_sum fun s' _ => ?_) h1) zero_le
  gcongr
  simpa using M.Vmin_le_reach π ((a, s') :: τ)

/-- **Theorem 2 (P+), fixed.** `σ_Safe` leaves a `0`-safe policy unchanged on every path the
policy reaches with positive probability. -/
theorem MDP.safeShield_permissive_as {π : Policy S Act} (hπ : π ∈ M.Safe 0) (τ : FinPath S Act)
    (hτ : M.pathPr π τ ≠ 0) : M.safeShield.T π τ = π τ := by
  have hr := M.reach_zero_of_pathPr (le_antisymm hπ zero_le) τ hτ
  show restrict (π τ) (M.ActSafe (M.last (Hist.path (M.safeShield.hist π τ)))) = π τ
  rw [path_hist]
  exact restrict_of_support (M.support_safe_of_reach_zero hr)

/-- A policy playing only safe actions on its positive-probability paths has risk `≤ V_min`. -/
lemma MDP.prob_le_Vmin_of_safe_as {π : Policy S Act}
    (h : ∀ τ, M.pathPr π τ ≠ 0 → M.last τ ∉ M.bad → (π τ).support ⊆ M.ActSafe (M.last τ)) :
    M.prob π ≤ M.Vmin M.s₀ := by
  classical
  let f : FinPath S Act → ℝ≥0∞ := fun τ => if M.pathPr π τ ≠ 0 then M.Vmin (M.last τ) else 1
  have hsuper : ∀ τ, (if M.last τ ∈ M.bad then 1 else
      ∑ b, π τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)) ≤ f τ := by
    intro τ
    by_cases hp : M.pathPr π τ ≠ 0
    · have hf : f τ = M.Vmin (M.last τ) := if_pos hp
      rw [hf]
      by_cases hb : M.last τ ∈ M.bad
      · rw [if_pos hb, M.Vmin_bad hb]
      rw [if_neg hb, ← M.sum_safe_Vmin (h τ hp hb)]
      refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
      by_cases hb0 : π τ b = 0
      · simp [hb0]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases hP : M.P (M.last τ) b s' = 0
      · simp [hP]
      · have : M.pathPr π ((b, s') :: τ) ≠ 0 := by
          simp only [MDP.pathPr]; exact mul_ne_zero (mul_ne_zero hp hb0) hP
        simp only [f, if_pos this, MDP.last_cons]
    · have hf : f τ = 1 := if_neg hp
      rw [hf]
      split_ifs
      · exact le_rfl
      · calc ∑ b, π τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)
            ≤ ∑ b, π τ b * ∑ s', M.P (M.last τ) b s' * 1 := by
              gcongr with b _ s' _
              simp only [f]; split_ifs
              · exact M.Vmin_le_one _
              · exact le_rfl
          _ = 1 := by simp [pmf_sum_one]
  have := M.reach_le_of_super π f hsuper []
  show M.reach π [] ≤ M.Vmin M.s₀
  simpa [f, MDP.pathPr] using this

/-- For `ν = 0`: every policy allowed by `σ_opt` is `0`-safe. -/
theorem MDP.opt_allow_safe_zero (habs : M.BadAbsorbing) (h0 : M.Vmin M.s₀ = 0) {π : Policy S Act}
    (hπ : π ∈ (M.optShield 0).Allow) : π ∈ M.Safe 0 := by
  rw [M.optShield_eq habs h0.le] at hπ
  show M.prob π ≤ 0
  rw [← h0]
  refine M.prob_le_Vmin_of_safe_as fun τ hp hb => ?_
  have e := (Shield.mem_allow_iff _).1 hπ τ
  unfold MDP.optShieldE at e
  split_ifs at e with hr
  · -- incurred risk zero: `Q_min(π τ) = V_min`
    rw [h0, tsub_zero, nonpos_iff_eq_zero] at hr
    have hq : M.Qmin (M.last τ) (π τ) ≤ M.Vmin (M.last τ) := by
      have hterm : M.histPr (histOf π τ) * (M.Qmin (M.last τ) (π τ) - M.Vmin (M.last τ)) = 0 := by
        cases τ with
        | nil => simpa [MDP.iriskE, histOf, MDP.histPr] using hr
        | cons x τ₀ =>
          obtain ⟨a, s⟩ := x
          have : M.iriskE (histOf π τ₀) (π τ₀) + M.histPr (histOf π ((a, s) :: τ₀)) *
              (M.Qmin s (π ((a, s) :: τ₀)) - M.Vmin s) = 0 := hr
          exact (add_eq_zero.1 this).2
      rw [M.histPr_histOf] at hterm
      exact tsub_eq_zero_iff_le.1 ((mul_eq_zero.1 hterm).resolve_left hp)
    intro a ha
    have ha' : π τ a ≠ 0 := (PMF.mem_support_iff _ _).1 ha
    have hge : ∀ b, M.Vmin (M.last τ) ≤ ∑ s', M.P (M.last τ) b s' * M.Vmin s' := fun b => by
      rw [M.Vmin_bellman hb]; exact iInf_le _ b
    show ∑ s', M.P (M.last τ) a s' * M.Vmin s' = M.Vmin (M.last τ)
    refine le_antisymm ?_ (hge a)
    by_contra hlt
    rw [not_le] at hlt
    have hVt : M.Vmin (M.last τ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one _)
    have : M.Vmin (M.last τ) < M.Qmin (M.last τ) (π τ) := by
      set V := M.Vmin (M.last τ)
      set X : Act → ℝ≥0∞ := fun b => ∑ s', M.P (M.last τ) b s' * M.Vmin s'
      have hsplit : M.Qmin (M.last τ) (π τ) = V + ∑ b, π τ b * (X b - V) := by
        calc M.Qmin (M.last τ) (π τ) = ∑ b, π τ b * X b := rfl
          _ = ∑ b, (π τ b * V + π τ b * (X b - V)) := Finset.sum_congr rfl fun b _ => by
              rw [← mul_add, add_tsub_cancel_of_le (hge b)]
          _ = V + ∑ b, π τ b * (X b - V) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_one, one_mul]
      rw [hsplit]
      refine ENNReal.lt_add_right hVt (ne_of_gt (lt_of_lt_of_le ?_
        (Finset.single_le_sum (f := fun b => π τ b * (X b - V)) (fun _ _ => zero_le)
          (Finset.mem_univ a))))
      exact ENNReal.mul_pos ha' (tsub_pos_of_lt hlt).ne'
    exact absurd hq (not_le.2 this)
  · have := M.support_of_proj (x := histOf π τ) e (by simpa using hb)
    simpa using this

/-- **Lemma 2 (`ν = 0`), fixed.** `Allow(σ_Safe) ⊆ Allow(σ_pess) ⊆ Allow(σ_opt)`, and every
policy allowed by `σ_opt` is left unchanged by `σ_Safe` on its positive-probability paths. -/
theorem MDP.lemma2_fixed (habs : M.BadAbsorbing) (h0 : M.Vmin M.s₀ = 0) :
    M.safeShield.Allow ⊆ (M.pessShield 0).Allow ∧
    (M.pessShield 0).Allow ⊆ (M.optShield 0).Allow ∧
    ∀ π ∈ (M.optShield 0).Allow, ∀ τ, M.pathPr π τ ≠ 0 → M.safeShield.T π τ = π τ :=
  ⟨M.allow_safe_subset_pess 0, M.allow_pess_subset_opt habs 0 h0.le,
    fun _ hπ τ hτ => M.safeShield_permissive_as (M.opt_allow_safe_zero habs h0 hπ) τ hτ⟩

/-! ### Theorem 4, pessimistic (P−), fixed: (P−) at the first intervention -/

lemma MDP.pathPr_le_one (π : Policy S Act) : ∀ τ, M.pathPr π τ ≤ 1
  | [] => le_rfl
  | (a, s) :: τ => by
    simp only [MDP.pathPr]
    exact mul_le_one' (mul_le_one' (MDP.pathPr_le_one π τ) (PMF.coe_le_one _ _))
      (PMF.coe_le_one _ _)

/-- `ε`-optimal policies for the maximal risk. -/
lemma MDP.exists_eps_max (s : S) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ρ : Policy S Act, M.Vmax s ≤ (M.from s).prob ρ + ε := by
  by_cases h0 : M.Vmax s = 0
  · exact ⟨fun _ => PMF.pure (Classical.arbitrary Act), by rw [h0]; exact zero_le⟩
  have hVt : M.Vmax s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmax_le_one s)
  have hlt : M.Vmax s - ε < ⨆ ρ : Policy S Act, (M.from s).prob ρ :=
    ENNReal.sub_lt_self hVt h0 hε
  obtain ⟨ρ, hρ⟩ := lt_iSup_iff.1 hlt
  exact ⟨ρ, tsub_le_iff_right.1 hρ.le⟩

/-- Where a path leaves `τ`: `none` while it is a prefix of `τ`, else the state reached by the
first step off `τ` and the remaining path after it. -/
noncomputable def dev (τ : FinPath S Act) : FinPath S Act → Option (S × FinPath S Act)
  | [] => none
  | (b, s) :: τ'' => match dev τ τ'' with
    | none => open Classical in if (b, s) :: τ'' <:+ τ then none else some (s, [])
    | some (s', rest) => some (s', (b, s) :: rest)

lemma dev_of_suffix {τ : FinPath S Act} : ∀ {τ'' : FinPath S Act}, τ'' <:+ τ → dev τ τ'' = none
  | [], _ => rfl
  | (b, s) :: τ'', h => by
    have := dev_of_suffix ((List.suffix_cons _ _).trans h)
    simp [dev, this, h]

lemma dev_append {τ τk : FinPath S Act} {b : Act} {s' : S} (hk : τk <:+ τ)
    (hc : ¬ (b, s') :: τk <:+ τ) : ∀ rest, dev τ (rest ++ (b, s') :: τk) = some (s', rest)
  | [] => by simp [dev, dev_of_suffix hk, hc]
  | x :: rest => by
    obtain ⟨a, s⟩ := x
    simp [dev, dev_append hk hc rest]

/-- Follow `π` along `τ`; after leaving `τ` into state `s`, follow `opt s`. -/
noncomputable def devPolicy (τ : FinPath S Act) (π : Policy S Act) (opt : S → Policy S Act) :
    Policy S Act := fun τ'' =>
  match dev τ τ'' with
  | none => π τ''
  | some (s', rest) => opt s' rest

lemma devPolicy_of_suffix {τ τ'' : FinPath S Act} {π : Policy S Act} {opt : S → Policy S Act}
    (h : τ'' <:+ τ) : devPolicy τ π opt τ'' = π τ'' := by
  simp [devPolicy, dev_of_suffix h]

lemma shift_devPolicy {τ τk : FinPath S Act} {π : Policy S Act} {opt : S → Policy S Act}
    {b : Act} {s' : S} (hk : τk <:+ τ) (hc : ¬ (b, s') :: τk <:+ τ) :
    shift (devPolicy τ π opt) ((b, s') :: τk) = opt s' := by
  funext rest
  simp [shift, devPolicy, dev_append hk hc rest]

/-- One step of the lower bound: `Q_max` is at most the risk plus `ε` plus the shortfall on the
continuation along `τ`. -/
lemma MDP.Qmax_le_step (τ τ' : FinPath S Act) (ρ : Policy S Act) (ε : ℝ≥0∞)
    (hb : M.last τ' ∉ M.bad)
    (hoff : ∀ b s, ¬ (b, s) :: τ' <:+ τ → M.Vmax s ≤ M.reach ρ ((b, s) :: τ') + ε) :
    M.Qmax (M.last τ') (ρ τ') ≤ M.reach ρ τ' + ε + ∑ b, ρ τ' b * ∑ s, M.P (M.last τ') b s *
      (open Classical in
        if (b, s) :: τ' <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ') else 0) := by
  classical
  have hpt : ∀ b s, M.Vmax s ≤ M.reach ρ ((b, s) :: τ') + ε +
      (if (b, s) :: τ' <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ') else 0) := by
    intro b s; split_ifs with h
    · calc M.Vmax s ≤ M.reach ρ ((b, s) :: τ') + (M.Vmax s - M.reach ρ ((b, s) :: τ')) :=
            le_add_tsub
        _ ≤ _ := by gcongr; exact le_self_add
    · simpa using hoff b s h
  calc M.Qmax (M.last τ') (ρ τ')
      = ∑ b, ρ τ' b * ∑ s, M.P (M.last τ') b s * M.Vmax s := rfl
    _ ≤ ∑ b, ρ τ' b * ∑ s, M.P (M.last τ') b s * (M.reach ρ ((b, s) :: τ') + ε +
          (if (b, s) :: τ' <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ') else 0)) := by
        gcongr with b _ s _; exact hpt b s
    _ = _ := by
        have e1 : ∀ b, ρ τ' b * ∑ s, M.P (M.last τ') b s * (M.reach ρ ((b, s) :: τ') + ε +
            (if (b, s) :: τ' <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ') else 0)) =
            ρ τ' b * ∑ s, M.P (M.last τ') b s * M.reach ρ ((b, s) :: τ') + ρ τ' b * ε +
            ρ τ' b * ∑ s, M.P (M.last τ') b s *
              (if (b, s) :: τ' <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ') else 0) := by
          intro b
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, pmf_sum_one, one_mul]
        rw [Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, pmf_sum_one, one_mul, M.reach_eq ρ τ', if_neg hb]

/-- The core lower bound: following `π` along `τ` and acting `ε`-worst elsewhere,
`V_max(s₀) ≤ V_ρ(s₀) + isafety(h_τ, π(τ)) + (|τ| + 1) ε`. -/
lemma MDP.Vmax_le_dev (habs : M.BadAbsorbing) (π : Policy S Act) (τ : FinPath S Act)
    {ε : ℝ≥0∞} (opt : S → Policy S Act) (hopt : ∀ s, M.Vmax s ≤ (M.from s).prob (opt s) + ε) :
    M.Vmax M.s₀ ≤ M.prob (devPolicy τ π opt) + M.isafety (histOf π τ) (π τ) +
      (τ.length + 1) * ε := by
  classical
  set ρ := devPolicy τ π opt
  have hagree : ∀ τ', τ' <:+ τ → ρ τ' = π τ' := fun τ' h => devPolicy_of_suffix h
  have hoff : ∀ τ', τ' <:+ τ → ∀ b s, ¬ (b, s) :: τ' <:+ τ →
      M.Vmax s ≤ M.reach ρ ((b, s) :: τ') + ε := by
    intro τ' h b s hc
    rw [M.reach_shift, shift_devPolicy h hc]
    simpa using hopt s
  let iS : FinPath S Act → ℝ≥0∞ := fun τ => match τ with
    | [] => 0
    | (_, _) :: τ' => M.isafety (histOf π τ') (π τ')
  have hsplit : ∀ τ', M.isafety (histOf π τ') (π τ') = iS τ' + M.histPr (histOf π τ') *
      (M.Vmax (M.last τ') - M.Qmax (M.last τ') (π τ')) := by
    intro τ'
    cases τ' with
    | nil => simp [iS, histOf, MDP.isafety, MDP.histPr]
    | cons x τ'' => obtain ⟨a, s⟩ := x; rfl
  have hPr : ∀ a s' τ', M.histPr (histOf π ((a, s') :: τ')) =
      M.histPr (histOf π τ') * (π τ' a * M.P (M.last τ') a s') := by
    intro a s' τ'
    simp only [histOf, MDP.histPr, path_histOf, mul_assoc]
  have hH1 : ∀ τ', M.histPr (histOf π τ') ≤ 1 := fun τ' => by
    rw [M.histPr_histOf]; exact M.pathPr_le_one π τ'
  -- the shortfall at `τ'` against `Q_max`
  have hshort : ∀ τ', τ' <:+ τ → M.Vmax (M.last τ') - M.reach ρ τ' ≤
      (M.Vmax (M.last τ') - M.Qmax (M.last τ') (π τ')) + ε + ∑ b, π τ' b *
        ∑ s, M.P (M.last τ') b s *
          (if (b, s) :: τ' <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ') else 0) := by
    intro τ' h
    by_cases hb : M.last τ' ∈ M.bad
    · rw [M.reach_eq, if_pos hb, M.Vmax_bad hb, tsub_self]; exact zero_le
    have hQ := M.Qmax_le_step τ τ' ρ ε hb (hoff τ' h)
    rw [hagree τ' h] at hQ
    calc M.Vmax (M.last τ') - M.reach ρ τ'
        ≤ (M.Vmax (M.last τ') - M.Qmax (M.last τ') (π τ')) +
          (M.Qmax (M.last τ') (π τ') - M.reach ρ τ') := tsub_le_tsub_add_tsub
      _ ≤ _ := by
        rw [add_assoc]
        gcongr
        rw [tsub_le_iff_left, ← add_assoc]
        convert hQ using 3
  -- telescoping along the prefixes of `τ`
  have C : ∀ τ', τ' <:+ τ → M.Vmax M.s₀ ≤ M.prob ρ + iS τ' + M.histPr (histOf π τ') *
      (M.Vmax (M.last τ') - M.reach ρ τ') + τ'.length * ε := by
    intro τ'
    induction τ' with
    | nil =>
      intro _
      simp only [iS, add_zero, histOf, MDP.histPr, one_mul, MDP.last_nil, List.length_nil,
        Nat.cast_zero, zero_mul]
      exact le_add_tsub
    | cons x τ' ih =>
      obtain ⟨a, s'⟩ := x
      intro h
      have hτ' : τ' <:+ τ := (List.suffix_cons _ _).trans h
      refine (ih hτ').trans ?_
      have hsum : ∑ b, π τ' b * ∑ s, M.P (M.last τ') b s *
          (if (b, s) :: τ' <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ') else 0) =
          π τ' a * (M.P (M.last τ') a s' * (M.Vmax s' - M.reach ρ ((a, s') :: τ'))) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single s']
          · rw [if_pos h]
          · intro s _ hs
            rw [if_neg]; · simp
            intro h'; exact hs (Prod.mk.inj (suffix_eq_of_cons h' h)).2
          · simp
        · intro b _ hb
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
          rw [if_neg]; · simp
          intro h'; exact hb (Prod.mk.inj (suffix_eq_of_cons h' h)).1
        · simp
      have hs := hshort τ' hτ'
      rw [hsum] at hs
      show _ ≤ M.prob ρ + M.isafety (histOf π τ') (π τ') + M.histPr (histOf π ((a, s') :: τ')) *
        (M.Vmax s' - M.reach ρ ((a, s') :: τ')) + ((τ'.length + 1 : ℕ) : ℝ≥0∞) * ε
      rw [hsplit τ', hPr]
      set H := M.histPr (histOf π τ')
      calc M.prob ρ + iS τ' + H * (M.Vmax (M.last τ') - M.reach ρ τ') + τ'.length * ε
          ≤ M.prob ρ + iS τ' + H * ((M.Vmax (M.last τ') - M.Qmax (M.last τ') (π τ')) + ε +
              π τ' a * (M.P (M.last τ') a s' * (M.Vmax s' - M.reach ρ ((a, s') :: τ')))) +
              τ'.length * ε := by gcongr
        _ ≤ M.prob ρ + iS τ' + (H * (M.Vmax (M.last τ') - M.Qmax (M.last τ') (π τ')) + ε +
              H * (π τ' a * M.P (M.last τ') a s') *
                (M.Vmax s' - M.reach ρ ((a, s') :: τ'))) + τ'.length * ε := by
            have e : H * (π τ' a * (M.P (M.last τ') a s' * (M.Vmax s' - M.reach ρ ((a, s') :: τ'))))
                = H * (π τ' a * M.P (M.last τ') a s') *
                  (M.Vmax s' - M.reach ρ ((a, s') :: τ')) := by
              ring
            have e2 : H * ε ≤ ε := mul_le_of_le_one_left' (hH1 τ')
            rw [mul_add, mul_add, e]
            gcongr
        _ = _ := by push_cast; ring
  have hfin := C τ List.suffix_rfl
  have hlast := hshort τ List.suffix_rfl
  have hzero : ∑ b, π τ b * ∑ s, M.P (M.last τ) b s *
      (if (b, s) :: τ <:+ τ then M.Vmax s - M.reach ρ ((b, s) :: τ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
    rw [if_neg]; · simp
    intro h'; have := h'.length_le; simp at this
  rw [hzero, add_zero] at hlast
  refine hfin.trans ?_
  rw [hsplit τ]
  set H := M.histPr (histOf π τ)
  calc M.prob ρ + iS τ + H * (M.Vmax (M.last τ) - M.reach ρ τ) + τ.length * ε
      ≤ M.prob ρ + iS τ + H * ((M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) + ε) +
          τ.length * ε := by gcongr
    _ ≤ M.prob ρ + iS τ + (H * (M.Vmax (M.last τ) - M.Qmax (M.last τ) (π τ)) + ε) +
          τ.length * ε := by
        rw [mul_add]; gcongr; exact mul_le_of_le_one_left' (hH1 τ)
    _ = _ := by ring

/-- If the incurred safety at `(h_τ, π(τ))` is below `V_max(s₀) - ν`, some policy agreeing with
`π` on all prefixes of `τ` is unsafe. -/
theorem MDP.exists_unsafe_of_isafety (habs : M.BadAbsorbing) {ν : ℝ≥0∞} (π : Policy S Act)
    (τ : FinPath S Act) (h : M.isafety (histOf π τ) (π τ) + ν < M.Vmax M.s₀) :
    ∃ ρ, ρ ∉ M.Safe ν ∧ ∀ τ', τ' <:+ τ → ρ τ' = π τ' := by
  set I := M.isafety (histOf π τ) (π τ)
  set δ := M.Vmax M.s₀ - (I + ν)
  have hδ : δ ≠ 0 := (tsub_pos_of_lt h).ne'
  have hn : ((τ.length + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt
    (ENNReal.div_pos hδ (ENNReal.natCast_ne_top (τ.length + 1))).ne'
  set ε : ℝ≥0∞ := (m : ℝ≥0∞)⁻¹
  have hε : ε ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m)
  have hεδ : ((τ.length + 1 : ℕ) : ℝ≥0∞) * ε < δ := by
    rw [mul_comm]; exact ENNReal.mul_lt_of_lt_div hm
  choose opt hopt using fun s => M.exists_eps_max s hε
  refine ⟨devPolicy τ π opt, fun hs => ?_, fun τ' h => devPolicy_of_suffix h⟩
  have hb := M.Vmax_le_dev habs π τ opt hopt
  have hs' : M.prob (devPolicy τ π opt) ≤ ν := hs
  have hIt : I + ν ≠ ⊤ := ne_top_of_lt h
  have : M.Vmax M.s₀ < M.Vmax M.s₀ := by
    calc M.Vmax M.s₀ ≤ M.prob (devPolicy τ π opt) + I + (τ.length + 1) * ε := hb
      _ ≤ ν + I + ((τ.length + 1 : ℕ) : ℝ≥0∞) * ε := by push_cast; gcongr
      _ = (I + ν) + ((τ.length + 1 : ℕ) : ℝ≥0∞) * ε := by ring
      _ < (I + ν) + δ := ENNReal.add_lt_add_left hIt hεδ
      _ = M.Vmax M.s₀ := add_tsub_cancel_of_le h.le
  exact lt_irrefl _ this

/-- **Theorem 4, pessimistic (P−), fixed.** At the first point `τ` where `σ_pess` changes `π`
(so far the shielded history coincides with `π`'s own), some unsafe policy agrees with `π` on all
prefixes of `τ`. (The paper's (P−) fails at later interventions: `PessCounter`.) -/
theorem MDP.pess_weakPermissive_first (habs : M.BadAbsorbing) (ν : ℝ≥0∞) (π : Policy S Act)
    (τ : FinPath S Act)
    (hpre : ∀ τ', τ' <:+ τ → τ'.length < τ.length → (M.pessShield ν).T π τ' = π τ')
    (hne : (M.pessShield ν).T π τ ≠ π τ) :
    ∃ πu, πu ∉ M.Safe ν ∧ ∀ τ', τ' <:+ τ → πu τ' = π τ' := by
  have hh : (M.pessShield ν).hist π τ = histOf π τ := by
    rw [Shield.hist_eq_histOf]; exact histOf_congr' hpre
  have hblock : ¬ (M.Vmax M.s₀ - ν ≤ M.isafety (histOf π τ) (π τ)) := by
    intro hc
    apply hne
    show (M.pessShield ν) ((M.pessShield ν).hist π τ) (π τ) = π τ
    rw [hh]; unfold MDP.pessShield; rw [if_pos hc]
  exact M.exists_unsafe_of_isafety habs π τ (lt_tsub_iff_right.1 (not_le.1 hblock))

/-- (P−), corrected: blocking at `τ` is only allowed if some unsafe policy is consistent with
what the shield observes there — the *shielded* choices `T(π)` before `τ` and the proposed
choice `π(τ)` at `τ`. -/
def WeakPermissive' (σ : Shield S Act) (ν : ℝ≥0∞) : Prop :=
  ∀ π τ, σ.T π τ ≠ π τ → ∃ πu ∉ M.Safe ν,
    πu τ = π τ ∧ ∀ τ', τ' <:+ τ → τ'.length < τ.length → πu τ' = σ.T π τ'

omit [Fintype S] [Fintype Act] [Nonempty Act] in
/-- The policy the shield observes at `τ`: shielded before `τ`, proposed at `τ`. -/
noncomputable def obsPolicy (σ : Shield S Act) (π : Policy S Act) (τ : FinPath S Act) :
    Policy S Act := by
  classical exact fun τ' => if τ' = τ then π τ else σ.T π τ'

omit [Fintype S] [Fintype Act] [Nonempty Act] in
lemma obsPolicy_self (σ : Shield S Act) (π : Policy S Act) (τ : FinPath S Act) :
    obsPolicy σ π τ τ = π τ := by
  simp [obsPolicy]

omit [Fintype S] [Fintype Act] [Nonempty Act] in
lemma obsPolicy_pre (σ : Shield S Act) (π : Policy S Act) {τ τ' : FinPath S Act}
    (hl : τ'.length < τ.length) : obsPolicy σ π τ τ' = σ.T π τ' := by
  simp only [obsPolicy]; exact if_neg (by rintro rfl; omega)

/-- **Theorem 4, pessimistic (P−)**, with the corrected definition of (P−). -/
theorem MDP.pessShield_weakPermissive' (habs : M.BadAbsorbing) (ν : ℝ≥0∞) :
    WeakPermissive' M (M.pessShield ν) ν := by
  classical
  intro π τ hne
  obtain ⟨π', hτ, hpre⟩ : ∃ π' : Policy S Act, π' τ = π τ ∧
      ∀ τ', τ'.length < τ.length → π' τ' = (M.pessShield ν).T π τ' :=
    ⟨_, obsPolicy_self _ π τ, fun _ => obsPolicy_pre _ π⟩
  have hh : (M.pessShield ν).hist π τ = histOf π' τ := by
    rw [Shield.hist_eq_histOf]
    exact histOf_congr' fun τ' _ hl => (hpre τ' hl).symm
  have hblock : ¬ (M.Vmax M.s₀ - ν ≤ M.isafety (histOf π' τ) (π' τ)) := by
    intro hc
    apply hne
    show (M.pessShield ν) ((M.pessShield ν).hist π τ) (π τ) = π τ
    rw [hh, ← hτ]; unfold MDP.pessShield; rw [if_pos hc]
  obtain ⟨πu, hu, hag⟩ :=
    M.exists_unsafe_of_isafety habs π' τ (lt_tsub_iff_right.1 (not_le.1 hblock))
  exact ⟨πu, hu, (hag τ List.suffix_rfl).trans hτ,
    fun τ' h hl => (hag τ' h).trans (hpre τ' hl)⟩

/-- **Lemma 4** with the corrected (P−): (P+) implies (P−') for idempotent shields (e.g.
canonical shields and `safeShieldAS`). -/
theorem weakPermissive'_of_strongPermissive {σ : Shield S Act} {ν : ℝ≥0∞}
    (idem : ∀ h d, σ h (σ h d) = σ h d) (hP : StrongPermissive M σ ν) :
    WeakPermissive' M σ ν := by
  intro π τ hne
  obtain ⟨π', hτ, hpre⟩ : ∃ π' : Policy S Act, π' τ = π τ ∧
      ∀ τ', τ'.length < τ.length → π' τ' = σ.T π τ' :=
    ⟨_, obsPolicy_self σ π τ, fun _ => obsPolicy_pre σ π⟩
  have hhist : ∀ τ', τ' <:+ τ → σ.hist π' τ' = σ.hist π τ' := by
    intro τ'
    induction τ' with
    | nil => intro _; rfl
    | cons x τ₀ ih =>
      obtain ⟨a, s⟩ := x
      intro h
      have h₀ : τ₀ <:+ τ := (List.suffix_cons _ _).trans h
      show (σ (σ.hist π' τ₀) (π' τ₀), a, s) :: σ.hist π' τ₀ =
        (σ (σ.hist π τ₀) (π τ₀), a, s) :: σ.hist π τ₀
      rw [ih h₀, hpre τ₀ (by have := h.length_le; simp at this; omega)]
      show (σ (σ.hist π τ₀) (σ (σ.hist π τ₀) (π τ₀)), a, s) :: _ = _
      rw [idem]
  have hnot : π' ∉ σ.Allow := fun hA => hne (by
    have := congrFun hA τ
    show σ (σ.hist π τ) (π τ) = π τ
    rw [← hhist τ List.suffix_rfl, ← hτ]; exact this)
  exact ⟨π', fun hs => hnot (hP hs), hτ, fun τ' _ hl => hpre τ' hl⟩

end ProbShields
