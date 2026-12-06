/-
Lemma 9: the join `σ_J` of the point shields of a finite set `J` of history-choice pairs is safe
iff the value `V_J(s₀) ≤ ν` (Def. 13).

`J'` (`MDP.closeJ`) adds all prefix pairs. The recursive value of Def. 13 is computed with fuel
`N - |h|`, where `N` exceeds the length of every history in `J'`; beyond that it is `V_min`.
-/
import ProbShields.Constructed

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- The prefix pairs `(h', d')` of a history (`h' d'` a prefix of `h`). -/
def prefixPairs : Hist S Act → List (Hist S Act × PMF Act)
  | [] => []
  | (e, _, _) :: x => (x, e) :: prefixPairs x

lemma mem_prefixPairs {x : Hist S Act} {e : PMF Act} :
    ∀ {h : Hist S Act}, (x, e) ∈ prefixPairs h ↔ ∃ a s, (e, a, s) :: x <:+ h
  | [] => by simp [prefixPairs]
  | (e', a', s') :: h => by
    rw [prefixPairs, List.mem_cons, mem_prefixPairs]
    constructor
    · rintro (he | ⟨a, s, hs⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨a', s', List.suffix_rfl⟩
      · exact ⟨a, s, hs.trans (List.suffix_cons _ _)⟩
    · rintro ⟨a, s, hs⟩
      rcases List.suffix_cons_iff.1 hs with he | hs'
      · simp only [List.cons.injEq, Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
        exact Or.inl rfl
      · exact Or.inr ⟨a, s, hs'⟩

/-- `J'`: `J` together with all prefix pairs. -/
noncomputable def MDP.closeJ (J : Finset (Hist S Act × PMF Act)) :
    Finset (Hist S Act × PMF Act) :=
  open Classical in J ∪ J.biUnion fun q => (prefixPairs q.1).toFinset

lemma mem_closeJ {J : Finset (Hist S Act × PMF Act)} {x : Hist S Act} {e : PMF Act} :
    (x, e) ∈ MDP.closeJ J ↔ ∃ q ∈ J, OnPath q.1 q.2 x e := by
  classical
  simp only [MDP.closeJ, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
    mem_prefixPairs, OnPath]
  constructor
  · rintro (h | ⟨q, hq, h⟩)
    · exact ⟨(x, e), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨q, hq, Or.inr h⟩
  · rintro ⟨q, hq, ⟨rfl, rfl⟩ | h⟩
    · exact Or.inl hq
    · exact Or.inr ⟨q, hq, h⟩

lemma closeJ_prefix {J : Finset (Hist S Act × PMF Act)} {x : Hist S Act} {e d' : PMF Act}
    {a : Act} {s : S} (h : ((e, a, s) :: x, d') ∈ MDP.closeJ J) : (x, e) ∈ MDP.closeJ J := by
  obtain ⟨q, hq, hon⟩ := mem_closeJ.1 h
  refine mem_closeJ.2 ⟨q, hq, Or.inr ⟨a, s, ?_⟩⟩
  rcases hon with ⟨e1, -⟩ | ⟨a', s', hs⟩
  · rw [e1]
  · exact (List.suffix_cons _ _).trans hs

/-- The join of the point shields of `J`. -/
noncomputable def MDP.pointSet (J : Finset (Hist S Act × PMF Act)) : Set (CShield M.projSafe) :=
  (fun q => M.point q.1 q.2) '' (J : Set (Hist S Act × PMF Act))

noncomputable def MDP.joinJ (J : Finset (Hist S Act × PMF Act)) : CShield M.projSafe :=
  CShield.sSup' M.projSafe_idem (M.pointSet J)

lemma MDP.joinJ_keep {J : Finset (Hist S Act × PMF Act)} {x : Hist S Act} {e : PMF Act}
    (h : (x, e) ∈ MDP.closeJ J) : (M.joinJ J).1 x e = e := by
  classical
  obtain ⟨q, hq, hon⟩ := mem_closeJ.1 h
  change sSupShield _ x e = e
  unfold sSupShield
  refine if_pos ⟨M.point q.1 q.2, ⟨q, hq, rfl⟩, ?_⟩
  change M.pointShield q.1 q.2 x e = e
  unfold MDP.pointShield; rw [if_pos hon]

lemma MDP.joinJ_kept {J : Finset (Hist S Act × PMF Act)} {x : Hist S Act} {e : PMF Act}
    (k : (M.joinJ J).1 x e = e) : (x, e) ∈ MDP.closeJ J ∨ M.projSafe x e = e := by
  classical
  change sSupShield _ x e = e at k
  unfold sSupShield at k
  split_ifs at k with hex
  · obtain ⟨σ, ⟨q, hq, rfl⟩, kσ⟩ := hex
    change M.pointShield q.1 q.2 x e = e at kσ
    unfold MDP.pointShield at kσ
    split_ifs at kσ with hon
    · exact Or.inl (mem_closeJ.2 ⟨q, hq, hon⟩)
    · exact Or.inr kσ
  · exact Or.inr k

/-- The value of Def. 13 with fuel. -/
noncomputable def MDP.Vf (Jc : Finset (Hist S Act × PMF Act)) : ℕ → Hist S Act → ℝ≥0∞
  | 0, x => M.Vmin (M.last (Hist.path x))
  | n + 1, x => max (M.Vmin (M.last (Hist.path x)))
      (Jc.sup fun q => ⨆ _ : q.1 = x,
        ∑ α, q.2 α * ∑ s', M.P (M.last (Hist.path x)) α s' * MDP.Vf Jc n ((q.2, α, s') :: x))

/-- `V_J(h)` (Def. 13), for a bound `N` on the history lengths in `J'`. -/
noncomputable def MDP.VJ (Jc : Finset (Hist S Act × PMF Act)) (N : ℕ) (x : Hist S Act) :
    ℝ≥0∞ :=
  M.Vf Jc (N - x.length) x

/-- `Q_J(h, d)`. -/
noncomputable def MDP.QJ (Jc : Finset (Hist S Act × PMF Act)) (N : ℕ) (x : Hist S Act)
    (d : PMF Act) : ℝ≥0∞ :=
  ∑ α, d α * ∑ s', M.P (M.last (Hist.path x)) α s' * M.VJ Jc N ((d, α, s') :: x)

section values
variable {Jc : Finset (Hist S Act × PMF Act)} {N : ℕ}

lemma MDP.VJ_unfold {x : Hist S Act} (hx : x.length < N) :
    M.VJ Jc N x = max (M.Vmin (M.last (Hist.path x)))
      (Jc.sup fun q => ⨆ _ : q.1 = x, M.QJ Jc N x q.2) := by
  obtain ⟨k, hk⟩ : ∃ k, N - x.length = k + 1 := ⟨N - x.length - 1, by omega⟩
  have hk' : ∀ d α s', N - ((d, α, s') :: x).length = k := fun _ _ _ => by simp; omega
  simp only [MDP.VJ, MDP.QJ, hk, hk', MDP.Vf]

lemma MDP.Vmin_le_Vf (n : ℕ) (x : Hist S Act) : M.Vmin (M.last (Hist.path x)) ≤ M.Vf Jc n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

lemma MDP.Vmin_le_VJ (x : Hist S Act) : M.Vmin (M.last (Hist.path x)) ≤ M.VJ Jc N x :=
  M.Vmin_le_Vf _ x

lemma MDP.Vf_le_one : ∀ (n : ℕ) (x : Hist S Act), M.Vf Jc n x ≤ 1
  | 0, x => M.Vmin_le_one _
  | n + 1, x => by
    refine max_le (M.Vmin_le_one _) (Finset.sup_le fun q _ => iSup_le fun _ => ?_)
    calc ∑ α, q.2 α * ∑ s', M.P (M.last (Hist.path x)) α s' * M.Vf Jc n ((q.2, α, s') :: x)
        ≤ ∑ α, q.2 α * ∑ s', M.P (M.last (Hist.path x)) α s' * 1 := by
          gcongr with α _ s' _; exact MDP.Vf_le_one n _
      _ = 1 := by simp [pmf_sum_one]

lemma MDP.VJ_le_one (x : Hist S Act) : M.VJ Jc N x ≤ 1 := M.Vf_le_one _ x

lemma MDP.VJ_of_not_mem {x : Hist S Act} (h : ∀ d, (x, d) ∉ Jc) :
    M.VJ Jc N x = M.Vmin (M.last (Hist.path x)) := by
  by_cases hx : x.length < N
  · rw [M.VJ_unfold hx]
    have : (Jc.sup fun q => ⨆ _ : q.1 = x, M.QJ Jc N x q.2) = 0 :=
      (Finset.sup_eq_bot_iff _ _).2 fun q hq => iSup_eq_bot.2 fun e => absurd (e ▸ hq) (h q.2)
    rw [this]
    exact max_eq_left bot_le
  · simp only [MDP.VJ, show N - x.length = 0 by omega, MDP.Vf]

lemma MDP.QJ_le_VJ {x : Hist S Act} {d : PMF Act} (hx : x.length < N) (h : (x, d) ∈ Jc) :
    M.QJ Jc N x d ≤ M.VJ Jc N x := by
  rw [M.VJ_unfold hx]
  refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (f := fun q => ⨆ _ : q.1 = x,
    M.QJ Jc N x q.2) h))
  exact le_iSup (fun _ : (x, d).1 = x => M.QJ Jc N x (x, d).2) rfl

/-- If `V_J(h)` is not attained by a pair of `J'`, it is `V_min`. -/
lemma MDP.VJ_cases (x : Hist S Act) :
    M.VJ Jc N x = M.Vmin (M.last (Hist.path x)) ∨
      ∃ d, (x, d) ∈ Jc ∧ M.VJ Jc N x = M.QJ Jc N x d := by
  classical
  by_cases hx : x.length < N
  · have hu := M.VJ_unfold (Jc := Jc) hx
    rcases le_total (Jc.sup fun q => ⨆ _ : q.1 = x, M.QJ Jc N x q.2)
        (M.Vmin (M.last (Hist.path x))) with h | h
    · exact Or.inl (hu.trans (max_eq_left h))
    · by_cases hne : Jc.Nonempty
      · obtain ⟨q, hq, e⟩ := Finset.exists_mem_eq_sup _ hne
          fun q => ⨆ _ : q.1 = x, M.QJ Jc N x q.2
        by_cases hqx : q.1 = x
        · right
          refine ⟨q.2, by rw [← hqx]; exact hq, ?_⟩
          rw [hu, max_eq_right h, e, iSup_pos hqx]
        · left
          rw [hu, e, iSup_neg hqx]
          exact max_eq_left bot_le
      · left
        rw [hu, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sup_empty]
        exact max_eq_left bot_le
  · left; simp only [MDP.VJ, show N - x.length = 0 by omega, MDP.Vf]

end values

lemma length_histOf (π : Policy S Act) : ∀ τ : FinPath S Act, (histOf π τ).length = τ.length
  | [] => rfl
  | (_, _) :: τ => by simp [histOf, length_histOf π τ]

/-- A bound on the history lengths in `J'`. -/
noncomputable def lenBound (J : Finset (Hist S Act × PMF Act)) : ℕ :=
  (MDP.closeJ J).sup (fun q => q.1.length) + 1

lemma lt_lenBound {J : Finset (Hist S Act × PMF Act)} {q : Hist S Act × PMF Act}
    (h : q ∈ MDP.closeJ J) : q.1.length < lenBound J :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Hist S Act × PMF Act => q.1.length) h)

/-- **Lemma 9.** The join of the point shields of `J` is safe iff `V_J(s₀) ≤ ν`. -/
theorem MDP.joinJ_safe_iff (ν : ℝ≥0∞) (J : Finset (Hist S Act × PMF Act)) :
    StrongSafe M (M.joinJ J).1 ν ↔ M.VJ (MDP.closeJ J) (lenBound J) [] ≤ ν := by
  classical
  set Jc := MDP.closeJ J with hJc
  set N := lenBound J with hNdef
  have hN : ∀ x d, (x, d) ∈ Jc → x.length < N := fun x d h => lt_lenBound h
  constructor
  · intro hsafe
    by_contra hgt
    have hgt' : ν < M.VJ Jc N [] := not_le.1 hgt
    let c : Hist S Act → PMF Act := fun x =>
      if h : ∃ d, (x, d) ∈ Jc ∧ M.VJ Jc N x = M.QJ Jc N x d then h.choose
      else restrict (PMF.pure (Classical.arbitrary Act)) (M.ActSafe (M.last (Hist.path x)))
    let μ : Shield S Act := fun x _ => c x
    let π₀ : Policy S Act := fun _ => PMF.pure (Classical.arbitrary Act)
    let πs : Policy S Act := μ.T π₀
    have hπs : ∀ τ, πs τ = c (histOf πs τ) := fun τ => by
      show μ (μ.hist π₀ τ) (π₀ τ) = c (histOf (μ.T π₀) τ)
      rw [Shield.hist_eq_histOf]
    have hallow : πs ∈ (M.joinJ J).1.Allow := by
      rw [Shield.mem_allow_iff]; intro τ
      rw [hπs τ]
      generalize histOf πs τ = x
      simp only [c]
      split_ifs with h
      · exact M.joinJ_keep h.choose_spec.1
      · have he : M.projSafe x (restrict (PMF.pure (Classical.arbitrary Act))
            (M.ActSafe (M.last (Hist.path x)))) = restrict (PMF.pure (Classical.arbitrary Act))
            (M.ActSafe (M.last (Hist.path x))) := restrict_idem _ _
        exact ((M.joinJ J).2.mem _ _).elim id fun h => h.trans he
    have hlow : ∀ k τ, N - τ.length = k → M.VJ Jc N (histOf πs τ) ≤ M.reach πs τ := by
      intro k
      induction k with
      | zero =>
        intro τ hk
        rw [M.VJ_of_not_mem fun d hd => by
          have := hN _ _ hd; rw [length_histOf] at this; omega]
        simpa using M.Vmin_le_reach πs τ
      | succ k ih =>
        intro τ hk
        by_cases hb : M.last τ ∈ M.bad
        · rw [M.reach_eq, if_pos hb]; exact M.VJ_le_one _
        rcases M.VJ_cases (Jc := Jc) (N := N) (histOf πs τ) with e | ⟨d, hd, e⟩
        · rw [e]; simpa using M.Vmin_le_reach πs τ
        have hex : ∃ d, (histOf πs τ, d) ∈ Jc ∧
            M.VJ Jc N (histOf πs τ) = M.QJ Jc N (histOf πs τ) d := ⟨d, hd, e⟩
        have hc : πs τ = hex.choose := by rw [hπs τ]; simp only [c, dif_pos hex]
        obtain ⟨-, e'⟩ := hex.choose_spec
        rw [e', MDP.QJ, M.reach_eq πs τ, if_neg hb, ← hc]
        simp only [path_histOf]
        gcongr with α _ s' _
        have := ih ((α, s') :: τ) (by simp; omega)
        exact this
    have h0 : M.VJ Jc N [] ≤ M.prob πs := hlow _ [] rfl
    have h1 : M.prob πs ≤ ν := (M.strongSafe_iff_allow ν (M.joinJ J).2).1 hsafe hallow
    exact absurd (hgt'.trans_le (h0.trans h1)) (lt_irrefl _)
  · intro hV
    rw [M.strongSafe_iff_allow ν (M.joinJ J).2]
    intro ρ hρ
    have hk := (Shield.mem_allow_iff _).1 hρ
    have hsuper : ∀ τ, (if M.last τ ∈ M.bad then 1 else
        ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * M.VJ Jc N (histOf ρ ((b, s') :: τ))) ≤
          M.VJ Jc N (histOf ρ τ) := by
      intro τ
      have hlo := M.Vmin_le_VJ (Jc := Jc) (N := N) (histOf ρ τ)
      simp only [path_histOf] at hlo
      by_cases hb : M.last τ ∈ M.bad
      · rw [if_pos hb]; rwa [M.Vmin_bad hb] at hlo
      rw [if_neg hb]
      by_cases hin : (histOf ρ τ, ρ τ) ∈ Jc
      · refine le_trans (le_of_eq ?_) (M.QJ_le_VJ (hN _ _ hin) hin)
        simp only [MDP.QJ, path_histOf]
        rfl
      · have hproj := (M.joinJ_kept (hk τ)).resolve_left hin
        have hs : (ρ τ).support ⊆ M.ActSafe (M.last τ) := by
          have := M.support_of_proj (x := histOf ρ τ) hproj (by simpa using hb)
          simpa using this
        have hchild : ∀ b s', M.VJ Jc N (histOf ρ ((b, s') :: τ)) = M.Vmin s' := fun b s' => by
          rw [show histOf ρ ((b, s') :: τ) = (ρ τ, b, s') :: histOf ρ τ from rfl,
            M.VJ_of_not_mem fun d hd => hin (closeJ_prefix hd)]
          rfl
        simp only [hchild]
        rw [M.sum_safe_Vmin hs]
        exact hlo
    exact (M.reach_le_of_super ρ (fun τ => M.VJ Jc N (histOf ρ τ)) hsuper []).trans hV

end ProbShields
