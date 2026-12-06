/-
Section 6.2: point shields (Def. 12), safe extension (Def. 14), constructed shields (Def. 15),
and Theorem 8: a constructed shield agrees with some saturated shield on all pairs used in its
construction. Also: `σ_Safe` is strongly safe whenever `V_min(s₀) ≤ ν`, so constructed shields
are safe.
-/
import ProbShields.Thm7

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- `σ_Safe` (as the canonical shield `proj`) is strongly safe for every `ν ≥ V_min(s₀)`. -/
theorem MDP.safeShield_strongSafe' (ν : ℝ≥0∞) (hν : M.Vmin M.s₀ ≤ ν) :
    StrongSafe M M.safeShield ν := by
  intro π
  set ρ := M.safeShield.T π
  have hρ : ρ ∈ M.safeShield.Allow :=
    (canonical_proj (proj := M.projSafe)).T_mem_allow M.projSafe M.projSafe_idem π
  have hk := (Shield.mem_allow_iff _).1 hρ
  have hsuper : ∀ τ, (if M.last τ ∈ M.bad then 1 else
      ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * M.Vmin (M.last ((b, s') :: τ))) ≤
        M.Vmin (M.last τ) := by
    intro τ
    by_cases hb : M.last τ ∈ M.bad
    · rw [if_pos hb, M.Vmin_bad hb]
    rw [if_neg hb]
    have hs : (ρ τ).support ⊆ M.ActSafe (M.last τ) := by
      have := M.support_of_proj (x := histOf ρ τ) (hk τ) (by simpa using hb)
      simpa using this
    simp only [MDP.last_cons]
    exact (M.sum_safe_Vmin hs).le
  exact (M.reach_le_of_super ρ (fun τ => M.Vmin (M.last τ)) hsuper []).trans hν

/-- `(x, e)` lies on the history-choice sequence `h · d`. -/
def OnPath (h : Hist S Act) (d : PMF Act) (x : Hist S Act) (e : PMF Act) : Prop :=
  (x = h ∧ e = d) ∨ ∃ a s, (e, a, s) :: x <:+ h

/-- **Def. 12.** The point shield on `(h, d)`. -/
noncomputable def MDP.pointShield (h : Hist S Act) (d : PMF Act) : Shield S Act := fun x e =>
  open Classical in if OnPath h d x e then e else M.projSafe x e

lemma Consistent.of_suffix {π : Policy S Act} :
    ∀ {h x : Hist S Act}, Consistent h π → x <:+ h → Consistent x π
  | [], x, _, hx => by rw [List.suffix_nil.1 hx]; trivial
  | (d, a, s) :: h, x, hc, hx => by
    rcases List.suffix_cons_iff.1 hx with rfl | hx'
    · exact hc
    · exact Consistent.of_suffix hc.2 hx'

lemma histOf_suffix (π : Policy S Act) {τ₁ τ₂ : FinPath S Act} (h : τ₁ <:+ τ₂) :
    histOf π τ₁ <:+ histOf π τ₂ := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact List.suffix_rfl
  | cons x l ih =>
    obtain ⟨a, s⟩ := x
    exact ih.trans (List.suffix_cons _ _)

lemma exists_cons_suffix {τ p : FinPath S Act} (h : τ <:+ p) (hne : τ ≠ p) :
    ∃ x, x :: τ <:+ p := by
  obtain ⟨l, rfl⟩ := h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
  · exact absurd rfl hne
  · exact ⟨x, ⟨l', by simp⟩⟩

lemma MDP.canonical_point (h : Hist S Act) (d : PMF Act) :
    Canonical M.projSafe (M.pointShield h d) := by
  classical
  obtain ⟨πh, hπh⟩ := exists_consistent h
  set p := Hist.path h with hp
  -- the witness: follow `h`, play `d` at `path h`, safe choices elsewhere
  set ψ := follow p (splice p d M.safeChoice πh) M.safeChoice with hψ
  have hψpre : ∀ τ, τ <:+ p → τ ≠ p → ψ τ = πh τ := fun τ h1 h2 => by
    rw [hψ, follow, if_pos h1, splice_out fun h3 => h2 (h1.eq_of_length_le h3.length_le)]
  have hcons : Consistent h ψ := Consistent.congr (fun τ h1 hl =>
    (hψpre τ h1 fun e => by rw [e, ← hp] at hl; omega).symm) hπh
  have hhist : ∀ τ, τ <:+ p → histOf ψ τ = histOf πh τ := fun τ h1 =>
    histOf_congr' fun τ' h' hl => hψpre τ' (h'.trans h1) fun e => by
      have := h1.length_le; rw [e] at hl; omega
  have hkeep_proj : ∀ x e, M.projSafe x e = e → M.pointShield h d x e = e := fun x e he => by
    unfold MDP.pointShield; split_ifs
    · rfl
    · exact he
  have hallow : ψ ∈ (M.pointShield h d).Allow := by
    rw [Shield.mem_allow_iff]; intro τ
    by_cases h1 : τ <:+ p
    · by_cases h2 : τ = p
      · have e1 : histOf ψ τ = h := by rw [hhist τ h1, h2, hp]; exact hπh.eq_histOf.symm
        have e2 : ψ τ = d := by rw [hψ, follow, if_pos h1, h2, splice_self]
        unfold MDP.pointShield; rw [if_pos (show OnPath h d _ _ from Or.inl ⟨e1, e2⟩)]
      · obtain ⟨⟨a, s⟩, hx⟩ := exists_cons_suffix h1 h2
        have hon : OnPath h d (histOf ψ τ) (ψ τ) := by
          refine Or.inr ⟨a, s, ?_⟩
          rw [hhist τ h1, hψpre τ h1 h2]
          have := histOf_suffix πh hx
          rw [show histOf πh p = h from hπh.eq_histOf.symm] at this
          exact this
        unfold MDP.pointShield; rw [if_pos hon]
    · have : ψ τ = M.safeChoice τ := if_neg h1
      rw [this]
      exact hkeep_proj _ _ (by
        simp only [MDP.projSafe, MDP.safeChoice, path_histOf]; exact restrict_idem _ _)
  refine ⟨fun x e => ?_, fun x e hn => ?_⟩
  · unfold MDP.pointShield; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · unfold MDP.pointShield; split_ifs with hon
    · refine absurd ⟨ψ, hallow, ?_⟩ hn
      rcases hon with ⟨rfl, -⟩ | ⟨a, s, hx⟩
      · exact hcons
      · exact Consistent.of_suffix hcons ((List.suffix_cons _ _).trans hx)
    · rfl

/-- The point shield as an element of the lattice. -/
noncomputable def MDP.point (h : Hist S Act) (d : PMF Act) : CShield M.projSafe :=
  ⟨M.pointShield h d, M.canonical_point h d⟩

lemma MDP.point_keeps (h : Hist S Act) (d : PMF Act) : (M.point h d).1 h d = d := by
  show M.pointShield h d h d = d
  unfold MDP.pointShield; rw [if_pos (show OnPath h d h d from Or.inl ⟨rfl, rfl⟩)]

/-- The binary join of canonical shields. -/
noncomputable def MDP.join (σ σ' : CShield M.projSafe) : CShield M.projSafe :=
  CShield.sSup' M.projSafe_idem {σ, σ'}

/-- **Def. 14.** Safe extension. -/
noncomputable def MDP.safeExt (ν : ℝ≥0∞) (σ σ' : CShield M.projSafe) : CShield M.projSafe :=
  open Classical in if StrongSafe M (M.join σ σ').1 ν then M.join σ σ' else σ

/-- **Def. 15.** Constructed shields, starting from `σ` (the paper starts from `σ_Safe`). -/
noncomputable def MDP.construct (ν : ℝ≥0∞) : CShield M.projSafe →
    List (Hist S Act × PMF Act) → CShield M.projSafe
  | σ, [] => σ
  | σ, (h, d) :: J => MDP.construct ν (M.safeExt ν σ (M.point h d)) J

/-- `σ_Safe` as a canonical shield. -/
noncomputable def MDP.safeC : CShield M.projSafe := ⟨fun h d => M.projSafe h d, canonical_proj⟩

lemma MDP.allow_join_left (σ σ' : CShield M.projSafe) : σ.1.Allow ⊆ (M.join σ σ').1.Allow :=
  allow_subset_sSup (Set.mem_insert _ _)

lemma MDP.allow_join_right (σ σ' : CShield M.projSafe) : σ'.1.Allow ⊆ (M.join σ σ').1.Allow :=
  allow_subset_sSup (Set.mem_insert_of_mem _ rfl)

lemma MDP.allow_join_least {σ σ' ρ : CShield M.projSafe} (h₁ : σ.1.Allow ⊆ ρ.1.Allow)
    (h₂ : σ'.1.Allow ⊆ ρ.1.Allow) : (M.join σ σ').1.Allow ⊆ ρ.1.Allow :=
  sSup_allow_least M.projSafe_idem fun τ hτ => by
    rcases hτ with rfl | rfl
    · exact h₁
    · exact h₂

lemma MDP.safe_of_allow_subset {ν : ℝ≥0∞} {σ ρ : CShield M.projSafe}
    (h : σ.1.Allow ⊆ ρ.1.Allow) (hρ : StrongSafe M ρ.1 ν) : StrongSafe M σ.1 ν :=
  (M.strongSafe_iff_allow ν σ.2).2 (h.trans ((M.strongSafe_iff_allow ν ρ.2).1 hρ))

lemma MDP.keep_mono {σ ρ : CShield M.projSafe} (h : σ.1.Allow ⊆ ρ.1.Allow) {x : Hist S Act}
    {e : PMF Act} (he : σ.1 x e = e) : ρ.1 x e = e := by
  rcases (σ.2.fix_iff M.projSafe M.projSafe_idem _ _).1 he with e' | ⟨π, hπ, hc, hd⟩
  · exact (ρ.2.fix_iff M.projSafe M.projSafe_idem _ _).2 (Or.inl e')
  · exact (ρ.2.fix_iff M.projSafe M.projSafe_idem _ _).2 (Or.inr ⟨π, h hπ, hc, hd⟩)

lemma MDP.safeExt_safe {ν : ℝ≥0∞} {σ : CShield M.projSafe} (hσ : StrongSafe M σ.1 ν)
    (σ' : CShield M.projSafe) : StrongSafe M (M.safeExt ν σ σ').1 ν := by
  unfold MDP.safeExt; split_ifs with h
  · exact h
  · exact hσ

lemma MDP.allow_safeExt (ν : ℝ≥0∞) (σ σ' : CShield M.projSafe) :
    σ.1.Allow ⊆ (M.safeExt ν σ σ').1.Allow := by
  unfold MDP.safeExt; split_ifs
  · exact M.allow_join_left σ σ'
  · exact subset_rfl

lemma MDP.construct_safe {ν : ℝ≥0∞} :
    ∀ {σ : CShield M.projSafe} (J : List (Hist S Act × PMF Act)), StrongSafe M σ.1 ν →
      StrongSafe M (M.construct ν σ J).1 ν
  | _, [], h => h
  | _, (_, _) :: J, h => MDP.construct_safe J (M.safeExt_safe h _)

lemma MDP.allow_construct (ν : ℝ≥0∞) :
    ∀ (σ : CShield M.projSafe) (J : List (Hist S Act × PMF Act)),
      σ.1.Allow ⊆ (M.construct ν σ J).1.Allow
  | _, [] => subset_rfl
  | σ, (h, d) :: J => (M.allow_safeExt ν σ _).trans (MDP.allow_construct ν _ J)

/-- Every pair of the construction is either kept, or adding it breaks safety. -/
lemma MDP.construct_dichotomy (ν : ℝ≥0∞) :
    ∀ (σ : CShield M.projSafe) (J : List (Hist S Act × PMF Act)) (h : Hist S Act) (d : PMF Act),
      (h, d) ∈ J → (M.construct ν σ J).1 h d = d ∨
        ¬ StrongSafe M (M.join (M.construct ν σ J) (M.point h d)).1 ν
  | _, [], _, _, hm => absurd hm (List.not_mem_nil)
  | σ, (h₀, d₀) :: J, h, d, hm => by
    classical
    rcases List.mem_cons.1 hm with e | hm'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      show (M.construct ν (M.safeExt ν σ (M.point h d)) J).1 h d = d ∨
        ¬ StrongSafe M (M.join (M.construct ν (M.safeExt ν σ (M.point h d)) J) (M.point h d)).1 ν
      by_cases hs : StrongSafe M (M.join σ (M.point h d)).1 ν
      · left
        have e1 : M.safeExt ν σ (M.point h d) = M.join σ (M.point h d) := by
          unfold MDP.safeExt; rw [if_pos hs]
        rw [e1]
        refine M.keep_mono (M.allow_construct ν _ J) ?_
        exact M.keep_mono (M.allow_join_right σ _) (M.point_keeps h d)
      · right
        intro hs'
        apply hs
        refine M.safe_of_allow_subset ?_ hs'
        refine M.allow_join_least ?_ (M.allow_join_right _ _)
        exact (M.allow_safeExt ν σ _).trans ((M.allow_construct ν _ J).trans
          (M.allow_join_left _ _))
    · exact MDP.construct_dichotomy ν _ J h d hm'

/-- **Theorem 8.** For a constructed shield (from a safe start, e.g. `σ_Safe`), there is a
saturated shield making the same decision on every pair used in the construction. -/
theorem MDP.construct_saturated {ν : ℝ≥0∞} (σ₀ : CShield M.projSafe)
    (h₀ : StrongSafe M σ₀.1 ν) (J : List (Hist S Act × PMF Act)) :
    ∃ σ, M.Saturated ν σ ∧ ∀ h d, (h, d) ∈ J → (M.construct ν σ₀ J).1 h d = σ.1 h d := by
  obtain ⟨σ, hsat, hsub⟩ := M.exists_saturated_ge _ (M.construct_safe J h₀)
  refine ⟨σ, hsat, fun h d hm => ?_⟩
  set C := M.construct ν σ₀ J
  by_cases hk : C.1 h d = d
  · rw [hk, M.keep_mono hsub hk]
  have hunsafe := (M.construct_dichotomy ν σ₀ J h d hm).resolve_left hk
  have hk' : σ.1 h d ≠ d := by
    intro hσ
    rcases (σ.2.fix_iff M.projSafe M.projSafe_idem _ _).1 hσ with e' | ⟨π, hπ, hc, hd⟩
    · rcases C.2.mem h d with e | e
      · exact hk e
      · exact hk (e.trans e')
    · apply hunsafe
      refine M.safe_of_allow_subset (M.allow_join_least hsub ?_) hsat.1
      intro ρ hρ
      rw [Shield.mem_allow_iff] at hρ ⊢
      intro τ
      have e := hρ τ
      change M.pointShield h d _ _ = _ at e
      unfold MDP.pointShield at e
      split_ifs at e with hon
      · rcases hon with ⟨e1, e2⟩ | ⟨a, s, hx⟩
        · rw [e1, e2, ← hd]
          have := (Shield.mem_allow_iff _).1 hπ (Hist.path h)
          rwa [← hc.eq_histOf] at this
        · have hc' := Consistent.of_suffix hc ((List.suffix_cons _ _).trans hx)
          have hc'' : Consistent ((ρ τ, a, s) :: histOf ρ τ) π := Consistent.of_suffix hc hx
          have hpe : ρ τ = π τ := by
            have := hc''.1; rwa [path_histOf] at this
          have := (Shield.mem_allow_iff _).1 hπ τ
          have hx' : histOf π τ = histOf ρ τ := by
            have := hc'.eq_histOf; rw [path_histOf] at this; exact this.symm
          rwa [hx', ← hpe] at this
      · rcases σ.2.mem (histOf ρ τ) (ρ τ) with e' | e'
        · exact e'
        · exact e'.trans e
  rcases C.2.mem h d with e | e
  · exact absurd e hk
  rcases σ.2.mem h d with e' | e'
  · exact absurd e' hk'
  rw [e, e']

/-- Theorem 8 for the paper's construction, starting from `σ_Safe`. -/
theorem MDP.construct_saturated_safe {ν : ℝ≥0∞} (hν : M.Vmin M.s₀ ≤ ν)
    (J : List (Hist S Act × PMF Act)) :
    StrongSafe M (M.construct ν M.safeC J).1 ν ∧
    ∃ σ, M.Saturated ν σ ∧ ∀ h d, (h, d) ∈ J → (M.construct ν M.safeC J).1 h d = σ.1 h d :=
  ⟨M.construct_safe J (M.safeShield_strongSafe' ν hν),
    M.construct_saturated _ (M.safeShield_strongSafe' ν hν) J⟩

end ProbShields
