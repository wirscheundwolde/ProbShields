/-
Section 6.1: the complete lattice of canonical shields (Theorem 6, Lemma 8).
-/
import ProbShields.Canonical

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (proj : Hist S Act → PMF Act → PMF Act)

/-- Strict suffixes of `x :: τ` are suffixes of `τ`. -/
lemma suffix_ne_cons {τ τ' : FinPath S Act} {x : Act × S} (h : τ' <:+ τ) : τ' ≠ x :: τ := by
  intro e; have := h.length_le; rw [e] at this; simp at this

/-- If a canonical shield keeps `d` at a history reachable under its allow set, some allowed
policy is consistent with `h` and plays `d` there. -/
lemma Canonical.exists_allow_of_fix (hproj : ∀ h d, proj h (proj h d) = proj h d)
    {σ : Shield S Act} (hσ : Canonical proj σ) {h : Hist S Act} {d : PMF Act}
    {π : Policy S Act} (hπA : π ∈ σ.Allow) (hc : Consistent h π) (e : σ h d = d) :
    ∃ π' ∈ σ.Allow, Consistent h π' ∧ π' (Hist.path h) = d := by
  classical
  set π'' : Policy S Act := fun τ => if τ = (Hist.path h) then d else π τ
  have hhist : σ.hist π'' (Hist.path h) = h := by
    rw [hc.eq_histOf]
    simp only [path_histOf]
    rw [← σ.hist_of_allow hπA]
    cases h with
    | nil => rfl
    | cons x h =>
      obtain ⟨d0, a, s⟩ := x
      show σ.hist π'' ((a, s) :: (Hist.path h)) = σ.hist π ((a, s) :: (Hist.path h))
      have hc' : ∀ τ', τ' <:+ (Hist.path h) → π'' τ' = π τ' := fun τ' ht => by
        simp only [π'', Hist.path, List.map_cons]
        rw [if_neg (by simpa [Hist.path] using suffix_ne_cons (x := (a, s)) ht)]
      simp only [Shield.hist, σ.hist_congr hc', hc' _ (List.suffix_refl _)]
  refine ⟨σ.T π'', hσ.T_mem_allow proj hproj π'', ?_, ?_⟩
  · have := (consistent_histOf (σ.T π'') (Hist.path h))
    rwa [← σ.hist_eq_histOf, hhist] at this
  · simp [Shield.T, hhist, π'', e]

/-- Characterization of the choices kept by a canonical shield. -/
lemma Canonical.fix_iff (hproj : ∀ h d, proj h (proj h d) = proj h d)
    {σ : Shield S Act} (hσ : Canonical proj σ) (h : Hist S Act) (d : PMF Act) :
    σ h d = d ↔ proj h d = d ∨ ∃ π ∈ σ.Allow, Consistent h π ∧ π (Hist.path h) = d := by
  constructor
  · intro e
    by_cases hr : ∃ π ∈ σ.Allow, Consistent h π
    · obtain ⟨π, hπ, hc⟩ := hr
      exact Or.inr (hσ.exists_allow_of_fix proj hproj hπ hc e)
    · exact Or.inl ((hσ.unreach h d hr).symm.trans e)
  · rintro (e | ⟨π, hπ, hc, rfl⟩)
    · rcases hσ.mem h d with e' | e'
      · exact e'
      · exact e'.trans e
    · rw [hc.eq_histOf]
      simpa using (σ.mem_allow_iff.1 hπ) (Hist.path h)

/-- Canonical shields are determined by which choices they keep. -/
lemma Canonical.ext {σ σ' : Shield S Act} (hσ : Canonical proj σ) (hσ' : Canonical proj σ')
    (H : ∀ h d, σ h d = d ↔ σ' h d = d) : σ = σ' := by
  funext h d
  by_cases e : σ h d = d
  · rw [e, (H h d).1 e]
  · have e' : σ' h d ≠ d := fun e' => e ((H h d).2 e')
    rw [(hσ.mem h d).resolve_left e, (hσ'.mem h d).resolve_left e']

/-- Canonical shields (`CShields`). -/
def CShield := {σ : Shield S Act // Canonical proj σ}

variable {proj}
variable (hproj : ∀ h d, proj h (proj h d) = proj h d)

/-- Def. 11: `σ ⊑ σ'` iff `Allow σ ⊆ Allow σ'`. -/
def CShield.partialOrder : PartialOrder (CShield proj) where
  le σ σ' := σ.1.Allow ⊆ σ'.1.Allow
  le_refl _ := subset_rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm σ σ' h₁ h₂ := by
    apply Subtype.ext
    apply Canonical.ext proj σ.2 σ'.2
    intro h d
    rw [σ.2.fix_iff proj hproj, σ'.2.fix_iff proj hproj, Set.Subset.antisymm h₁ h₂]

/-- The pointwise join of a family of canonical shields (Theorem 6). -/
noncomputable def sSupShield (F : Set (CShield proj)) : Shield S Act := fun h d =>
  open Classical in if ∃ σ ∈ F, σ.1 h d = d then d else proj h d

lemma allow_subset_sSup {F : Set (CShield proj)} {σ : CShield proj} (hσ : σ ∈ F) :
    σ.1.Allow ⊆ (sSupShield F).Allow := by
  intro π hπ
  rw [Shield.mem_allow_iff] at hπ ⊢
  intro τ
  simp only [sSupShield]
  rw [if_pos ⟨σ, hσ, hπ τ⟩]

include hproj in
lemma canonical_sSup (F : Set (CShield proj)) : Canonical proj (sSupShield F) := by
  classical
  refine ⟨fun h d => ?_, fun h d hn => ?_⟩
  · unfold sSupShield; split_ifs <;> simp
  · unfold sSupShield
    split_ifs with hex
    · obtain ⟨σ, hσF, e⟩ := hex
      rcases (σ.2.fix_iff proj hproj h d).1 e with e | ⟨π, hπ, hc, -⟩
      · exact e.symm
      · exact absurd ⟨π, allow_subset_sSup hσF hπ, hc⟩ hn
    · rfl

include hproj in
/-- The supremum of a family of canonical shields is a least upper bound. -/
lemma sSup_allow_least {F : Set (CShield proj)} {ρ : CShield proj}
    (hρ : ∀ σ ∈ F, σ.1.Allow ⊆ ρ.1.Allow) : (sSupShield F).Allow ⊆ ρ.1.Allow := by
  classical
  intro π hπ
  rw [Shield.mem_allow_iff] at hπ ⊢
  intro τ
  have e := hπ τ
  have hfix : ∀ d : PMF Act, proj (histOf π τ) d = d → ρ.1 (histOf π τ) d = d := fun d e =>
    ((ρ.2.mem _ d).elim id fun e' => e'.trans e)
  unfold sSupShield at e
  split_ifs at e with hex
  · obtain ⟨σ, hσF, e'⟩ := hex
    rcases (σ.2.fix_iff proj hproj _ _).1 e' with e'' | ⟨π', hπ', hc, hd⟩
    · exact hfix _ e''
    · exact (ρ.2.fix_iff proj hproj _ _).2 (Or.inr ⟨π', hρ σ hσF hπ', hc, hd⟩)
  · exact hfix _ e

/-- The pointwise supremum, packaged as a canonical shield. -/
noncomputable def CShield.sSup' (F : Set (CShield proj)) : CShield proj :=
  ⟨sSupShield F, canonical_sSup hproj F⟩

/-- **Theorem 6.** Canonical shields, ordered by inclusion of allow sets, form a complete
lattice whose supremum keeps a choice iff some member keeps it. -/
noncomputable def CShield.completeLattice : CompleteLattice (CShield proj) :=
  letI := CShield.partialOrder hproj
  letI : SupSet (CShield proj) := ⟨CShield.sSup' hproj⟩
  completeLatticeOfSup (CShield proj) fun F =>
    ⟨fun σ hσ => allow_subset_sSup hσ, fun ρ hρ => sSup_allow_least hproj hρ⟩

/-! ### Join and meet -/

/-- `μ` keeps every choice recorded along `h`. -/
def KeptAlong (μ : Shield S Act) : Hist S Act → Prop
  | [] => True
  | (d, _, _) :: h => μ h d = d ∧ KeptAlong μ h

omit hproj in
lemma keptAlong_of_allow {σ : Shield S Act} {π : Policy S Act} (hπ : π ∈ σ.Allow) :
    ∀ {h : Hist S Act}, Consistent h π → KeptAlong σ h
  | [], _ => trivial
  | (d, a, s) :: h, ⟨hd, hc⟩ => by
    refine ⟨?_, keptAlong_of_allow hπ hc⟩
    rw [hd, hc.eq_histOf]
    simpa using (σ.mem_allow_iff.1 hπ) (Hist.path h)

omit hproj in
lemma hist_of_keptAlong {μ : Shield S Act} {π : Policy S Act} :
    ∀ {h : Hist S Act}, KeptAlong μ h → Consistent h π → μ.hist π (Hist.path h) = h
  | [], _, _ => rfl
  | (d, a, s) :: h, ⟨hk, hk'⟩, ⟨hd, hc⟩ => by
    show (μ (μ.hist π (Hist.path h)) (π (Hist.path h)), a, s) :: μ.hist π (Hist.path h) = _
    rw [hist_of_keptAlong hk' hc, ← hd, hk]

omit hproj in
/-- Consistency of `h` only depends on the policy at strict suffixes of `path h`. -/
lemma Consistent.congr {π π' : Policy S Act} :
    ∀ {h : Hist S Act}, (∀ τ, τ <:+ Hist.path h → τ.length < (Hist.path h).length →
      π τ = π' τ) → Consistent h π → Consistent h π'
  | [], _, _ => trivial
  | (d, a, s) :: h, H, ⟨hd, hc⟩ => by
    have H' : ∀ τ, τ <:+ Hist.path ((d, a, s) :: h) → τ.length <
        (Hist.path ((d, a, s) :: h)).length → π τ = π' τ := H
    simp only [Hist.path, List.map_cons, List.length_cons] at H'
    refine ⟨hd.trans (H' _ (List.suffix_cons _ _) (by simp [Hist.path])), ?_⟩
    exact Consistent.congr (fun τ hτ hl => H' τ (hτ.trans (List.suffix_cons _ _))
      (by simp [Hist.path] at hl ⊢; omega)) hc

omit hproj in
lemma exists_consistent [Nonempty Act] : ∀ h : Hist S Act, ∃ π : Policy S Act, Consistent h π
  | [] => ⟨fun _ => PMF.pure (Classical.arbitrary Act), trivial⟩
  | (d, a, s) :: h => by
    classical
    obtain ⟨π, hπ⟩ := exists_consistent h
    refine ⟨fun τ => if τ = Hist.path h then d else π τ, by simp, hπ.congr ?_⟩
    intro τ _ hl
    rw [if_neg (by rintro rfl; exact lt_irrefl _ hl)]

omit hproj in
/-- For a shield that is idempotent on each history, `T_μ π` is allowed. -/
lemma Shield.T_mem_allow_of_idem {μ : Shield S Act} (idem : ∀ h d, μ h (μ h d) = μ h d)
    (π : Policy S Act) : μ.T π ∈ μ.Allow := by
  rw [Shield.mem_allow_iff]
  intro τ
  rw [← Shield.hist_eq_histOf]
  exact idem _ _

/-- The pointwise meet of two canonical shields. -/
noncomputable def infShield (σ σ' : Shield S Act) : Shield S Act := fun h d =>
  open Classical in if σ h d = d ∧ σ' h d = d then d else proj h d

lemma allow_infShield {σ σ' : CShield proj} :
    (infShield (proj := proj) σ.1 σ'.1).Allow = σ.1.Allow ∩ σ'.1.Allow := by
  classical
  have keep : ∀ (ρ : CShield proj) h d, proj h d = d → ρ.1 h d = d := fun ρ h d e =>
    (ρ.2.mem h d).elim id fun e' => e'.trans e
  ext π
  simp only [Set.mem_inter_iff, Shield.mem_allow_iff, infShield]
  constructor
  · intro H
    have : ∀ τ, σ.1 (histOf π τ) (π τ) = π τ ∧ σ'.1 (histOf π τ) (π τ) = π τ := by
      intro τ
      have e := H τ
      split_ifs at e with hb
      · exact hb
      · exact ⟨keep σ _ _ e, keep σ' _ _ e⟩
    exact ⟨fun τ => (this τ).1, fun τ => (this τ).2⟩
  · rintro ⟨H, H'⟩ τ
    rw [if_pos ⟨H τ, H' τ⟩]

include hproj in
lemma canonical_infShield [Nonempty Act] (σ σ' : CShield proj) :
    Canonical proj (infShield (proj := proj) σ.1 σ'.1) := by
  classical
  have mem : ∀ h d, infShield (proj := proj) σ.1 σ'.1 h d = d ∨
      infShield (proj := proj) σ.1 σ'.1 h d = proj h d := by
    intro h d; unfold infShield; split_ifs <;> simp
  refine ⟨mem, fun h d hn => ?_⟩
  unfold infShield
  split_ifs with hb
  · obtain ⟨e, e'⟩ := hb
    rcases (σ.2.fix_iff proj hproj h d).1 e with e | ⟨π, hπ, hc, -⟩
    · exact e.symm
    rcases (σ'.2.fix_iff proj hproj h d).1 e' with e' | ⟨π', hπ', hc', -⟩
    · exact e'.symm
    exfalso
    have idem : ∀ h d, infShield (proj := proj) σ.1 σ'.1 h (infShield (proj := proj) σ.1 σ'.1 h d) =
        infShield (proj := proj) σ.1 σ'.1 h d := by
      intro h d
      rcases mem h d with e | e
      · rw [e, e]
      · rw [e]
        rcases mem h (proj h d) with e' | e'
        · exact e'
        · rw [e', hproj]
    have hk : KeptAlong (infShield (proj := proj) σ.1 σ'.1) h := by
      have k1 := keptAlong_of_allow hπ hc
      have k2 := keptAlong_of_allow hπ' hc'
      clear hn hc hc' e e'
      induction h with
      | nil => trivial
      | cons x h ih =>
        obtain ⟨d, a, s⟩ := x
        exact ⟨by simp [infShield, k1.1, k2.1], ih k1.2 k2.2⟩
    obtain ⟨π₀, hπ₀⟩ := exists_consistent h
    apply hn
    refine ⟨_, Shield.T_mem_allow_of_idem idem π₀, ?_⟩
    have := consistent_histOf (Shield.T (infShield (proj := proj) σ.1 σ'.1) π₀) (Hist.path h)
    rwa [← Shield.hist_eq_histOf, hist_of_keptAlong hk hπ₀] at this
  · rfl

omit hproj in
lemma CShield.keep (ρ : CShield proj) {h : Hist S Act} {d : PMF Act} (e : proj h d = d) :
    ρ.1 h d = d :=
  (ρ.2.mem h d).elim id fun e' => e'.trans e

/-- **Theorem 6** (join). -/
theorem CShield.sup_fix_iff (σ σ' : CShield proj) (h : Hist S Act) (d : PMF Act) :
    letI := CShield.completeLattice hproj
    (σ ⊔ σ').1 h d = d ↔ σ.1 h d = d ∨ σ'.1 h d = d := by
  classical
  letI := CShield.completeLattice hproj
  have hsup : σ ⊔ σ' = CShield.sSup' hproj {σ, σ'} := by
    apply le_antisymm
    · exact sup_le (allow_subset_sSup (by simp)) (allow_subset_sSup (by simp))
    · refine sSup_allow_least hproj ?_
      rintro ρ (rfl | rfl)
      · exact (le_sup_left : ρ ≤ ρ ⊔ σ')
      · exact (le_sup_right : ρ ≤ σ ⊔ ρ)
  rw [hsup]
  simp only [CShield.sSup', sSupShield, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left]
  split_ifs with hb
  · simpa using hb
  · exact ⟨fun e => absurd (Or.inl (σ.keep e)) hb, fun hb' => absurd hb' hb⟩

/-- **Theorem 6** (meet). -/
theorem CShield.inf_fix_iff [Nonempty Act] (σ σ' : CShield proj) (h : Hist S Act)
    (d : PMF Act) :
    letI := CShield.completeLattice hproj
    (σ ⊓ σ').1 h d = d ↔ σ.1 h d = d ∧ σ'.1 h d = d := by
  classical
  letI := CShield.completeLattice hproj
  have hinf : σ ⊓ σ' = ⟨infShield σ.1 σ'.1, canonical_infShield hproj σ σ'⟩ := by
    apply le_antisymm
    · show (σ ⊓ σ').1.Allow ⊆ (infShield (proj := proj) σ.1 σ'.1).Allow
      rw [allow_infShield]
      exact fun π hπ => ⟨(inf_le_left : σ ⊓ σ' ≤ σ) hπ, (inf_le_right : σ ⊓ σ' ≤ σ') hπ⟩
    · refine le_inf (fun π hπ => ?_) (fun π hπ => ?_)
      · exact (allow_infShield (σ := σ) (σ' := σ') ▸ hπ).1
      · exact (allow_infShield (σ := σ) (σ' := σ') ▸ hπ).2
  rw [hinf]
  simp only [infShield]
  split_ifs with hb
  · simpa using hb
  · exact ⟨fun e => absurd ⟨σ.keep e, σ'.keep e⟩ hb, fun hb' => absurd hb' hb⟩

/-- The identity shield is canonical. -/
lemma canonical_id [Nonempty Act] : Canonical proj (fun (_ : Hist S Act) d => d) := by
  refine ⟨fun _ _ => Or.inl rfl, fun h d hn => absurd ?_ hn⟩
  obtain ⟨π, hπ⟩ := exists_consistent h
  exact ⟨π, (Shield.mem_allow_iff _).2 fun _ => rfl, hπ⟩

omit hproj in
/-- The shield that always projects (`σ_Safe` in the paper) is canonical. -/
lemma canonical_proj : Canonical proj (fun h d => proj h d) :=
  ⟨fun _ _ => Or.inr rfl, fun _ _ _ => rfl⟩

/-- **Lemma 8.** The top of the lattice is the identity shield and the bottom is the shield
that always projects to the safe actions. -/
theorem CShield.top_bot [Nonempty Act] :
    letI := CShield.completeLattice hproj
    (⊤ : CShield proj).1 = (fun _ d => d) ∧ (⊥ : CShield proj).1 = (fun h d => proj h d) := by
  letI := CShield.completeLattice hproj
  constructor
  · have : (⊤ : CShield proj) = ⟨_, canonical_id (proj := proj)⟩ := by
      refine le_antisymm (fun π _ => ?_) le_top
      exact (Shield.mem_allow_iff _).2 fun _ => rfl
    rw [this]
  · have : (⊥ : CShield proj) = ⟨_, canonical_proj (proj := proj)⟩ := by
      refine le_antisymm bot_le (fun π hπ => ?_)
      rw [Shield.mem_allow_iff] at hπ ⊢
      exact fun τ => CShield.keep _ (hπ τ)
    rw [this]

end ProbShields
