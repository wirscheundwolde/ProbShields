/-
Canonical shields (Def. 7) and Theorem 1.

The paper projects a rejected choice `d` to `d|_{ActSafe(last h)}`. We abstract this as a
map `proj : Hist S Act → PMF Act → PMF Act` that is idempotent; Theorem 1 holds for any such
projection. "`d ∈ Δ(ActSafe(last h))`" becomes "`d` is in the range of `proj h`".
-/
import ProbShields.Basic

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (proj : Hist S Act → PMF Act → PMF Act)

/-- Def. 7: canonical shields. -/
structure Canonical (σ : Shield S Act) : Prop where
  mem : ∀ h d, σ h d = d ∨ σ h d = proj h d
  unreach : ∀ h d, (¬ ∃ π ∈ σ.Allow, Consistent h π) → σ h d = proj h d

/-- The hypothesis of Theorem 1 on the policy set `P`. -/
structure Thm1Hyp (P : Set (Policy S Act)) : Prop where
  nonempty : P.Nonempty
  mixClosed : mix P ⊆ P
  safeChoices : ∀ h, (∃ π ∈ P, Consistent h π) → ∀ d ∈ Set.range (proj h),
    ∃ π ∈ P, Consistent h π ∧ π (Hist.path h) = d

/-- The shield induced by a policy set (proof of Theorem 1). -/
noncomputable def shieldOf (P : Set (Policy S Act)) : Shield S Act := fun h d =>
  open Classical in if ∃ π ∈ P, Consistent h π ∧ π (Hist.path h) = d then d else proj h d

lemma Shield.hist_congr (σ : Shield S Act) {π π' : Policy S Act} {τ : FinPath S Act}
    (h : ∀ τ', τ' <:+ τ → π τ' = π' τ') : σ.hist π τ = σ.hist π' τ := by
  induction τ with
  | nil => rfl
  | cons x τ ih =>
    obtain ⟨a, s⟩ := x
    have h' : ∀ τ', τ' <:+ τ → π τ' = π' τ' :=
      fun τ' ht => h τ' (ht.trans (List.suffix_cons _ _))
    simp only [Shield.hist, ih h', h τ (List.suffix_cons _ _)]

/-- For canonical shields with idempotent projection, `T_σ` is idempotent. -/
lemma Canonical.T_mem_allow (hproj : ∀ h d, proj h (proj h d) = proj h d)
    {σ : Shield S Act} (hσ : Canonical proj σ) (π : Policy S Act) : σ.T π ∈ σ.Allow := by
  have idem : ∀ h d, σ h (σ h d) = σ h d := by
    intro h d
    rcases hσ.mem h d with e | e
    · rw [e, e]
    · rw [e]; rcases hσ.mem h (proj h d) with e' | e'
      · exact e'
      · rw [e', hproj]
  rw [Shield.mem_allow_iff]
  intro τ
  rw [← Shield.hist_eq_histOf]
  exact idem _ _

/-- **Theorem 1.** Every (nonempty) mix-closed policy set `P` that is closed under playing
safe choices is the allow set of a unique canonical shield. -/
theorem existsUnique_canonical (hproj : ∀ h d, proj h (proj h d) = proj h d)
    {P : Set (Policy S Act)} (hP : Thm1Hyp proj P) :
    ∃! σ : Shield S Act, Canonical proj σ ∧ σ.Allow = P := by
  classical
  have hsuff : ∀ {τ τ' : FinPath S Act} {x : Act × S}, τ' <:+ τ → τ' ≠ x :: τ := by
    intro τ τ' x h e
    have := h.length_le; rw [e] at this; simp at this
  -- the shield `shieldOf P` is canonical with allow set `P`
  have allowEq : (shieldOf proj P).Allow = P := by
    ext π
    rw [Shield.mem_allow_iff]
    constructor
    · intro hπ
      apply hP.mixClosed
      intro h hc
      induction h with
      | nil => obtain ⟨π', hπ'⟩ := hP.nonempty; exact ⟨π', hπ', trivial⟩
      | cons x h ih =>
        obtain ⟨d, a, s⟩ := x
        obtain ⟨rfl, hc⟩ := hc
        obtain ⟨π₀, hπ₀, hc₀⟩ := ih hc
        have e := hπ (Hist.path h)
        rw [← hc.eq_histOf] at e
        unfold shieldOf at e
        split_ifs at e with hex
        · obtain ⟨π', hπ', hc', hd⟩ := hex
          exact ⟨π', hπ', hd.symm, hc'⟩
        · obtain ⟨π', hπ', hc', hd⟩ :=
            hP.safeChoices h ⟨π₀, hπ₀, hc₀⟩ (π (Hist.path h)) ⟨_, e⟩
          exact ⟨π', hπ', hd.symm, hc'⟩
    · intro hπ τ
      unfold shieldOf
      rw [if_pos ⟨π, hπ, consistent_histOf π τ, by simp⟩]
  have canon : Canonical proj (shieldOf proj P) := by
    refine ⟨fun h d => ?_, fun h d hn => ?_⟩
    · unfold shieldOf; split_ifs <;> simp
    · unfold shieldOf
      rw [if_neg]
      rintro ⟨π, hπ, hc, -⟩
      exact hn ⟨π, by rw [allowEq]; exact hπ, hc⟩
  refine ⟨shieldOf proj P, ⟨canon, allowEq⟩, ?_⟩
  -- uniqueness
  rintro σ ⟨hσ, hA⟩
  funext h d
  unfold shieldOf
  split_ifs with hex
  · obtain ⟨π, hπ, hc, rfl⟩ := hex
    have hπA : π ∈ σ.Allow := by rw [hA]; exact hπ
    calc σ h (π (Hist.path h)) = σ (histOf π (Hist.path h)) (π (Hist.path h)) := by
          rw [← hc.eq_histOf]
      _ = _ := (σ.mem_allow_iff.1 hπA) (Hist.path h)
  · by_cases hreach : ∃ π ∈ P, Consistent h π
    · obtain ⟨π, hπ, hc⟩ := hreach
      rcases hσ.mem h d with e | e
      · exfalso
        apply hex
        -- the policy that follows `π` but plays `d` at `path h`
        set π'' : Policy S Act := fun τ => if τ = (Hist.path h) then d else π τ
        have hπA : π ∈ σ.Allow := by rw [hA]; exact hπ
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
              rw [if_neg (by simpa [Hist.path] using hsuff (x := (a, s)) ht)]
            simp only [Shield.hist, σ.hist_congr hc', hc' _ (List.suffix_refl _)]
        refine ⟨σ.T π'', by rw [← hA]; exact hσ.T_mem_allow proj hproj π'', ?_, ?_⟩
        · have := (consistent_histOf (σ.T π'') (Hist.path h))
          rwa [← σ.hist_eq_histOf, hhist] at this
        · simp [Shield.T, hhist, π'', e]
      · exact e
    · exact hσ.unreach h d (by rwa [hA])

end ProbShields
