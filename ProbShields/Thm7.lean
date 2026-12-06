/-
Theorem 7: `σ_pess ⊑ σ*` for every saturated shield `σ*`, and `σ_opt = ⊔ SatShields`
(as sets of allowed policies; saturation is taken within canonical shields).
-/
import ProbShields.Convex
import ProbShields.Lemma2

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

lemma MDP.sum_safe_Vmin {e : PMF Act} {s : S} (hs : e.support ⊆ M.ActSafe s) :
    ∑ b, e b * ∑ s', M.P s b s' * M.Vmin s' = M.Vmin s := by
  calc _ = ∑ b, e b * M.Vmin s := Finset.sum_congr rfl fun b _ => by
        by_cases hb : e b = 0
        · simp [hb]
        · rw [show ∑ s', M.P s b s' * M.Vmin s' = M.Vmin s from
            hs ((PMF.mem_support_iff _ _).2 hb)]
    _ = M.Vmin s := by rw [← Finset.sum_mul, pmf_sum_one, one_mul]

lemma MDP.support_of_proj {x : Hist S Act} {e : PMF Act} (he : M.projSafe x e = e)
    (hb : M.last (Hist.path x) ∉ M.bad) : e.support ⊆ M.ActSafe (M.last (Hist.path x)) := by
  have := restrict_support_subset (d := e) (M.actSafe_nonempty hb)
  rwa [show restrict e _ = e from he] at this

/-- The canonical shield keeping exactly the choices of `π` along its own histories. -/
noncomputable def MDP.trackShield (π : Policy S Act) : Shield S Act := fun x e =>
  open Classical in
  if x = histOf π (Hist.path x) ∧ e = π (Hist.path x) then e else M.projSafe x e

lemma MDP.allow_trackShield (π : Policy S Act) : π ∈ (M.trackShield π).Allow := by
  rw [Shield.mem_allow_iff]; intro τ; simp [MDP.trackShield]

lemma MDP.canonical_trackShield (π : Policy S Act) : Canonical M.projSafe (M.trackShield π) := by
  refine ⟨fun x e => ?_, fun x e hn => ?_⟩
  · unfold MDP.trackShield; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · unfold MDP.trackShield; split_ifs with hc
    · refine absurd ⟨π, M.allow_trackShield π, ?_⟩ hn
      rw [hc.1]; exact consistent_histOf _ _
    · rfl

/-- The track shield of a safe policy is safe: deviations only use safe actions. -/
lemma MDP.trackShield_safe {π : Policy S Act} {ν : ℝ≥0∞} (hπ : M.prob π ≤ ν) :
    StrongSafe M (M.trackShield π) ν := by
  classical
  rw [M.strongSafe_iff_allow ν (M.canonical_trackShield π)]
  intro ρ hρ
  have hk := (Shield.mem_allow_iff _).1 hρ
  let f : FinPath S Act → ℝ≥0∞ := fun τ =>
    if histOf ρ τ = histOf π τ then M.reach π τ else M.Vmin (M.last τ)
  have hsafe : ∀ τ, (ρ τ ≠ π τ ∨ histOf ρ τ ≠ histOf π τ) → M.last τ ∉ M.bad →
      (ρ τ).support ⊆ M.ActSafe (M.last τ) := by
    intro τ hne hb
    have e := hk τ
    unfold MDP.trackShield at e
    rw [if_neg (by simp only [path_histOf]; tauto)] at e
    simpa using M.support_of_proj e (by simpa using hb)
  have off : ∀ τ b s', (ρ τ ≠ π τ ∨ histOf ρ τ ≠ histOf π τ) →
      f ((b, s') :: τ) = M.Vmin s' := by
    intro τ b s' h
    simp only [f]
    rw [if_neg ?_, MDP.last_cons]
    intro e
    simp only [histOf, List.cons.injEq, Prod.mk.injEq, true_and] at e
    tauto
  have hsuper : ∀ τ, (if M.last τ ∈ M.bad then 1 else
      ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)) ≤ f τ := by
    intro τ
    by_cases hb : M.last τ ∈ M.bad
    · rw [if_pos hb]; simp only [f]; split_ifs
      · rw [M.reach_eq, if_pos hb]
      · rw [M.Vmin_bad hb]
    rw [if_neg hb]
    by_cases hon : ρ τ = π τ ∧ histOf ρ τ = histOf π τ
    · have hfτ : f τ = M.reach π τ := if_pos hon.2
      rw [hfτ, M.reach_eq π τ, if_neg hb, hon.1]
      refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
      congr 1; refine Finset.sum_congr rfl fun s' _ => ?_
      congr 1
      simp only [f, histOf, hon.1, hon.2, if_true]
    · have h' : ρ τ ≠ π τ ∨ histOf ρ τ ≠ histOf π τ := by tauto
      have hsum : ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ) =
          M.Vmin (M.last τ) := by
        rw [← M.sum_safe_Vmin (hsafe τ h' hb)]
        exact Finset.sum_congr rfl fun b _ => by
          congr 1; exact Finset.sum_congr rfl fun s' _ => by rw [off τ b s' h']
      rw [hsum]; simp only [f]; split_ifs
      · exact M.Vmin_le_reach π τ
      · exact le_rfl
  have := M.reach_le_of_super ρ f hsuper []
  show M.prob ρ ≤ ν
  refine this.trans ?_
  simp only [f, histOf, if_true]
  exact hπ

/-- Zorn: every safe canonical shield lies below a saturated one. -/
theorem MDP.exists_saturated_ge {ν : ℝ≥0∞} (σ₀ : CShield M.projSafe) (h₀ : StrongSafe M σ₀.1 ν) :
    ∃ σ, M.Saturated ν σ ∧ σ₀.1.Allow ⊆ σ.1.Allow := by
  let _ := CShield.partialOrder (proj := M.projSafe) M.projSafe_idem
  obtain ⟨m, hxm, hmax⟩ := zorn_le_nonempty₀ {σ : CShield M.projSafe | StrongSafe M σ.1 ν}
    (fun c hcs hc y hy => ⟨CShield.sSup' M.projSafe_idem c,
      M.sSup_chain_safe ν c hc ⟨y, hy⟩ fun σ hσ => hcs hσ,
      fun z hz => allow_subset_sSup hz⟩) σ₀ h₀
  refine ⟨m, ⟨hmax.1, fun π hπ ⟨σ', hσ', hsub⟩ => hπ ?_⟩, hxm⟩
  exact hmax.2 hσ' (fun x hx => hsub (Or.inl hx)) (hsub (Or.inr rfl))

/-- Every safe policy is allowed by some saturated shield. -/
theorem MDP.exists_saturated_allow {ν : ℝ≥0∞} {π : Policy S Act} (hπ : π ∈ M.Safe ν) :
    ∃ σ, M.Saturated ν σ ∧ π ∈ σ.1.Allow := by
  obtain ⟨σ, hs, hsub⟩ := M.exists_saturated_ge ⟨M.trackShield π, M.canonical_trackShield π⟩
    (M.trackShield_safe hπ)
  exact ⟨σ, hs, hsub (M.allow_trackShield π)⟩

lemma MDP.opt_keep_of_proj {ν : ℝ≥0∞} {x : Hist S Act} {e : PMF Act}
    (he : M.projSafe x e = e) : M.optShield ν x e = e := by
  unfold MDP.optShield; split_ifs
  · rfl
  · exact he

/-- **Theorem 7**, second part: `σ_opt = ⊔ SatShields`, as sets of allowed policies. -/
theorem MDP.opt_eq_sSup_saturated (habs : M.BadAbsorbing) (ν : ℝ≥0∞) (hν : M.Vmin M.s₀ ≤ ν) :
    (M.optShield ν).Allow = (sSupShield {σ : CShield M.projSafe | M.Saturated ν σ}).Allow := by
  classical
  ext π
  constructor
  · intro hπ
    rw [Shield.mem_allow_iff]; intro τ
    obtain ⟨πs, hs, hag⟩ := M.optShield_weakSafe habs ν hν π τ
    have hTπ : (M.optShield ν).T π = π := hπ
    rw [hTπ] at hag
    obtain ⟨σ, hsat, hσ⟩ := M.exists_saturated_allow hs
    have hh : histOf πs τ = histOf π τ := histOf_congr hag
    have k := (Shield.mem_allow_iff _).1 hσ τ
    rw [hh, hag τ List.suffix_rfl] at k
    unfold sSupShield
    rw [if_pos ⟨σ, hsat, k⟩]
  · intro hπ
    rw [Shield.mem_allow_iff]; intro τ
    have e := (Shield.mem_allow_iff _).1 hπ τ
    unfold sSupShield at e
    split_ifs at e with hex
    · obtain ⟨σ, hsat, k⟩ := hex
      rcases (σ.2.fix_iff M.projSafe M.projSafe_idem _ _).1 k with e' | ⟨π', hπ', hc, hd⟩
      · exact M.opt_keep_of_proj e'
      · have hsafe : π' ∈ M.Safe ν := (M.strongSafe_iff_allow ν σ.2).1 hsat.1 hπ'
        have k' := (Shield.mem_allow_iff _).1 (M.optShield_strongPermissive habs ν hsafe) τ
        have hx : histOf π' τ = histOf π τ := by
          have := hc.eq_histOf; rw [path_histOf] at this; exact this.symm
        rw [path_histOf] at hd
        rwa [hx, hd] at k'
    · exact M.opt_keep_of_proj e

/-- Lemma 14 in the form used by Theorem 7: a high incurred safety bounds the risk. -/
lemma MDP.prob_le_of_isafety (habs : M.BadAbsorbing) {ν : ℝ≥0∞} (ρ : Policy S Act)
    (τ : FinPath S Act) (h : M.Vmax M.s₀ - ν ≤ M.isafety (histOf ρ τ) (ρ τ)) : M.prob ρ ≤ ν := by
  have hle := add_le_add_right h (M.prob ρ) |>.trans (M.isafety_le habs ρ τ)
  by_cases hνV : ν ≤ M.Vmax M.s₀
  · have hVtop : M.Vmax M.s₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmax_le_one _)
    have := ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hVtop tsub_le_self) hle
    rwa [ENNReal.sub_sub_cancel hVtop hνV] at this
  · exact (M.reach_le_Vmax ρ []).trans (not_le.1 hνV).le

/-- Follow `π` on prefixes of `p`, and `χ` elsewhere. -/
noncomputable def follow (p : FinPath S Act) (π χ : Policy S Act) : Policy S Act := fun τ =>
  open Classical in if τ <:+ p then π τ else χ τ

/-- **Theorem 7**, first part: `σ_pess ⊑ σ*` for every saturated shield `σ*`. -/
theorem MDP.pess_le_saturated (habs : M.BadAbsorbing) {ν : ℝ≥0∞} {σ : CShield M.projSafe}
    (hsat : M.Saturated ν σ) : (M.pessShield ν).Allow ⊆ σ.1.Allow := by
  classical
  intro π hπ
  have hp := (Shield.mem_allow_iff _).1 hπ
  have step : ∀ τ, (∀ τ', τ' <:+ τ → τ'.length < τ.length → σ.1 (histOf π τ') (π τ') = π τ') →
      σ.1 (histOf π τ) (π τ) = π τ := by
    intro τ hpre
    by_contra hne
    have e := hp τ
    unfold MDP.pessShield at e
    split_ifs at e with hcond
    swap
    · rcases σ.2.mem (histOf π τ) (π τ) with k | k
      · exact hne k
      · exact hne (k.trans e)
    set ρ₀ := follow τ π M.safeChoice with hρ₀
    have hfol : ∀ τ', τ' <:+ τ → histOf ρ₀ τ' = histOf π τ' ∧ ρ₀ τ' = π τ' := fun τ' h' =>
      ⟨histOf_congr fun τ'' h'' =>
        (if_pos (h''.trans h') : follow τ π M.safeChoice τ'' = _), if_pos h'⟩
    have hh₀ : histOf ρ₀ τ = histOf π τ := (hfol τ List.suffix_rfl).1
    have hc₀ : Consistent (histOf π τ) ρ₀ := hh₀ ▸ consistent_histOf ρ₀ τ
    have hallow₀ : ρ₀ ∈ (addKeep σ.1 (histOf π τ) (π τ)).Allow := by
      rw [Shield.mem_allow_iff]; intro τ'
      by_cases h' : τ' <:+ τ
      · rw [(hfol τ' h').1, (hfol τ' h').2]
        by_cases hl : τ'.length < τ.length
        · exact addKeep_of_keep (hpre τ' h' hl)
        · rw [h'.eq_of_length_le (by omega)]; simp [addKeep]
      · have : ρ₀ τ' = M.safeChoice τ' := if_neg h'
        rw [this]; exact addKeep_of_keep (M.keep_safeChoice σ.2 τ')
    have hnallow₀ : ρ₀ ∉ σ.1.Allow := fun hm => hne (by
      have := (Shield.mem_allow_iff _).1 hm τ; rwa [hh₀, (hfol τ List.suffix_rfl).2] at this)
    have hsub : σ.1.Allow ⊆ (addKeep σ.1 (histOf π τ) (π τ)).Allow := allow_addKeep
    have hcan : Canonical M.projSafe (addKeep σ.1 (histOf π τ) (π τ)) := by
      refine ⟨fun x e => ?_, fun x e hn => ?_⟩
      · simp only [addKeep]; split_ifs
        · exact Or.inl rfl
        · exact σ.2.mem x e
      · simp only [addKeep]; split_ifs with hxe
        · exact absurd ⟨_, hallow₀, hxe.1 ▸ hc₀⟩ hn
        · exact σ.2.unreach x e fun ⟨π', hπ', hc⟩ => hn ⟨π', hsub hπ', hc⟩
    have hsafe' : StrongSafe M (addKeep σ.1 (histOf π τ) (π τ)) ν := by
      rw [M.strongSafe_iff_allow ν hcan]
      intro ρ hρ
      have hk := (Shield.mem_allow_iff _).1 hρ
      by_cases hρh : histOf ρ τ = histOf π τ ∧ ρ τ = π τ
      · exact M.prob_le_of_isafety habs ρ τ (by rw [hρh.1, hρh.2]; exact hcond)
      · refine (M.strongSafe_iff_allow ν σ.2).1 hsat.1 ?_
        rw [Shield.mem_allow_iff]; intro τ'
        refine keep_of_addKeep (hk τ') fun ⟨e1, e2⟩ => hρh ?_
        have : τ' = τ := by
          have := congrArg Hist.path e1; simpa using this
        subst this; exact ⟨e1, e2⟩
    exact hsat.2 ρ₀ hnallow₀ ⟨⟨_, hcan⟩, hsafe',
      Set.union_subset hsub (Set.singleton_subset_iff.2 hallow₀)⟩
  have all : ∀ n, ∀ τ : FinPath S Act, τ.length = n → σ.1 (histOf π τ) (π τ) = π τ :=
    fun n => Nat.strong_induction_on n fun n ih τ hτ =>
      step τ fun τ' _ hl => ih _ (hτ ▸ hl) τ' rfl
  rw [Shield.mem_allow_iff]
  exact fun τ => all _ τ rfl

end ProbShields
