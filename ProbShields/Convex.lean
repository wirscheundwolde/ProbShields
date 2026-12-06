/-
Lemma 6: for a saturated (canonical, safe) shield, the set of choices it keeps at any history is
closed under (binary) convex combinations.

Proof idea (following the paper, made precise): if `σ` keeps `d₁, d₂` but not `d = t d₁ + (1-t) d₂`
at `h`, the shield `σ'` that additionally keeps `(h, d)` is canonical and safe. A policy `ρ`
allowed by `σ'` that plays `d` at `path h` must play safe actions afterwards (`σ` keeps nothing
else there), so its reachability from below `path h` is at most `V_min`; it is then dominated by
the convex combination of two `σ`-allowed policies that play `d₁` resp. `d₂` at `path h`.
-/
import ProbShields.Saturated
import ProbShields.Pess
import ProbShields.OptWeak

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

lemma restrict_convex {X : Set Act} {d d₁ d₂ : PMF Act} {t : ℝ≥0∞}
    (hd : ∀ a, d a = t * d₁ a + (1 - t) * d₂ a)
    (h₁ : restrict d₁ X = d₁) (h₂ : restrict d₂ X = d₂) : restrict d X = d := by
  classical
  by_cases hX : X.Nonempty
  · refine restrict_of_support ?_
    have s₁ : d₁.support ⊆ X := by have := restrict_support_subset (d := d₁) hX; rwa [h₁] at this
    have s₂ : d₂.support ⊆ X := by have := restrict_support_subset (d := d₂) hX; rwa [h₂] at this
    intro a ha
    rw [PMF.mem_support_iff, hd] at ha
    by_cases e₁ : d₁ a = 0
    · by_cases e₂ : d₂ a = 0
      · simp [e₁, e₂] at ha
      · exact s₂ ((PMF.mem_support_iff _ _).2 e₂)
    · exact s₁ ((PMF.mem_support_iff _ _).2 e₁)
  · have : X = ∅ := Set.not_nonempty_iff_eq_empty.1 hX
    subst this; simp [restrict]

lemma sum_mix_le {ι : Type*} [Fintype ι] {t : ℝ≥0∞} (f g k : ι → ℝ≥0∞)
    (H : ∀ i, f i ≤ t * g i + (1 - t) * k i) : ∑ i, f i ≤ t * ∑ i, g i + (1 - t) * ∑ i, k i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => H i

lemma mix_self {t : ℝ≥0∞} (ht : t ≤ 1) (x : ℝ≥0∞) : t * x + (1 - t) * x = x := by
  rw [← add_mul, add_tsub_cancel_of_le ht, one_mul]

lemma MDP.reachN_congr_ext {π π' : Policy S Act} :
    ∀ n {c : FinPath S Act}, (∀ τ, c <:+ τ → π τ = π' τ) → M.reachN π n c = M.reachN π' n c := by
  intro n
  induction n with
  | zero => intro c _; simp [MDP.reachN_zero]
  | succ n ih =>
    intro c h
    rw [M.reachN_succ, M.reachN_succ, h c List.suffix_rfl]
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [ih fun τ hτ => h τ ((List.suffix_cons _ _).trans hτ)]

lemma MDP.reach_congr_ext {π π' : Policy S Act} {c : FinPath S Act}
    (h : ∀ τ, c <:+ τ → π τ = π' τ) : M.reach π c = M.reach π' c := by
  simp only [MDP.reach]
  congr 1; funext n; exact M.reachN_congr_ext n h

/-- Reachability is dominated by a mixture, if the policies only differ at and below `p`,
`π` mixes at `p`, and below `p` `π` does at most as badly as both. -/
lemma MDP.reach_mix_le {π π₁ π₂ : Policy S Act} {p : FinPath S Act} {t : ℝ≥0∞} (ht : t ≤ 1)
    (hout : ∀ τ, ¬ p <:+ τ → π τ = π₁ τ ∧ π τ = π₂ τ)
    (hp : ∀ a, π p a = t * π₁ p a + (1 - t) * π₂ p a)
    (hc₁ : ∀ a s, M.reach π ((a, s) :: p) ≤ M.reach π₁ ((a, s) :: p))
    (hc₂ : ∀ a s, M.reach π ((a, s) :: p) ≤ M.reach π₂ ((a, s) :: p)) :
    ∀ τ, τ <:+ p → M.reach π τ ≤ t * M.reach π₁ τ + (1 - t) * M.reach π₂ τ := by
  have key : ∀ k τ, τ <:+ p → p.length - τ.length = k →
      M.reach π τ ≤ t * M.reach π₁ τ + (1 - t) * M.reach π₂ τ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ hk
      have := hτ.length_le
      have e : τ = p := hτ.eq_of_length_le (by omega)
      subst e
      rw [M.reach_eq π, M.reach_eq π₁, M.reach_eq π₂]
      split_ifs
      · rw [mix_self ht]
      · refine sum_mix_le _ _ _ fun a => ?_
        rw [hp a, add_mul, mul_assoc, mul_assoc]
        gcongr
        · exact hc₁ a _
        · exact hc₂ a _
    | succ k ih =>
      intro τ hτ hk
      have hnp : ¬ p <:+ τ := fun h => by have := h.length_le; omega
      obtain ⟨e₁, e₂⟩ := hout τ hnp
      rw [M.reach_eq π, M.reach_eq π₁, M.reach_eq π₂, ← e₁, ← e₂]
      split_ifs
      · rw [mix_self ht]
      · refine sum_mix_le _ _ _ fun a => ?_
        have hR : ∑ s', M.P (M.last τ) a s' * M.reach π ((a, s') :: τ) ≤
            t * ∑ s', M.P (M.last τ) a s' * M.reach π₁ ((a, s') :: τ) +
            (1 - t) * ∑ s', M.P (M.last τ) a s' * M.reach π₂ ((a, s') :: τ) := by
          refine sum_mix_le _ _ _ fun s' => ?_
          rw [mul_left_comm t, mul_left_comm (1 - t), ← mul_add]
          gcongr
          by_cases hcp : (a, s') :: τ <:+ p
          · exact ih _ hcp (by simp; omega)
          · have hagree : ∀ ρ : Policy S Act, (∀ τ', ¬ p <:+ τ' → π τ' = ρ τ') →
                M.reach π ((a, s') :: τ) = M.reach ρ ((a, s') :: τ) := fun ρ hρ =>
              M.reach_congr_ext fun τ' hτ' => hρ τ' fun hp' => by
                rcases List.suffix_or_suffix_of_suffix hp' hτ' with h' | h'
                · have l1 := h'.length_le
                  simp at l1
                  exact hcp ((h'.eq_of_length_le (by simp; omega)) ▸ List.suffix_rfl)
                · exact hcp h'
            rw [← hagree π₁ fun τ' h => (hout τ' h).1, ← hagree π₂ fun τ' h => (hout τ' h).2,
              mix_self ht]
        calc π τ a * ∑ s', M.P (M.last τ) a s' * M.reach π ((a, s') :: τ)
            ≤ π τ a * (t * ∑ s', M.P (M.last τ) a s' * M.reach π₁ ((a, s') :: τ) +
              (1 - t) * ∑ s', M.P (M.last τ) a s' * M.reach π₂ ((a, s') :: τ)) := by gcongr
          _ = _ := by ring
  intro τ hτ
  exact key _ τ hτ rfl

/-- If `ρ` plays only safe actions strictly below `p`, its reachability there is at most `V_min`. -/
lemma MDP.reach_le_Vmin_below {ρ : Policy S Act} {p : FinPath S Act}
    (hs : ∀ τ, p <:+ τ → τ ≠ p → M.last τ ∉ M.bad → (ρ τ).support ⊆ M.ActSafe (M.last τ))
    (a : Act) (s : S) : M.reach ρ ((a, s) :: p) ≤ M.Vmin s := by
  classical
  let f : FinPath S Act → ℝ≥0∞ := fun τ => if p <:+ τ ∧ τ ≠ p then M.Vmin (M.last τ) else 1
  have hf1 : ∀ τ, f τ ≤ 1 := fun τ => by
    simp only [f]; split_ifs
    · exact M.Vmin_le_one _
    · exact le_rfl
  have hext : ∀ τ b s', p <:+ τ → p <:+ (b, s') :: τ ∧ (b, s') :: τ ≠ p := fun τ b s' hτ =>
    ⟨hτ.trans (List.suffix_cons _ _), fun e => by
      have := hτ.length_le; rw [← e] at this; simp at this⟩
  have hsuper : ∀ τ, (if M.last τ ∈ M.bad then 1 else
      ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)) ≤ f τ := by
    intro τ
    by_cases hb : M.last τ ∈ M.bad
    · rw [if_pos hb]; simp only [f]; split_ifs
      · rw [M.Vmin_bad hb]
      · exact le_rfl
    rw [if_neg hb]
    by_cases hτ : p <:+ τ ∧ τ ≠ p
    · have hfτ : f τ = M.Vmin (M.last τ) := if_pos hτ
      rw [hfτ]
      refine le_of_eq ?_
      calc ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)
          = ∑ b, ρ τ b * M.Vmin (M.last τ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hρb : ρ τ b = 0
            · simp [hρb]
            · congr 1
              have hsafe := hs τ hτ.1 hτ.2 hb ((PMF.mem_support_iff _ _).2 hρb)
              rw [← show ∑ s', M.P (M.last τ) b s' * M.Vmin s' = M.Vmin (M.last τ) from hsafe]
              refine Finset.sum_congr rfl fun s' _ => ?_
              simp only [f, if_pos (hext τ b s' hτ.1), MDP.last_cons]
        _ = M.Vmin (M.last τ) := by rw [← Finset.sum_mul, pmf_sum_one, one_mul]
    · have hfτ : f τ = 1 := if_neg hτ
      rw [hfτ]
      calc ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * f ((b, s') :: τ)
          ≤ ∑ b, ρ τ b * ∑ s', M.P (M.last τ) b s' * 1 := by gcongr with b _ s' _; exact hf1 _
        _ = 1 := by simp [pmf_sum_one]
  have := M.reach_le_of_super ρ f hsuper ((a, s) :: p)
  simpa [f, hext p a s List.suffix_rfl] using this

/-- Histories agree if the policies agree on strict prefixes. -/
lemma histOf_congr' {π π' : Policy S Act} :
    ∀ {τ : FinPath S Act}, (∀ τ', τ' <:+ τ → τ'.length < τ.length → π τ' = π' τ') →
      histOf π τ = histOf π' τ
  | [], _ => rfl
  | (a, s) :: τ, h => by
    show (π τ, a, s) :: histOf π τ = (π' τ, a, s) :: histOf π' τ
    rw [h τ (List.suffix_cons _ _) (by simp),
      histOf_congr' fun τ' h' hl => h τ' (h'.trans (List.suffix_cons _ _)) (by simp; omega)]

/-- A policy consistent with `histOf ρ τ` agrees with `ρ` on strict prefixes of `τ`. -/
lemma consistent_histOf_eq {ρ π' : Policy S Act} :
    ∀ {τ : FinPath S Act}, Consistent (histOf ρ τ) π' →
      ∀ τ', τ' <:+ τ → τ'.length < τ.length → π' τ' = ρ τ'
  | [], _, τ', _, hl => by simp at hl
  | (a, s) :: τ, ⟨hd, hc⟩, τ', h', hl => by
    rw [path_histOf] at hd
    rcases List.suffix_cons_iff.1 h' with e | h''
    · subst e; simp at hl
    · by_cases el : τ'.length = τ.length
      · rw [h''.eq_of_length el]; exact hd.symm
      · exact consistent_histOf_eq hc τ' h'' (by have := h''.length_le; omega)

/-- Splicing: play `e` at `p`, `χ` strictly below `p`, and `ρ` elsewhere. -/
noncomputable def splice (p : FinPath S Act) (e : PMF Act) (χ ρ : Policy S Act) :
    Policy S Act := fun τ =>
  open Classical in if τ = p then e else if p <:+ τ then χ τ else ρ τ

section splice
variable {p : FinPath S Act} {e : PMF Act} {χ ρ : Policy S Act}

lemma splice_self : splice p e χ ρ p = e := by simp [splice]
lemma splice_below {τ : FinPath S Act} (h : p <:+ τ) (hne : τ ≠ p) : splice p e χ ρ τ = χ τ := by
  simp [splice, hne, h]
lemma splice_out {τ : FinPath S Act} (h : ¬ p <:+ τ) : splice p e χ ρ τ = ρ τ := by
  have : τ ≠ p := fun e => h (e ▸ List.suffix_rfl)
  simp [splice, this, h]

lemma histOf_splice_out {τ : FinPath S Act} (h : ¬ p <:+ τ ∨ τ = p) :
    histOf (splice p e χ ρ) τ = histOf ρ τ := by
  refine histOf_congr' fun τ' h' hl => splice_out fun hp => ?_
  rcases h with h | rfl
  · exact h (hp.trans h')
  · have := hp.length_le; omega

end splice

/-- The safe default choice: (a fixed action) restricted to the safe actions. -/
noncomputable def MDP.safeChoice : Policy S Act := fun τ =>
  restrict (PMF.pure (Classical.arbitrary Act)) (M.ActSafe (M.last τ))

lemma MDP.keep_safeChoice {ρ : Policy S Act} {σ : Shield S Act} (hσ : Canonical M.projSafe σ) (τ : FinPath S Act) :
    σ (histOf ρ τ) (M.safeChoice τ) = M.safeChoice τ := by
  rcases hσ.mem (histOf ρ τ) (M.safeChoice τ) with e | e
  · exact e
  · rw [e]; simp only [MDP.projSafe, MDP.safeChoice, path_histOf]; exact restrict_idem _ _

/-- The shield that additionally keeps the pair `(h, d)`. -/
noncomputable def addKeep (σ : Shield S Act) (h : Hist S Act) (d : PMF Act) : Shield S Act :=
  fun x e => open Classical in if x = h ∧ e = d then e else σ x e

section addKeep
variable {σ : Shield S Act} {h x : Hist S Act} {d e : PMF Act}

lemma addKeep_of_keep (k : σ x e = e) : addKeep σ h d x e = e := by
  unfold addKeep; split_ifs
  · rfl
  · exact k

lemma keep_of_addKeep (k : addKeep σ h d x e = e) (hne : ¬ (x = h ∧ e = d)) : σ x e = e := by
  unfold addKeep at k; rwa [if_neg hne] at k

lemma allow_addKeep : σ.Allow ⊆ (addKeep σ h d).Allow := fun _ hπ =>
  (Shield.mem_allow_iff _).2 fun τ => addKeep_of_keep ((Shield.mem_allow_iff _).1 hπ τ)

end addKeep

/-- Saturated canonical shields: safe, and no safe canonical shield allows strictly more. -/
def MDP.Saturated (ν : ℝ≥0∞) (σ : CShield M.projSafe) : Prop :=
  StrongSafe M σ.1 ν ∧ ∀ π, π ∉ σ.1.Allow → ¬ ∃ σ' : CShield M.projSafe, StrongSafe M σ'.1 ν ∧
    σ.1.Allow ∪ {π} ⊆ σ'.1.Allow

/-- **Lemma 6.** The choices a saturated shield keeps at a history form a convex set. -/
theorem MDP.saturated_convex {ν : ℝ≥0∞} {σ : CShield M.projSafe} (hsat : M.Saturated ν σ)
    (h : Hist S Act) {d d₁ d₂ : PMF Act} {t : ℝ≥0∞} (ht : t ≤ 1)
    (hd : ∀ a, d a = t * d₁ a + (1 - t) * d₂ a)
    (h₁ : σ.1 h d₁ = d₁) (h₂ : σ.1 h d₂ = d₂) : σ.1 h d = d := by
  classical
  by_contra hne
  set p := Hist.path h with hp_def
  have hproj := M.projSafe_idem
  have hnot : ∀ π ∈ σ.1.Allow, Consistent h π → π p ≠ d := by
    intro π hπ hc e
    apply hne
    have k := (Shield.mem_allow_iff _).1 hπ p
    rwa [← hc.eq_histOf, e] at k
  obtain ⟨π₀, hπ₀, hc₀⟩ : ∃ π ∈ σ.1.Allow, Consistent h π := by
    by_contra hn
    apply hne
    have u := σ.2.unreach h
    rw [u d hn]
    have e₁ : M.projSafe h d₁ = d₁ := (u d₁ hn).symm.trans h₁
    have e₂ : M.projSafe h d₂ = d₂ := (u d₂ hn).symm.trans h₂
    exact restrict_convex hd e₁ e₂
  have hc_ρ₀ : Consistent h (splice p d M.safeChoice π₀) :=
    Consistent.congr (fun τ _ hl => (splice_out fun hp' => by
      have := hp'.length_le; rw [← hp_def] at hl; omega).symm) hc₀
  have hh₀ : histOf (splice p d M.safeChoice π₀) p = h := hc_ρ₀.eq_histOf.symm
  have hallow₀ : splice p d M.safeChoice π₀ ∈ (addKeep σ.1 h d).Allow := by
    rw [Shield.mem_allow_iff]; intro τ
    by_cases hτp : τ = p
    · rw [hτp, hh₀, splice_self]; simp [addKeep]
    by_cases hpτ : p <:+ τ
    · rw [splice_below hpτ hτp]; exact addKeep_of_keep (M.keep_safeChoice σ.2 τ)
    · rw [splice_out hpτ, histOf_splice_out (Or.inl hpτ)]
      exact addKeep_of_keep ((Shield.mem_allow_iff _).1 hπ₀ τ)
  have hnallow₀ : splice p d M.safeChoice π₀ ∉ σ.1.Allow := fun hm => hne (by
    have := (Shield.mem_allow_iff _).1 hm p; rwa [hh₀, splice_self] at this)
  have hsub : σ.1.Allow ⊆ (addKeep σ.1 h d).Allow := allow_addKeep
  have hcan : Canonical M.projSafe (addKeep σ.1 h d) := by
    refine ⟨fun x e => ?_, fun x e hn => ?_⟩
    · simp only [addKeep]; split_ifs
      · exact Or.inl rfl
      · exact σ.2.mem x e
    · simp only [addKeep]; split_ifs with hxe
      · exact absurd ⟨_, hallow₀, hxe.1 ▸ hc_ρ₀⟩ hn
      · exact σ.2.unreach x e fun ⟨π, hπ, hc⟩ => hn ⟨π, hsub hπ, hc⟩
  have hsafeσ : σ.1.Allow ⊆ M.Safe ν := (M.strongSafe_iff_allow ν σ.2).1 hsat.1
  have hsafe' : StrongSafe M (addKeep σ.1 h d) ν := by
    rw [M.strongSafe_iff_allow ν hcan]
    intro ρ hρ
    have hk := (Shield.mem_allow_iff _).1 hρ
    have hkσ : ∀ τ, τ ≠ p → σ.1 (histOf ρ τ) (ρ τ) = ρ τ := fun τ hτ =>
      keep_of_addKeep (hk τ) fun ⟨e, _⟩ => hτ (by rw [← path_histOf ρ τ, e])
    by_cases hρh : histOf ρ p = h ∧ ρ p = d
    swap
    · apply hsafeσ
      rw [Shield.mem_allow_iff]; intro τ
      by_cases hτ : τ = p
      · rw [hτ]; exact keep_of_addKeep (hk p) hρh
      · exact hkσ τ hτ
    obtain ⟨hhρ, hdρ⟩ := hρh
    have hcρ : Consistent h ρ := hhρ ▸ consistent_histOf ρ p
    have hsafeρ : ∀ τ, p <:+ τ → τ ≠ p → M.last τ ∉ M.bad →
        (ρ τ).support ⊆ M.ActSafe (M.last τ) := by
      intro τ hpτ hτp hb
      rcases (σ.2.fix_iff M.projSafe hproj _ _).1 (hkσ τ hτp) with e | ⟨π', hπ', hc', -⟩
      · have := restrict_support_subset (d := ρ τ) (M.actSafe_nonempty hb)
        simp only [MDP.projSafe, path_histOf] at e
        rwa [e] at this
      · exfalso
        have hl : p.length < τ.length := by
          rcases Nat.lt_or_eq_of_le hpτ.length_le with h' | h'
          · exact h'
          · exact absurd (hpτ.eq_of_length h').symm hτp
        have hagree := consistent_histOf_eq hc'
        refine hnot π' hπ' ?_ ?_
        · exact Consistent.congr (fun τ' h' hl' =>
            (hagree τ' (h'.trans hpτ) (by rw [← hp_def] at hl'; omega)).symm) hcρ
        · rw [hagree p hpτ hl, hdρ]
    have hallow_i : ∀ e, σ.1 h e = e → splice p e M.safeChoice ρ ∈ σ.1.Allow := by
      intro e he
      rw [Shield.mem_allow_iff]; intro τ
      by_cases hτp : τ = p
      · rw [hτp, histOf_splice_out (Or.inr rfl), hhρ, splice_self]; exact he
      by_cases hpτ : p <:+ τ
      · rw [splice_below hpτ hτp]; exact M.keep_safeChoice σ.2 τ
      · rw [splice_out hpτ, histOf_splice_out (Or.inl hpτ)]; exact hkσ τ hτp
    have hs₁ : M.prob (splice p d₁ M.safeChoice ρ) ≤ ν := hsafeσ (hallow_i d₁ h₁)
    have hs₂ : M.prob (splice p d₂ M.safeChoice ρ) ≤ ν := hsafeσ (hallow_i d₂ h₂)
    have hbelow : ∀ e a s, M.reach ρ ((a, s) :: p) ≤
        M.reach (splice p e M.safeChoice ρ) ((a, s) :: p) := fun e a s =>
      (M.reach_le_Vmin_below hsafeρ a s).trans
        (by simpa using M.Vmin_le_reach (splice p e M.safeChoice ρ) ((a, s) :: p))
    have key := M.reach_mix_le (π := ρ) (π₁ := splice p d₁ M.safeChoice ρ)
      (π₂ := splice p d₂ M.safeChoice ρ) ht
      (fun τ hτ => ⟨(splice_out hτ).symm, (splice_out hτ).symm⟩)
      (fun a => by rw [splice_self, splice_self, hdρ, hd])
      (hbelow d₁) (hbelow d₂) [] List.nil_suffix
    show M.prob ρ ≤ ν
    calc M.prob ρ ≤ t * M.prob (splice p d₁ M.safeChoice ρ) +
          (1 - t) * M.prob (splice p d₂ M.safeChoice ρ) := key
      _ ≤ t * ν + (1 - t) * ν := by gcongr
      _ = ν := mix_self ht ν
  exact hsat.2 _ hnallow₀ ⟨⟨addKeep σ.1 h d, hcan⟩, hsafe',
    Set.union_subset hsub (Set.singleton_subset_iff.2 hallow₀)⟩

end ProbShields
