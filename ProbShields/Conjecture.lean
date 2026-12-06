/-
Conjecture 1 (`σ_pess = ⨅ SatShields`) is false.

On the MDP of `PessCounter` (ν = 1/2), the policy `π` (mixing `a`/`e` at `s0`, then `z`/`w`
w.p. 1/4, 3/4 at `s0 a s1`) is allowed by every saturated shield:
* `([], pure e)` is kept, since every policy passing it is safe; `([], pure a)` is a safe-action
  choice; so `([], d0)` is kept by convexity (Lemma 6);
* `([(d0, a, s1)], d1)` is kept, since every policy passing it has risk exactly 1/2.
Hence `π` is allowed by the meet of all saturated shields, but the pessimistic shield blocks `π`
at the root.
-/
import ProbShields.Thm7
import ProbShields.PessCounter

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] [Nonempty Act]
set_option linter.unusedSectionVars false

/-- A saturated shield keeps `(histOf π τ, π τ)` if it keeps `π`'s earlier choices and every
policy passing through this pair is safe. -/
theorem MDP.saturated_keep_of_safe {ν : ℝ≥0∞} {σ : CShield M.projSafe}
    (hsat : M.Saturated ν σ) (π : Policy S Act) (τ : FinPath S Act)
    (hpre : ∀ τ', τ' <:+ τ → τ'.length < τ.length → σ.1 (histOf π τ') (π τ') = π τ')
    (hsafe : ∀ ρ : Policy S Act, histOf ρ τ = histOf π τ → ρ τ = π τ → ρ ∈ M.Safe ν) :
    σ.1 (histOf π τ) (π τ) = π τ := by
  classical
  by_contra hne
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
    · exact hsafe ρ hρh.1 hρh.2
    · refine (M.strongSafe_iff_allow ν σ.2).1 hsat.1 ?_
      rw [Shield.mem_allow_iff]; intro τ'
      refine keep_of_addKeep (hk τ') fun ⟨e1, e2⟩ => hρh ?_
      have : τ' = τ := by
        have := congrArg Hist.path e1; simpa using this
      subst this; exact ⟨e1, e2⟩
  exact hsat.2 ρ₀ hnallow₀ ⟨⟨_, hcan⟩, hsafe',
    Set.union_subset hsub (Set.singleton_subset_iff.2 hallow₀)⟩

/-- The track shield of a policy allowed by `σ` lies below `σ`. -/
lemma MDP.trackShield_le {σ : CShield M.projSafe} {π : Policy S Act} (hπ : π ∈ σ.1.Allow) :
    (M.trackShield π).Allow ⊆ σ.1.Allow := by
  intro ρ hρ
  rw [Shield.mem_allow_iff] at hρ ⊢
  intro τ
  have e := hρ τ
  unfold MDP.trackShield at e
  split_ifs at e with hc
  · obtain ⟨h1, h2⟩ := hc
    simp only [path_histOf] at h1 h2
    rw [h1, h2]
    exact (Shield.mem_allow_iff _).1 hπ τ
  · exact (σ.2.mem _ _).elim id fun h => h.trans e

end ProbShields

namespace ProbShields.PessCounter

open St A

lemma z_safe : ∀ s : St, z ∈ M.ActSafe s
  | s0 => by rw [actSafe_s0]; simp
  | s1 => by rw [actSafe_s1]; simp
  | s3 => by
    show ∑ s', M.P s3 z s' * M.Vmin s' = M.Vmin s3
    rw [M.Vmin_bellman (s := s3) (by simp)]
    simp [show ∀ x, M.P s3 x = coin from fun _ => rfl]
  | good => by
    show ∑ s', M.P good z s' * M.Vmin s' = M.Vmin good
    simp [show M.P good z = PMF.pure good from rfl, PMF.pure_apply]
  | bad => by
    show ∑ s', M.P bad z s' * M.Vmin s' = M.Vmin bad
    simp [show M.P bad z = PMF.pure bad from rfl, PMF.pure_apply]

lemma reach_eq (ρ : Policy St A) :
    M.prob ρ = ∑ x, ρ [] x * (if x = e then 4⁻¹ else ρ [(x, s1)] w) :=
  reach_s0' M rfl rfl ρ rfl

/-- Every saturated shield (ν = 1/2) allows `π`. -/
theorem saturated_allows_π {σ : CShield M.projSafe} (hsat : M.Saturated 2⁻¹ σ) :
    π ∈ σ.1.Allow := by
  classical
  have hπ0 : π [] = d0 := by simp [π]
  have hπ1 : π [(a, s1)] = d1 := by simp [π]
  -- `([], pure e)` is kept: every policy passing it has risk 1/4
  have ke : σ.1 [] (PMF.pure e) = PMF.pure e := by
    have := M.saturated_keep_of_safe hsat (fun _ => PMF.pure e) []
      (fun τ' _ hl => by simp at hl) (fun ρ _ h0 => by
        show M.prob ρ ≤ 2⁻¹
        rw [reach_eq, h0]
        simp only [PMF.pure_apply]
        rw [sum_A]; simp
        norm_num)
    simpa [histOf] using this
  -- `([], pure a)` is a safe-action choice
  have ka : σ.1 [] (PMF.pure a) = PMF.pure a := by
    have hp : M.projSafe [] (PMF.pure a) = PMF.pure a :=
      restrict_of_support (by
        show (PMF.pure a).support ⊆ M.ActSafe s0
        rw [actSafe_s0, PMF.support_pure]; simp)
    exact (σ.2.mem _ _).elim id fun h => h.trans hp
  -- hence `([], d0)` is kept (Lemma 6)
  have k0 : σ.1 [] d0 = d0 := by
    refine M.saturated_convex hsat [] (t := 2⁻¹) (by norm_num) (fun x => ?_) ka ke
    rw [d0_apply, ENNReal.one_sub_inv_two]
    cases x <;> simp [PMF.pure_apply]
  -- `([(d0, a, s1)], d1)` is kept: every policy passing it has risk 1/2
  have k1 : σ.1 (histOf π [(a, s1)]) (π [(a, s1)]) = π [(a, s1)] := by
    refine M.saturated_keep_of_safe hsat π [(a, s1)] (fun τ' h' hl => ?_) (fun ρ hh h1 => ?_)
    · rcases List.suffix_cons_iff.1 h' with rfl | h''
      · simp at hl
      · rw [List.suffix_nil.1 h'', hπ0]; exact k0
    · have h0 : ρ [] = d0 := by
        have := congrArg (fun h : Hist St A => h.head?) hh
        simpa [histOf, hπ0] using this
      show M.prob ρ ≤ 2⁻¹
      rw [reach_eq, sum_A, h0, h1, hπ1]
      simp [d0_apply, d1_apply]
      rw [← mul_add, tsub_add_cancel_of_le (by norm_num), mul_one,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [Shield.mem_allow_iff]
  intro τ
  by_cases h0 : τ = []
  · subst h0; rw [hπ0]; exact k0
  by_cases h1 : τ = [(a, s1)]
  · subst h1; exact k1
  have hz : π τ = PMF.pure z := by simp [π, h0, h1]
  rw [hz]
  have hp : M.projSafe (histOf π τ) (PMF.pure z) = PMF.pure z :=
    restrict_of_support (by simpa [PMF.support_pure] using z_safe _)
  exact (σ.2.mem _ _).elim id fun h => h.trans hp

/-- **Conjecture 1 is false**: the pessimistic shield is not the meet of the saturated shields
(as allow sets; the meet is taken in the complete lattice of canonical shields, Theorem 6). -/
theorem conjecture1_false :
    letI := CShield.completeLattice (proj := M.projSafe) M.projSafe_idem
    (M.pessShield 2⁻¹).Allow ≠ (sInf {σ : CShield M.projSafe | M.Saturated 2⁻¹ σ}).1.Allow := by
  let _ := CShield.completeLattice (proj := M.projSafe) M.projSafe_idem
  intro h
  have hle : (M.trackShield π).Allow ⊆
      (sInf {σ : CShield M.projSafe | M.Saturated 2⁻¹ σ}).1.Allow :=
    le_sInf (α := CShield M.projSafe) (a := ⟨M.trackShield π, M.canonical_trackShield π⟩)
      fun σ hσ => M.trackShield_le (saturated_allows_π hσ)
  have hin : π ∈ (sInf {σ : CShield M.projSafe | M.Saturated 2⁻¹ σ}).1.Allow :=
    hle (M.allow_trackShield π)
  rw [← h] at hin
  have := congrFun hin []
  rw [pess_T0] at this
  have h2 := DFunLike.congr_fun this e
  simp [π, d0_apply, PMF.pure_apply] at h2
  exact absurd h2.symm (by norm_num)

end ProbShields.PessCounter
