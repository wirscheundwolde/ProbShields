/-
Formalization of "Shields to Guarantee Probabilistic Safety in MDPs"
(Heck, Macák, Andriushchenko, Češka, Junges; arXiv:2605.10888).

Sections 2–3: MDPs, policies, reachability, histories, shields, policy transformers,
allowed policies and history mixing.

## Modelling choices (deviations from the paper)

* Every action is enabled in every state (`P : S → Act → PMF S` is total). A partial
  MDP can be encoded by letting disabled actions behave like some enabled one.
* Finite paths and histories are stored as lists in *reverse* order: the head is the
  most recent step. The initial state `s₀` is fixed by the MDP and not stored.
* Reachability probability is defined as the supremum of the bounded-horizon
  reachability probabilities, which avoids constructing the path measure of the
  induced (infinite) Markov chain. For indefinite-horizon reachability the two agree.
* Probabilities live in `ℝ≥0∞`.
-/
import Mathlib

open scoped ENNReal

namespace ProbShields

/-- A Markov decision process with all actions enabled everywhere,
together with a set of bad states. -/
structure MDP (S Act : Type*) where
  s₀ : S
  P : S → Act → PMF S
  bad : Set S

variable {S Act : Type*} (M : MDP S Act)

/-! ### Paths and policies -/

/-- A finite path `s₀ α₁ s₁ ⋯ αₜ sₜ`, stored newest step first. -/
abbrev FinPath (S Act : Type*) := List (Act × S)

/-- The last state of a path. -/
def MDP.last : FinPath S Act → S
  | [] => M.s₀
  | (_, s) :: _ => s

/-- A (stochastic, history-dependent) policy. -/
abbrev Policy (S Act : Type*) := FinPath S Act → PMF Act

section Reach
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)]

/-- Probability of reaching a bad state within `n` steps, continuing path `τ` under `π`. -/
noncomputable def MDP.reachN (π : Policy S Act) : ℕ → FinPath S Act → ℝ≥0∞
  | n, τ =>
    if M.last τ ∈ M.bad then 1 else
    match n with
    | 0 => 0
    | n + 1 => ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * MDP.reachN π n ((a, s') :: τ)

/-- Probability of eventually reaching a bad state from `τ` under `π`. -/
noncomputable def MDP.reach (π : Policy S Act) (τ : FinPath S Act) : ℝ≥0∞ :=
  ⨆ n, M.reachN π n τ

/-- `Pr^{M^π}(s₀ ⊨ ◇ bad)`. -/
noncomputable def MDP.prob (π : Policy S Act) : ℝ≥0∞ := M.reach π []

/-- Safe policies for threshold `ν`. -/
def MDP.Safe (ν : ℝ≥0∞) : Set (Policy S Act) := {π | M.prob π ≤ ν}

end Reach

/-! ### Histories (Def. 1, 2) -/

/-- A history `s₀ d₁ α₁ s₁ ⋯ sₜ`, newest step first. -/
abbrev Hist (S Act : Type*) := List (PMF Act × Act × S)

/-- `path(h)`. -/
def Hist.path (h : Hist S Act) : FinPath S Act := h.map fun x => x.2

/-- `h` is consistent with `π`: every recorded choice is what `π` plays on the prefix. -/
def Consistent : Hist S Act → Policy S Act → Prop
  | [], _ => True
  | (d, _, _) :: h, π => d = π (Hist.path h) ∧ Consistent h π

/-- The history obtained by annotating path `τ` with the choices of `π`. -/
def histOf (π : Policy S Act) : FinPath S Act → Hist S Act
  | [] => []
  | (a, s) :: τ => (π τ, a, s) :: histOf π τ

@[simp] lemma path_histOf (π : Policy S Act) (τ : FinPath S Act) :
    (histOf π τ).path = τ := by
  induction τ with
  | nil => rfl
  | cons x τ ih => obtain ⟨a, s⟩ := x; simp [histOf, Hist.path] at *; exact ih

lemma consistent_histOf (π : Policy S Act) (τ : FinPath S Act) :
    Consistent (histOf π τ) π := by
  induction τ with
  | nil => trivial
  | cons x τ ih => obtain ⟨a, s⟩ := x; exact ⟨by simp, ih⟩

/-- A consistent history is determined by its path. -/
lemma Consistent.eq_histOf {h : Hist S Act} {π : Policy S Act} (hc : Consistent h π) :
    h = histOf π h.path := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    obtain ⟨d, a, s⟩ := x
    obtain ⟨rfl, hc⟩ := hc
    simp [histOf, Hist.path] at *
    exact ih hc

/-! ### Shields (Def. 3–6) -/

/-- A (post-)shield maps a history and a proposed choice to an executed choice. -/
abbrev Shield (S Act : Type*) := Hist S Act → PMF Act → PMF Act

variable (σ : Shield S Act)

/-- The history the policy transformer feeds to the shield (`hₜ` in Def. 4). -/
def Shield.hist (π : Policy S Act) : FinPath S Act → Hist S Act
  | [] => []
  | (a, s) :: τ => (σ (Shield.hist π τ) (π τ), a, s) :: Shield.hist π τ

/-- The policy transformer `T_σ` (Def. 4). -/
def Shield.T (π : Policy S Act) : Policy S Act := fun τ => σ (σ.hist π τ) (π τ)

lemma Shield.hist_eq_histOf (π : Policy S Act) (τ : FinPath S Act) :
    σ.hist π τ = histOf (σ.T π) τ := by
  induction τ with
  | nil => rfl
  | cons x τ ih => obtain ⟨a, s⟩ := x; simp [Shield.hist, histOf, Shield.T, ih]

/-- `T_σ(π)(τ)` only depends on `π` restricted to prefixes of `τ` (including `τ`). -/
lemma Shield.T_congr {π π' : Policy S Act} {τ : FinPath S Act}
    (h : ∀ τ', τ' <:+ τ → π τ' = π' τ') : σ.T π τ = σ.T π' τ := by
  have key : ∀ τ, (∀ τ', τ' <:+ τ → π τ' = π' τ') → σ.hist π τ = σ.hist π' τ := by
    intro τ
    induction τ with
    | nil => intro _; rfl
    | cons x τ ih =>
      intro h
      obtain ⟨a, s⟩ := x
      have h' : ∀ τ', τ' <:+ τ → π τ' = π' τ' :=
        fun τ' ht => h τ' (ht.trans (List.suffix_cons _ _))
      simp only [Shield.hist, ih h', h τ (List.suffix_cons _ _)]
  simp only [Shield.T, key τ h, h τ (List.suffix_refl _)]

/-- Policies allowed by `σ` (Def. 5). -/
def Shield.Allow : Set (Policy S Act) := {π | σ.T π = π}

/-- History mixing (Def. 6). -/
def mix (P : Set (Policy S Act)) : Set (Policy S Act) :=
  {π | ∀ h : Hist S Act, Consistent h π → ∃ π' ∈ P, Consistent h π'}

lemma subset_mix (P : Set (Policy S Act)) : P ⊆ mix P := fun π hπ _ hc => ⟨π, hπ, hc⟩

/-- Under an allowed policy, the shield sees exactly the policy's own history. -/
lemma Shield.hist_of_allow {π : Policy S Act} (hπ : π ∈ σ.Allow) (τ : FinPath S Act) :
    σ.hist π τ = histOf π τ := by
  rw [Shield.hist_eq_histOf, show σ.T π = π from hπ]

/-- `π ∈ Allow σ` iff the shield never alters `π`'s choice on `π`'s own histories. -/
lemma Shield.mem_allow_iff {π : Policy S Act} :
    π ∈ σ.Allow ↔ ∀ τ, σ (histOf π τ) (π τ) = π τ := by
  constructor
  · intro hπ τ
    have := congrFun hπ τ
    simpa [Shield.T, σ.hist_of_allow hπ] using this
  · intro h
    have key : ∀ τ, σ.hist π τ = histOf π τ := by
      intro τ
      induction τ with
      | nil => rfl
      | cons x τ ih =>
        obtain ⟨a, s⟩ := x
        simp only [Shield.hist, histOf, ih, h τ]
    funext τ
    simp [Shield.T, key, h τ]

/-- **Lemma 1.** Allowed sets are closed under history mixing. -/
theorem Shield.mix_allow_subset [Nonempty Act] [Nonempty S] {P : Set (Policy S Act)} (hP : P ⊆ σ.Allow) :
    mix P ⊆ σ.Allow := by
  intro π hπ
  rw [Shield.mem_allow_iff]
  intro τ
  -- extend the history by one step so that consistency pins down the choice at `τ`
  obtain ⟨π', hπ'P, hc⟩ := hπ ((π τ, Classical.arbitrary Act, Classical.arbitrary S) :: histOf π τ)
    ⟨by simp, consistent_histOf π τ⟩
  obtain ⟨hd, hc⟩ := hc
  simp only [path_histOf] at hd
  have hh : histOf π τ = histOf π' τ := by
    simpa using hc.eq_histOf
  rw [hh, hd]
  exact (Shield.mem_allow_iff σ).1 (hP hπ'P) τ

/-! ### Guarantees (Section 4) -/

section Guarantees
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)] (ν : ℝ≥0∞)

/-- (S+) Strong safety. -/
def StrongSafe : Prop := ∀ π, σ.T π ∈ M.Safe ν

/-- (P+) Strong permissiveness. -/
def StrongPermissive : Prop := M.Safe ν ⊆ σ.Allow

/-- (S−) Weak safety. -/
def WeakSafe : Prop :=
  ∀ π τ, ∃ πs ∈ M.Safe ν, ∀ τ', τ' <:+ τ → πs τ' = σ.T π τ'

/-- (P−) Weak permissiveness. -/
def WeakPermissive : Prop :=
  ∀ π τ, σ.T π τ ≠ π τ → ∃ πu ∉ M.Safe ν, ∀ τ', τ' <:+ τ → πu τ' = π τ'

/-- **Lemma 4**, first part: (S+) ⇒ (S−). -/
theorem weakSafe_of_strongSafe (h : StrongSafe M σ ν) : WeakSafe M σ ν :=
  fun π _ => ⟨σ.T π, h π, fun _ _ => rfl⟩

/-- **Lemma 4**, second part: (P+) ⇒ (P−). -/
theorem weakPermissive_of_strongPermissive (h : StrongPermissive M σ ν) :
    WeakPermissive M σ ν := by
  intro π τ hne
  refine ⟨π, fun hs => hne ?_, fun _ _ => rfl⟩
  exact congrFun (h hs) τ

end Guarantees

end ProbShields
