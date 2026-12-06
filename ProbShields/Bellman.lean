/-
Reachability infrastructure: monotonicity, the fixpoint equation, shifting policies, and the
Bellman equation for `V_min`.
-/
import ProbShields.Values

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act)
variable [Fintype S] [Fintype Act] [DecidablePred (· ∈ M.bad)]

lemma MDP.reachN_zero (π : Policy S Act) (τ : FinPath S Act) :
    M.reachN π 0 τ = if M.last τ ∈ M.bad then 1 else 0 := by
  rw [MDP.reachN.eq_def]

lemma MDP.reachN_succ (π : Policy S Act) (n : ℕ) (τ : FinPath S Act) :
    M.reachN π (n + 1) τ = if M.last τ ∈ M.bad then 1 else
      ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * M.reachN π n ((a, s') :: τ) := by
  rw [MDP.reachN.eq_def]

lemma MDP.reachN_mono_succ (π : Policy S Act) (n : ℕ) :
    ∀ τ, M.reachN π n τ ≤ M.reachN π (n + 1) τ := by
  induction n with
  | zero => intro τ; rw [M.reachN_zero, M.reachN_succ]; split_ifs <;> simp
  | succ n ih =>
    intro τ
    rw [M.reachN_succ, M.reachN_succ]
    split_ifs
    · rfl
    · exact Finset.sum_le_sum fun a _ => mul_le_mul_right
        (Finset.sum_le_sum fun s _ => mul_le_mul_right (ih _) _) _

lemma MDP.reachN_mono (π : Policy S Act) (τ : FinPath S Act) :
    Monotone fun n => M.reachN π n τ :=
  monotone_nat_of_le_succ fun n => M.reachN_mono_succ π n τ

/-- The fixpoint equation for indefinite-horizon reachability. -/
lemma MDP.reach_eq (π : Policy S Act) (τ : FinPath S Act) :
    M.reach π τ = if M.last τ ∈ M.bad then 1 else
      ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * M.reach π ((a, s') :: τ) := by
  split_ifs with hb
  · simp [MDP.reach, M.reachN_of_bad π _ hb]
  have inner : ∀ a, ∑ s', M.P (M.last τ) a s' * M.reach π ((a, s') :: τ) =
      ⨆ n, ∑ s', M.P (M.last τ) a s' * M.reachN π n ((a, s') :: τ) := by
    intro a
    simp only [MDP.reach, ENNReal.mul_iSup]
    exact ENNReal.finsetSum_iSup_of_monotone fun s' m k hmk =>
      mul_le_mul_right (M.reachN_mono π _ hmk) _
  have outer : ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * M.reach π ((a, s') :: τ) =
      ⨆ n, ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * M.reachN π n ((a, s') :: τ) := by
    simp only [inner, ENNReal.mul_iSup]
    exact ENNReal.finsetSum_iSup_of_monotone fun a m k hmk => mul_le_mul_right
      (Finset.sum_le_sum fun s' _ => mul_le_mul_right (M.reachN_mono π _ hmk) _) _
  rw [outer, MDP.reach, ← (M.reachN_mono π τ).iSup_nat_add 1]
  simp only [M.reachN_succ, hb, ite_false]

/-- Continuing the path `τ₀` under `π` is the same as running the shifted policy from
`last τ₀`. -/
def shift (π : Policy S Act) (τ₀ : FinPath S Act) : Policy S Act := fun τ => π (τ ++ τ₀)

lemma MDP.last_append (τ τ₀ : FinPath S Act) :
    M.last (τ ++ τ₀) = (M.from (M.last τ₀)).last τ := by
  cases τ <;> rfl

lemma MDP.reachN_shift (π : Policy S Act) (τ₀ : FinPath S Act) (n : ℕ) :
    ∀ τ, M.reachN π n (τ ++ τ₀) = (M.from (M.last τ₀)).reachN (shift π τ₀) n τ := by
  induction n with
  | zero => intro τ; rw [M.reachN_zero, MDP.reachN_zero, M.last_append]; rfl
  | succ n ih =>
    intro τ
    rw [M.reachN_succ, MDP.reachN_succ, M.last_append]
    simp only [MDP.from_bad, MDP.from_P, shift]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← ih]; rfl

lemma MDP.reach_shift (π : Policy S Act) (τ₀ : FinPath S Act) :
    M.reach π τ₀ = (M.from (M.last τ₀)).prob (shift π τ₀) := by
  simp only [MDP.reach, MDP.prob]
  congr 1; funext n
  simpa using M.reachN_shift π τ₀ n []

lemma MDP.Vmin_le_reach (π : Policy S Act) (τ : FinPath S Act) :
    M.Vmin (M.last τ) ≤ M.reach π τ := by
  rw [M.reach_shift]; exact iInf_le _ _

lemma MDP.reachN_le_one (π : Policy S Act) (n : ℕ) : ∀ τ, M.reachN π n τ ≤ 1 := by
  induction n with
  | zero => intro τ; rw [M.reachN_zero]; split_ifs <;> simp
  | succ n ih =>
    intro τ
    rw [M.reachN_succ]
    split_ifs
    · rfl
    calc ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * M.reachN π n ((a, s') :: τ)
        ≤ ∑ a, π τ a * ∑ s', M.P (M.last τ) a s' * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_right
            (Finset.sum_le_sum fun s' _ => mul_le_mul_right (ih _) _) _
      _ = 1 := by
        have h1 : ∀ a, ∑ s', M.P (M.last τ) a s' = 1 := fun a => by
          simpa using (M.P (M.last τ) a).tsum_coe
        simpa [h1] using (π τ).tsum_coe

lemma MDP.Vmin_le_one [Nonempty Act] (s : S) : M.Vmin s ≤ 1 :=
  (iInf_le _ fun _ => PMF.pure (Classical.arbitrary Act)).trans
    (iSup_le fun n => (M.from s).reachN_le_one _ n [])

/-- **Bellman equation** for `V_min` at non-bad states. -/
theorem MDP.Vmin_bellman [Nonempty Act] {s : S} (hs : s ∉ M.bad) :
    M.Vmin s = ⨅ a, ∑ s', M.P s a s' * M.Vmin s' := by
  classical
  have hsum : ∀ d : PMF Act, ∑ a, d a = 1 := fun d => by
    simpa using d.tsum_coe
  have hsumS : ∀ (s : S) (a : Act), ∑ s', M.P s a s' = 1 := fun s a => by
    simpa using (M.P s a).tsum_coe
  apply le_antisymm
  · -- combine ε-optimal policies for the successors
    refine le_iInf fun a => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hlt : ∀ s', ∃ ρ : Policy S Act, (M.from s').prob ρ < M.Vmin s' + ε := by
      intro s'
      have hV : M.Vmin s' < M.Vmin s' + ε := by
        exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (M.Vmin_le_one s'))
          (by simpa using hε.ne')
      exact iInf_lt_iff.1 hV
    choose ρ hρ using hlt
    let π : Policy S Act := fun τ => match τ.reverse with
      | [] => PMF.pure a
      | (_, s') :: rest => ρ s' rest.reverse
    have hshift : ∀ b s', shift π [(b, s')] = ρ s' := by
      intro b s'; funext τ; simp [shift, π]
    calc M.Vmin s ≤ (M.from s).prob π := iInf_le _ π
      _ = ∑ s', M.P s a s' * (M.from s').prob (ρ s') := by
        rw [MDP.prob, MDP.reach_eq]
        simp only [MDP.last_nil, MDP.from_s₀, MDP.from_bad, hs, ite_false, MDP.from_P]
        rw [show π [] = PMF.pure a from rfl]
        simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [MDP.reach_shift, hshift]; rfl
      _ ≤ ∑ s', M.P s a s' * (M.Vmin s' + ε) :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_right (hρ s').le _
      _ = ∑ s', M.P s a s' * M.Vmin s' + ε := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsumS, one_mul]
  · refine le_iInf fun π => ?_
    rw [MDP.prob, MDP.reach_eq]
    simp only [MDP.last_nil, MDP.from_s₀, MDP.from_bad, hs, ite_false, MDP.from_P]
    calc (⨅ a, ∑ s', M.P s a s' * M.Vmin s')
        = ∑ a, π [] a * ⨅ a, ∑ s', M.P s a s' * M.Vmin s' := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ a, π [] a * ∑ s', M.P s a s' * (M.from s).reach π [(a, s')] := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_right ((iInf_le _ a).trans ?_) _
        refine Finset.sum_le_sum fun s' _ => mul_le_mul_right ?_ _
        exact (M.from s).Vmin_le_reach π [(a, s')]

end ProbShields
