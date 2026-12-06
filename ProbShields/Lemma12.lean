/-
Lemma 12: `Pr^π(τs) · E^π[f | τs] ≥ Pr^π(τsα̂ŝ) · f(τsα̂ŝ)` for non-negative `f`.
The one-step conditional expectation is written out explicitly; `Pr^π(τsα̂ŝ)` is
`Pr^π(τs) · π(τs)(α̂) · P(s, α̂, ŝ)`.
-/
import ProbShields.Basic

open scoped ENNReal

namespace ProbShields

variable {S Act : Type*} (M : MDP S Act) [Fintype S] [Fintype Act]

/-- **Lemma 12.** -/
theorem MDP.lemma12 (π : Policy S Act) (pr : ℝ≥0∞) (f : FinPath S Act → ℝ≥0∞)
    (τ : FinPath S Act) (a : Act) (s' : S) :
    pr * π τ a * M.P (M.last τ) a s' * f ((a, s') :: τ) ≤
      pr * ∑ b, π τ b * ∑ t, M.P (M.last τ) b t * f ((b, t) :: τ) := by
  rw [mul_assoc, mul_assoc]
  gcongr pr * ?_
  calc π τ a * (M.P (M.last τ) a s' * f ((a, s') :: τ))
      ≤ π τ a * ∑ t, M.P (M.last τ) a t * f ((a, t) :: τ) := by
        gcongr
        exact Finset.single_le_sum (f := fun t => M.P (M.last τ) a t * f ((a, t) :: τ))
          (fun _ _ => zero_le) (Finset.mem_univ s')
    _ ≤ _ := Finset.single_le_sum (f := fun b => π τ b * ∑ t, M.P (M.last τ) b t * f ((b, t) :: τ))
          (fun _ _ => zero_le) (Finset.mem_univ a)

end ProbShields
