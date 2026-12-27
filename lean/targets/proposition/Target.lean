import Mathlib

open MeasureTheory ProbabilityTheory Set

def silvaSteinHinge (b x : ℝ) : ℝ := max (x - b) 0

noncomputable def silvaSteinHingeMean (b : ℝ) : ℝ :=
  ∫ t, silvaSteinHinge b t ∂gaussianReal 0 1

noncomputable def silvaSteinSolution (b x : ℝ) : ℝ :=
  Real.exp (x^2 / 2) *
    ∫ t in Iic x, (silvaSteinHinge b t - silvaSteinHingeMean b) * Real.exp (-t^2 / 2)

def wishpool_target_prop : Prop :=
  ∀ b : ℝ,
    (∃ B ≥ 0, ∀ x : ℝ, |silvaSteinSolution b x| ≤ B) ∧
    Differentiable ℝ (silvaSteinSolution b) ∧
    ∀ x : ℝ, deriv (silvaSteinSolution b) x - x * silvaSteinSolution b x =
      silvaSteinHinge b x - silvaSteinHingeMean b
