-- Name: <insert your name here>

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public import Mathlib

open BigOperators Function Set Real Topology Filter
open ENNReal MeasureTheory Interval intervalIntegral
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section

#click_suggestions

/-
Hand in solutions to the exercises below. Deadline: 13.01.2026
-/

/-! # Exercises to practice -/

section

/- There are special cases of the change of variables theorems for affine transformations
(but you can also use the change of variable theorem from the lecture) -/
example (a b : ℝ) :
    ∫ x in a..b, sin (x / 2 + 3) =
    2 * cos (a / 2 + 3) - 2 * cos (b / 2  + 3) := by
  sorry

/- Use the change of variables theorem for this exercise. -/
example (f : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫ x in s, exp x * f (exp x) = ∫ y in exp '' s, f y := by
  sorry

example (x : ℝ) : ∫ t in 0..x, t * exp t = (x - 1) * exp x + 1 := by
  sorry

example (a b : ℝ) : ∫ x in a..b, 2 * x * exp (x ^ 2) =
    exp (b ^ 2) - exp (a ^ 2) := by
  sorry

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, 1 / x + 1 / x ^ 2 =
  log b + 1 / a - log a - 1 / b := by
  have : 0 ∉ [[a, b]] := by sorry
  sorry


end


/-! # Exercises to hand in -/

/-
There are just two exercises to hand in.
Also work on your project.
-/

/- Prove the following using the change of variables theorem. -/
lemma change_of_variables_exercise (f : ℝ → ℝ) :
    ∫ x in 0..π, sin x * f (cos x) = ∫ y in -1..1, f y := by
  sorry

/-
Let's prove a continuity goal that is more complex than a single fun_prop!
-/
def f (x : ℝ) : ℝ := if x > 0 then exp (-x⁻¹) else 0

lemma piecewise_continuity_exercise : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain (h_neg | rfl | h_pos) := lt_trichotomy x 0
  · -- if x < 0, then f = 0 in a neighborhood of x
    sorry
  · -- if x = 0, we can show that f is continuous at x when restricted
    -- to (-∞, 0] and (0, ∞)
    have hf_pos : ContinuousWithinAt f (Iic 0) 0 := by
      sorry
    have hf_neg : ContinuousWithinAt f (Ioi 0) 0 := by
      sorry
    rw [←continuousWithinAt_univ, ←Set.Iic_union_Ioi]
    exact hf_pos.union hf_neg
  · -- if x > 0, then f = exp (-(·)⁻¹) in a neighborhood of x
    sorry

