module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

open Real Function
set_option linter.all false
noncomputable section

#click_suggestions

/-
# Practical Remarks
* This is the last class before the new year.
  Class resumes one 8.1.2027
-/

/- ## Last time

Last time discussed measure theory and integration:
* `∫ x in a..b, f x` is notation for `intervalIntegral f a b volume`
* The fundamental theorems of calculus
  `Continuous.integral_hasStrictDerivAt`
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`
The measure theoretical foundations are summarized by:
* `MeasurableSpace X` is the type of σ-algebras on `X`.
* A `MeasurableSet` is an element of the σ-algebra.
* `OuterMeasure` is a monotone and countably subadditive function
  from `Set X` to `ℝ≤0∞`.
* A `Measure` is an outermeasure which is countably additive on
  measurable sets.
* A `MeasureSpace` is a measurable space along with a choice of measure.
* `volume` is the measure associated with a measure space.
* A function `f : α → β` between measurable spaces is `Measurable`
  if the preimage of any measurable set is measurable.
* A function `f` to a normed group is `Integrable` if it is measurable
  and the integral of `x ↦ ‖f x‖` has finite integral
* `∫ x, f x ∂μ` is notation for the Bochner integral of a function
  to a Banach space.

**Today**: clean code and formalisation best practices

-/


/- ## Code style

A consistant code syle
* requires less mental effort to parse
* makes it easier to understand what code does
* makes collaboration easier

Here is the mathlib style guide:
https://mathlib.org/contribute/style.html
-/



/- Just like in mathematical exposition, a good naming convention is
helpful. What's wrong with this? How can you clean it up? -/

example (f g : Type) (m : f → f → Prop) (a : g → g → Prop)
    (X : f → g) (α x : f) : Prop := m α x → a (X α) (X x)

/- Put a better version here: -/

example (α β : Type) (r : α → α → Prop) (s : β → β → Prop)
    (f : α → β) (a₁ a₂ : α) : Prop := r a₁ a₂ → s (f a₁) (f a₂)





--set_option linter.style.longLine false
-- Note: why is longLine linting here???
/- What is the problem with this declaration? -/

example {R : Type*} [CommRing R] (x y : R) (n : ℕ) : (x + y) ^ n = ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * Nat.choose n m := by
  exact add_pow x y n

/- Put a better version here: -/

example {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    (x + y) ^ n = ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * Nat.choose n m := by
  exact add_pow x y n







/- Put a colon at the end of the line, not at the beginning of the next one -/

example (x : ℤˣ)
  : x = 1 ∨ x = -1
  := Int.units_eq_one_or x

/- Put better version here: -/

example (x : ℤˣ) : x = 1 ∨ x = -1 := Int.units_eq_one_or x






/- What is the problem with this declaration? -/

example (n p) : n < p → n ∣ p → Nat.Prime p → n = 1 := sorry

/- Put better version here: -/

example (n p : ℕ) : n < p → n ∣ p → Nat.Prime p → n = 1 := sorry





/- What is the problem with this group of declarations? -/

example : sin π = 0 := by
  rw [← mul_div_cancel_left₀ π two_ne_zero, two_mul, add_div, sin_add, cos_pi_div_two]
  simp
example : cos π = -1 := by
  rw [← mul_div_cancel_left₀ π two_ne_zero, mul_div_assoc, cos_two_mul, cos_pi_div_two]
  simp
example : sin (2 * π) = 0 := by simp [two_mul, sin_add]
example : cos (2 * π) = 1 := by simp [two_mul, cos_add]
example (x : ℝ) : sin (x + π) = -sin x :=
  sin_antiperiodic x
example (x : ℝ) : sin (x + 2 * π) = sin x :=
  sin_periodic x
example (x : ℝ) : sin (x - π) = -sin x :=
  sin_antiperiodic.sub_eq x
example (x : ℝ) : sin (x - 2 * π) = sin x :=
  sin_periodic.sub_eq x

/- Put better version here: -/

example : sin π = 0 := by
  rw [← mul_div_cancel_left₀ π two_ne_zero, two_mul, add_div, sin_add, cos_pi_div_two]
  simp

example : cos π = -1 := by
  rw [← mul_div_cancel_left₀ π two_ne_zero, mul_div_assoc, cos_two_mul, cos_pi_div_two]
  simp

example : sin (2 * π) = 0 := by simp [two_mul, sin_add]

example : cos (2 * π) = 1 := by simp [two_mul, cos_add]

example (x : ℝ) : sin (x + π) = -sin x :=
  sin_antiperiodic x

example (x : ℝ) : sin (x + 2 * π) = sin x :=
  sin_periodic x

example (x : ℝ) : sin (x - π) = -sin x :=
  sin_antiperiodic.sub_eq x

example (x : ℝ) : sin (x - 2 * π) = sin x :=
  sin_periodic.sub_eq x









/- What is the problem with this group of declarations? -/

section

example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : Y → Z) (hf : IsClosedMap f) (hg : IsClosedMap g) :
    IsClosedMap (g ∘ f) := by
  exact IsClosedMap.comp hg hf

example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : Y → Z) (hf : IsOpenMap f) (hg : IsOpenMap g) :
    IsOpenMap (g ∘ f) := by
  exact IsOpenMap.comp hg hf

example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : Y → Z) (hf : Continuous f) (hg : Continuous g) :
    Continuous (g ∘ f) := by
  exact Continuous.comp hg hf

end

/- Put better version here: -/

section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : Y → Z)

example (hf : IsClosedMap f) (hg : IsClosedMap g) : IsClosedMap (g ∘ f) := by
  exact IsClosedMap.comp hg hf

example (hf : IsOpenMap f) (hg : IsOpenMap g) : IsOpenMap (g ∘ f) := by
  exact IsOpenMap.comp hg hf

example (hf : Continuous f) (hg : Continuous g) : Continuous (g ∘ f) := by
  exact Continuous.comp hg hf


end


/- What's the problem with this statement and proof? -/

example {a b:ℤ} : a+b * 2 =2 *b+0 +a := by
  rw [← add_comm,    ← mul_comm,add_zero];

/- Put better version here: -/

example {a b : ℤ} : a + b * 2 = 2 * b + 0 + a := by
  rw [← add_comm, ← mul_comm, add_zero]



/- What's the problem with this proof? -/

example (α β : Type*) (f : α → β) (s t : Set α) :
    f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y
  constructor
  rintro ⟨x, xs | xt, rfl⟩
  left
  use x, xs
  right
  use x, xt
  rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
  use x, Or.inl xs
  use x, Or.inr xt

/- Put better version here: -/

example (α β : Type*) (f : α → β) (s t : Set α) :
    f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y
  constructor
  . rintro ⟨x, xs | xt, rfl⟩
    -- case x ∈ s
    · left
      use x, xs
    -- case x ∈ t
    · right
      use x, xt
  . rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
    -- intro h
    --  obtain hs | ht := h
    --  · obtain ⟨x, hx₁, rfl⟩ := hs
    --    sorry
    --  · sorry
    -- rintro is roughly a combination of intro and obtain,
    -- lets you do pattern matching on introduced hypotheses.
    · use x, Or.inl xs
    · use x, Or.inr xt








/- ## Linters

Ensuring consistent style has two properties: it is a rote procedure,
and it is annoying. That makes it an ideal task for automation!

A *linter* is a program that checks the syntax of your code and emits
warnings. As with almost everything in Lean, linters are customizable.

`set_option <lintername> true` enables a linter for the rest of the
current section.
`set_option <lintername> false` disables a linter for the rest of the
current section.

`set_option <lintername> true in` enables a linter just for the next
declaration.

You can control which linters are enabled in your project by default
in the file `lakefile.toml`.
-/



/- What is the problem with this statement? -/
example {a b c d : ℤ} : a + b * 2 = 2 * b + 0 + a := by ring


/- This linter checks for unused hypotheses. -/
set_option linter.unusedVariables true

/- Now, there is a warning. -/
example {a b c d : ℤ} : a + b * 2 = 2 * b + 0 + a := by ring




/- This linter enforces that you use focusing dots when your proof
produces multiple goals. -/
set_option linter.style.multiGoal true

example {P : Nat → Prop} {m} (h0 : P m) (h1 : ∀ n, m ≤ n → P n → P (n + 1)) :
    ∀ n, m ≤ n → P n := by
  apply Nat.le.rec
  exact h0 -- this is the multigoal linter complaining
  exact h1 _


/- The `flexible` linter highlights non-terminal simps. -/
set_option linter.flexible true

example {n m : ℕ} (hm : m = 0) : n + 0 = n + m := by
  simp
  exact hm

/- The behavior of simp can be unpredictable as simp lemmas
are added -/
attribute [-simp] Nat.left_eq_add left_eq_add in
example {n m : ℕ} (hm : m = 0) : n + 0 = n + m := by
  simp
  --exact hm
  sorry


/- Better version: turn the simp into a terminal simp -/
example {n m : ℕ} (hm : m = 0) : n + 0 = n + m := by
  have : n + 0 = n + m ↔ m = 0 := by
    simp -- now this simp closes an intermediate goal.
  rw [this]
  exact hm

/- Better version: use simp only so it is more stable -/
example {n m : ℕ} (hm : m = 0) : n + 0 = n + m := by
  simp only [add_zero, Nat.left_eq_add]
  exact hm


/- There is a standard collection of linters used by mathlib. They
check for a wide range of things, including use of depracated tactics. -/
set_option linter.mathlibStandardSet true

-- set_option linter. to be able to scroll though available linters

#help option linter



/- These have all been `syntax linters`. There are
also `environment linters`, which process the entire file and
give you batch feedback. You can run them by typing `#lint`. -/

/-- Documentation to appease the linter -/
public def MyUndocumentedDefinition : ℕ := 0

/- This linter checks that definitions have documentation strings. -/
set_option linter.missingDocs true

#lint




/- ## Golfing your code

The first proof you write isn't the one that you turn in.
The same is true for Lean proofs.

*Golfing* refers to rewriting your code more compactly
while retaining its meaning. This can lead to more compact
and easier code. It can also be overdone.

-/


/- You can combine rewrites. -/
example {a b : ℤ} : a + b * 2 = 2 * b + 0 + a := by
  rw [add_comm]
  rw [←mul_comm 2 b]
  rw [add_zero]


/- Put a better version here: -/
example {a b : ℤ} : a + b * 2 = 2 * b + 0 + a := by
  rw [add_comm, ←mul_comm 2 b, add_zero]


/- You can use `rw at` and `simp at` to combined rewrites in
multiple places hypotheses and goals. -/
example {a b : ℤ} (hb : b = a + 0) : a + b * 2 + 0 = 3 * a := by
  rw [add_zero]
  rw [add_zero] at hb
  rw [hb]
  ring_nf


/- Put a better version here: -/

example {a b : ℤ} (hb : b = a + 0) : a + b * 2 + 0 = 3 * a := by
  rw [add_zero] at ⊢ hb
  rw [hb]
  ring_nf

/- You can often collapse several `apply` statements -/
example (P Q R : Prop) (hPQ : P → Q) (hQR : Q → R) (hP : P) : R := by
  apply hQR
  apply hPQ
  exact hP

/- Put a golfed version here: -/
example (P Q R : Prop) (hPQ : P → Q) (hQR : Q → R) (hP : P) : R := by
  exact hQR (hPQ hP)


/- Often golfing can mean using more powerful tactics. -/
example : Continuous (fun x ↦ x + x * Real.sin x) := by
  apply Continuous.add
  · apply continuous_id
  · apply Continuous.mul
    · apply continuous_id
    · refine continuous_sin


/- Put a better version here: -/
example : Continuous (fun x ↦ x + x * Real.sin x) := by
  apply Continuous.add continuous_id (Continuous.mul continuous_id continuous_sin)

/- Even better: -/
example : Continuous (fun x ↦ x + x * Real.sin x) := by
  fun_prop

/- Examples of such more powerful tactics include:
- tauto
- simp and friends
- norm_num
- ring; group; abel; field_simp
- fun_prop; (continuity; measurability)
- linarith; nlinarith
- gcongr, congr
- order
- omega, cutsat (prefer `cutsat` if possible; renamed to `lia`)
- positivity; finiteness
- bicategory
- grind (check performance!)
- aesop (check performance!)
- depending on your area, there are more specialised tactics

-/


/- Practice time: take 10 minutes and review either
* code in your current formalisation project
* an old exercise submission or yours

-/


/- ## When to golf code?

Over-golfing code makes it less readable and hard to modify: don't overdo it.
"Under-golfing" makes it harder to see the forest for the trees. How much should you golf code?

- first rule of thumb: if you're new to Lean, it's hard to over-golf (because you're still learning)
- readability counts
    - a single tactic can be better than many individual lemmas
    - tactic choice matters: e.g. `ring` is better than `grind`,
      because it's clearer what `ring` does (and `grind` can do many things)
- "when the maths is obvious, you can golf"
- mathlib: need to be able to modify and proofs, i.e. not too clever
- style trade-off: longer calc blocks versus a sequence of rewrites
  (In the final version, I'll put an example where this becomes clear.)

- speed: sometimes, tactics are appreciably slower
  recommendation: favour readability, and optimise once you notice speed issues (see below).

-/

/- ## Higher-level advice

* is there a shorter argument? using mathlib results more?

* does your result hold more generally? (if so, this can simplify the argument!)
  In mathlib, use the largest (reasonable) generality in which your proof still works.
  More abstraction can be more useful!

* Extract intermediate results when sensible. Particularly if you can describe what it does.

* Long proofs, where you already extracted intermediate lemmas, benefit from signalling comments.
  Mathlib informal rule says "15 lines => must comment" (not strictly enforced; exceptions exist.)
  Mathlib has quite polished code by experienced contributors,
  i.e. the numbers will be different for you.

* most mathlib proofs are fairly short, because intermediate lemmas and well-golfed

* in larger projects in particular, avoid non-terminal simp: can break if new simp lemmas are added

-/
