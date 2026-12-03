-- Name: <insert your name here>

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Function Set Filter Topology

#click_suggestions

/-
Deadline is *Wednesday, 16.12.2026*
Note this is a week later than usual, as there was no class 02.12.2026
-/

/-! # Exercises to practice -/

section homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma Homeomorph.comap_symm_eq (f : X ≃ₜ Y) (F : Filter X) : comap f.symm F = map f F :=
  comap_equiv_symm _ _

/-
This lemma is called `Homeomorph.map_nhds_eq` in mathlib.
Prove it "by hand", by using that `f` and `f.symm` are continuous
at `x` and `f x`, respectively.
-/
example (f : X ≃ₜ Y) (x : X) : (𝓝 x).map f = 𝓝 (f x) := by
  apply le_antisymm
    sorry
  · have aux := f.continuous_symm.continuousAt (x := f x)
    -- how is `aux` related to the goal?
    sorry

end homeomorph

section deriv

#check Differentiable.add
#check Differentiable.sub
#check Differentiable.mul
#check Differentiable.pow
#check differentiable_const
#check differentiable_id
#check Differentiable.exp
#check Differentiable.sin

/-
Use the above differentiability lemmas to prove the following function is differentiable.
Note that the tactic `fun_prop` can close this goal.
-/
example : Differentiable ℝ (fun x ↦ Real.exp (x ^ 2) * Real.sin (x ^ 5 + 3) - 2) := by
  sorry

example (x : ℝ) : deriv (fun x ↦ Real.exp (x ^ 2)) x = 2 * x * Real.exp (x ^ 2) := by
  sorry



variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ∞}


#check IsBoundedBilinearMap.contDiff
#check ContDiff.clm_apply
#check ContDiff.prodMk
#check ContDiff.comp
#check ContDiff.fst
#check ContDiff.snd
#check contDiff_id

/- Prove this by combining the right lemmas from the library.
Note that `fun_prop` can also solve this. -/
example (L : E →L[𝕜] E →L[𝕜] E) (f g : E → E) (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g) :
    ContDiff 𝕜 n (fun z : E × E ↦ L (f z.1) (g z.2)) := by
  sorry



end deriv

section ivt

variable (α : Type*)
  [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]

/-
In the next three exercises we will show that every continuous injective function `ℝ → ℝ` is
either strictly monotone or strictly antitone.

We start by generalizing the real numbers to an arbitrary type `α`
that satisfies all the conditions required for the intermediate value theorem.
If you want to prove this by using the intermediate value theorem only once,
then use `intermediate_value_uIcc`.
`uIcc a b` is the unordered interval `[min a b, max a b]`.
Useful lemmas: `uIcc_of_le` and `mem_uIcc`. -/


lemma mono_exercise_part1 {f : α → α} (hf : Continuous f) (h2f : Injective f) {a b x : α}
    (hab : a ≤ b) (h2ab : f a < f b) (hx : a ≤ x) : f a ≤ f x := by
  sorry



/- Now use this and the intermediate value theorem again
to prove that `f` is at least monotone on `[a, ∞)`. -/
lemma mono_exercise_part2 {f : α → α} (hf : Continuous f) (h2f : Injective f)
    {a b : α} (hab : a ≤ b) (h2ab : f a < f b) : StrictMonoOn f (Ici a) := by
  sorry

/-
Now we can finish just by using the previous exercise multiple times.
In this proof we take advantage that we did the previous exercise for an arbitrary order,
because that allows us to apply it to `ℝ` with the reversed order `≥`.
This is called `OrderDual ℝ`. This allows us to get that `f` is also strictly monotone on
`(-∞, b]`.
Now finish the proof yourself.
You do not need to apply the intermediate value theorem in this exercise.
-/
lemma mono_exercise_part3 (f : ℝ → ℝ) (hf : Continuous f) (h2f : Injective f) :
    StrictMono f ∨ StrictAnti f := by
  have : ∀ {a b : ℝ} (hab : a ≤ b) (h2ab : f a < f b), StrictMonoOn f (Iic b) := by
    intro a b hab h2ab
    rw [←strictMonoOn_dual_iff]
    apply mono_exercise_part2 (OrderDual ℝ) hf h2f hab h2ab
  sorry

end ivt

/-! # Exercises to hand in -/

#check Metric.ball

example {X : Type*} [MetricSpace X] {x : X} : ⋂ i ∈ {s : Set X | IsOpen s ∧ x ∈ s }, i = {x} := by
  sorry


/- This is a copy of `mono_exercise_part1` above. See the comments there for more info. -/
variable (α : Type*) [ConditionallyCompleteLinearOrder α]
  [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] in
lemma mono_exercise_part1_copy {f : α → α} (hf : Continuous f) (h2f : Injective f) {a b x : α}
    (hab : a ≤ b) (h2ab : f a < f b) (hx : a ≤ x) : f a ≤ f x := by
  sorry


section


/-
In these exercises we will investigate a little more the mathlib
definition of compactness and the usual definition of compactness.
-/
#check Filter.inf_principal
#check IsCompact.elim_finite_subcover
#check isCompact_of_finite_subcover
#check isCompact_iff_finite_subcover

#check IsCompact

universe u

variable {X : Type u} [TopologicalSpace X]

/- Thinking of filters as "generalized sets", `x` is a cluster point of `F`
if there is an "element" of `F` which is "very close" to `x` -/
example (F : Filter X) (x : X) : ClusterPt x F ↔ NeBot (𝓝 x ⊓ F) := by rfl

/- Now `s` is defined to be compact if every nonempty "generalized set" contained
in `s` has a cluster point in `s` -/
example (s : Set X) : IsCompact s ↔ ∀ F : Filter X, [F.NeBot] → F ≤ 𝓟 s → ∃ x ∈ s, ClusterPt x F := by
  rfl

/- Here is the usual definition of compactness: that every open cover has
a finite subcover -/
def IsCompact' (s : Set X) := ∀ (ι : Type u) (U : ι → Set X),
    (∀ i, IsOpen (U i)) → s ⊆ ⋃ i, U i → ∃ t : Finset ι, s ⊆ ⋃ i ∈ t, U i

/- In this exercise we are going to prove that "finite subcover compactness"
implies "cluster point" compactness.
WARNING - this is tricky -/
example {s : Set X} : IsCompact' s → IsCompact s := by
  -- let F be a nonempty filter contained in s
  intro hs F hF hFs
  unfold ClusterPt
  -- assume not point of s is a cluster point
  by_contra!
  /- the main idea of the proof: if `x ∈ s`, then since `s` is not a
  cluster point, then there is some open neighborhood `U_x`, disjoint
  from some set `V_x` of `F`
  -/
  have key : ∀ x : s, ∃ U : Set X × Set X, x.val ∈ U.1 ∧ IsOpen U.1 ∧ U.2 ∈ F ∧ U.1 ∩ U.2 = ∅ := by
    sorry
  /- with the pair `Exists.choose` and `Exists.choose_spec`
  we can define obtain an open cover of `s`. We need to take care to
  remember for each open set `U_x` the associated `V x` -/
  let U : s → Set X × Set X := by
    sorry
  have hU_open : ∀ x : s, IsOpen (U x).1 := by
    sorry
  have hU_cov : s ⊆ ⋃ x, (U x).1 := by
    sorry
  specialize hs s _ hU_open hU_cov
  /- we take a finite subcover of `U`, and note that the intersection
  of the corresponding `V_x`s is now a set of `F` -/
  obtain ⟨t, ht⟩ := hs
  let V := ⋂ x ∈ t, (U x).2
  have hV_mem : V ∈ F := by
    sorry
  have hV_inter : V ∩ s = ∅ := by
    sorry
  rw [le_principal_iff] at hFs
  sorry


/-
Let's prove that the absolute value function is not differentiable at 0.
You can do this by showing that the left derivative and the right derivative do exist,
but are not equal. We can state this with `HasDerivWithinAt`
To make the proof go through, we need to show that the intervals have unique derivatives.
An example of a set that doesn't have unique derivatives is the set `ℝ × {0}`
as a subset of `ℝ × ℝ`, since that set doesn't contains only points in the `x`-axis,
so within that set there is no way to know what the derivative of a function should be
in the direction of the `y`-axis.

The following lemmas will be useful
* `HasDerivWithinAt.congr`
* `uniqueDiffWithinAt_convex`
* `HasDerivWithinAt.derivWithin`
* `DifferentiableAt.derivWithin`.
-/

example : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
  intro h
  have h1 : HasDerivWithinAt (fun x : ℝ ↦ |x|) 1 (Ici 0) 0 := by
    sorry
  have h2 : HasDerivWithinAt (fun x : ℝ ↦ |x|) (-1) (Iic 0) 0 := by
    sorry
  have h3 : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := by
    sorry
  have h4 : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) 0 := by
    sorry
  have h5 := h.derivWithin h3
  rw [← h.derivWithin h4, h1.derivWithin h3, h2.derivWithin h4] at h5
  norm_num at h5

end
