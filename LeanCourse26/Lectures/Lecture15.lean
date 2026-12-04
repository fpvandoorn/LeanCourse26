module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sets.Closeds

open BigOperators Function Real Set Filter Topology TopologicalSpace MeasureTheory
noncomputable section

#click_suggestions

/- ## Practical Remarks

* Project presentations are starting. Attendance at exercise sessions
  is mandatory while presentations are happening.

* Note the Assignment 8 has a later due date, Dec 16

-/

/- ## Last time: filters

* Filters are generalized sets, and can capture notions like
  "very large numbers" (`atTop`) or "points close to `x`" (`𝓝 x`).
* Pushforward (`map`) and pullback (`comap`) of a filter generalize
  image and preimage of sets. These form a Galois connection.
* We can define limits using `Filter.Tendsto`, and very cleanly
  prove that limits compose
* `Filter.HasBasis.tendsto_iff` translates into "epsilon and delta"
  type statements.
* `∀ᶠ x in F, P x` states that `P x` holds eventually in `F`.
* The `filter_upwards` tactic allows converting from "filter world"
  to "set world"

-/


/- ## Today: topology -/

/- # Basic Definitions -/

section defs

/- Let's look at the definition of topological space. -/

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

#check (IsOpen : Set X → Prop)
#check isOpen_univ
#check IsOpen.inter
#check isOpen_sUnion

#check iUnion
#check Set.sUnion


example : IsOpen s → IsOpen t → IsOpen (s ∪ t) := by
  intro hs ht
  have : s ∪ t = ⋃₀ {s,t} := by simp
  rw [this]
  apply isOpen_sUnion
  simp
  exact ⟨hs, ht⟩


example {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) :
    IsOpen (⋃ i, U i) := by
  have : ⋃ i, U i = ⋃₀ (range U) := by simp
  rw [this]
  apply isOpen_sUnion
  simp [hU]


#check (IsClosed : Set X → Prop)

example (s : Set X) : IsClosed s ↔ IsOpen sᶜ := by
  exact isOpen_compl_iff.symm

#check isClosed_empty
#check IsClosed.union
#check isClosed_sInter

example : IsClosed s → IsClosed t → IsClosed (s ∩ t) := by
  intro hs ht
  rw [←isOpen_compl_iff] at hs ht ⊢
  rw [compl_inter]
  apply hs.union ht -- equivalent to IsOpen.union hs ht



#check interior
#check closure
#check frontier

def myInterior (s : Set X) : Set X := ⋃₀ {t | IsOpen t ∧ t ⊆ s}
def myClosure (s : Set X) : Set X := ⋂₀ {t | IsClosed t ∧ s ⊆ t}

example : IsOpen (myInterior s) := by
  apply isOpen_sUnion
  intro t ht
  apply ht.1

example : interior s = s ↔ IsOpen s := by
  exact interior_eq_iff_isOpen


example : myInterior s = (myClosure sᶜ)ᶜ := by
  exact interior_eq_compl_closure_compl

def myFrontier (s : Set X) : Set X := closure s \ interior s

example : frontier sᶜ = frontier s := by
  exact frontier_compl s


end defs

/- # Continuous maps -/

section continuous

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y) (g : Y → Z) (x₀ : X)

/- A map between topological spaces is continuous if the
preimages of open sets are open. -/
example : Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s) := by
  exact continuous_def

#check IsOpen.preimage

/- It is equivalent to saying that for any `x₀` the function
value `f x` tends to `f x₀` whenever `x` tends to `x₀`. -/
example : Continuous f ↔ ∀ x₀, Tendsto f (𝓝 x₀) (𝓝 (f x₀)) := by
  exact continuous_iff_continuousAt

/- By definition, the right-hand side states that `f` is
continuous at `x₀`. -/
example : ContinuousAt f x₀ ↔ Tendsto f (𝓝 x₀) (𝓝 (f x₀)) := by
  rfl


-- Continuity at a point composes.
example (hf : ContinuousAt f x₀) (hg : ContinuousAt g (f x₀)) :
    ContinuousAt (g ∘ f) x₀ := by
  unfold ContinuousAt at hf hg ⊢
  apply hg.comp hf

-- We can use this to prove continuity composes.
example (hf : Continuous f) (hg : Continuous g) : Continuous (g ∘ f) := by
  rw [continuous_iff_continuousAt] at hf hg ⊢
  intro x
  apply (hg (f x)).comp (hf x)

-- Or we can prove continuity composes directly.
example (hf : Continuous f) (hg : Continuous g) : Continuous (g ∘ f) := by
  rw [continuous_def] at ⊢
  intro s hs
  apply (hs.preimage hg).preimage hf









/-
Proving continuity for specific functions can be tedious.
-/
example : Continuous (fun x ↦ 2 + x * Real.sin x) := by
  apply Continuous.add
  · apply continuous_const
  · apply Continuous.mul
    · apply continuous_id
    · apply continuous_sin

/-
The tactic `fun_prop` automates this process, and can prove
continuity for a wide range of functions
-/
example : Continuous (fun x ↦ 2 + x * Real.sin x) := by
  fun_prop

example {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousAt (fun x ↦ 2 + f x * Real.sin x) 2 := by
  fun_prop

/-
`fun_prop` know about measurability, differentiability, etc, and the
relations between them (e.g., differentiable functions are continuous,
continuous functions are measurable, etc.). We will encounter this
again when discussing calculus and measure theory.
-/


-- A homeomorphism between topological spaces is an equivalence
-- whose map and inverse map are both continuous.
#check C(X,Y) -- type of continuous maps from X to Y

#check Homeomorph

variable (f : X ≃ₜ Y) (g : Y ≃ₜ Z)

example : Continuous f := f.continuous_toFun
example : Continuous f.symm := f.continuous_invFun

#check (f : X ≃ Y)
#check (f : X → Y)
#check (f : C(X,Y))

example : (X ≃ₜ Z) := f.trans g


end continuous


/- # Constructions -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (S : Set X) (r : Setoid X)

/- The product topology -/
#synth TopologicalSpace (X × Y)

example (s : Set (X × Y)) : IsOpen s ↔ ∀ (a : X) (b : Y), (a, b) ∈ s →
    ∃ u v, IsOpen u ∧ IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ u ×ˢ v ⊆ s := by
  exact isOpen_prod_iff

#check continuous_fst
#check continuous_snd
#check Continuous.fst
#check Continuous.prodMk

example : Continuous (Prod.fst : X × Y → X) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_prod_iff]
  intro a b hab
  simp at hab
  use U, univ, hU, isOpen_univ, hab, mem_univ _
  intro x hx
  simp at hx ⊢
  apply hx


/- The subspace topology -/
#synth TopologicalSpace S

example : Continuous ((↑) : S → X) := by
  exact continuous_subtype_val

/- The quotient topology -/
#synth TopologicalSpace (Quotient r)

example : Continuous (Quotient.mk r) := by
  exact continuous_quot_mk




/- # Connectedness, compactness, separation properties -/

universe u

variable {X : Type u} [TopologicalSpace X]




/- We can state that a topological space satisfies
separatedness axioms. -/

example : T0Space X ↔ Injective (𝓝 : X → Filter X) := by
  exact?

example : T1Space X ↔ ∀ x, IsClosed ({ x } : Set X) :=
  ⟨by exact?, by exact?⟩

example : T2Space X ↔
    ∀ x y : X, x ≠ y → Disjoint (𝓝 x) (𝓝 y) :=
  t2Space_iff_disjoint_nhds

example : RegularSpace X ↔ ∀ (s : Set X) (a : X),
    IsClosed s → a ∉ s → Disjoint (𝓝ˢ s) (𝓝 a) := by
  exact?










/- A set is compact if every open cover has a finite subcover. -/
#check IsCompact

example {K : Set X} : IsCompact K ↔ ∀ {ι : Type u}
    (U : ι → Set X), (∀ i, IsOpen (U i)) → (K ⊆ ⋃ i, U i) →
    ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i := by
  apply isCompact_iff_finite_subcover

/-
This can also be reformulated using filters.
* `NeBot F` iff `F ≠ ⊥` iff `∅ ∉ F`
* `ClusterPt x F` means that `F` has nontrivial intersection
  with `𝓝 x` (viewed as a generalized sets).
* `K` is compact iff every nontrivial filter that contains `K`
  has a cluster point in `K`.
-/

example (F : Filter X) : NeBot F ↔ F ≠ ⊥ := by
  exact neBot_iff

example {x : X} (F : Filter X) :
    ClusterPt x F ↔ NeBot (𝓝 x ⊓ F) := by
  rfl

#check clusterPt_iff_not_disjoint
#check clusterPt_iff_forall_mem_closure

example {K : Set X} : IsCompact K ↔
    ∀ {F} [NeBot F], F ≤ 𝓟 K → ∃ x ∈ K, ClusterPt x F := by
  rfl



section Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/- A metric space is a type `X` equipped with a distance function
`dist : X → X → ℝ` with the following properties. -/

#check (dist : X → X → ℝ)
#check (dist_nonneg : ∀ {a b : X}, 0 ≤ dist a b)
#check (dist_eq_zero : ∀ {a b : X}, dist a b = 0 ↔ a = b)
#check (dist_comm : ∀ (a b : X), dist a b = dist b a)
#check (dist_triangle : ∀ (a b c : X), dist a c ≤ dist a b + dist b c)

/- In metric spaces, all topological notions are also
characterized by the distance function. -/


example (f : X → Y) (x₀ : X) : ContinuousAt f x₀ ↔
    ∀ ε > 0, ∃ δ > 0, ∀ {x}, dist x x₀ < δ → dist (f x) (f x₀) < ε :=
  Metric.continuousAt_iff

example (x : X) (ε : ℝ) : Metric.ball x ε = { y | dist y x < ε } := by
  rfl

example (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, Metric.ball x ε ⊆ s :=
  Metric.isOpen_iff

#synth TopologicalSpace X

example : T2Space X := by
  exact instT2SpaceOfR1SpaceOfT0Space


end Metric

-- END OF LECTURE
