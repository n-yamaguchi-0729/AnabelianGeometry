/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic
public import StacksFrontier.RingTheory.Flat.Prod
public import StacksFrontier.RingTheory.Flat.ShortExact

/-!
# Finite models of two-term complexes

Choose representatives in degree one for finitely many generators of the
cokernel. Their linear combinations give the comparison map directly.
The projection from the resulting relation module has the original kernel.
-/

@[expose] public section

noncomputable section

universe u v w w'

namespace TwoChartCech

variable {R : Type u} [CommRing R]
  {C0 : Type v} {C1 : Type w} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]

namespace KerCoprod

variable {P : Type w'} [AddCommGroup P] [Module R P]
  (d : C0 →ₗ[R] C1) (g : P →ₗ[R] C1)

/-- Relations between the image of the differential and the added generators. -/
abbrev K0 : Submodule R (C0 × P) := (d.coprod g).ker

theorem mem_K0_iff (z : C0 × P) : z ∈ K0 d g ↔ d z.1 + g z.2 = 0 := Iff.rfl

/-- Keep the generator coordinates of a relation. -/
def dK : K0 d g →ₗ[R] P := (LinearMap.snd R C0 P).domRestrict (K0 d g)

/-- Keep the degree-zero coordinate of a relation. -/
def ι0 : K0 d g →ₗ[R] C0 := (LinearMap.fst R C0 P).domRestrict (K0 d g)

/-- Send a generator to the negative of its chosen representative. -/
def ι1 : P →ₗ[R] C1 := -g

@[simp] theorem dK_apply (z : K0 d g) : dK d g z = (z : C0 × P).2 := rfl
@[simp] theorem ι0_apply (z : K0 d g) : ι0 d g z = (z : C0 × P).1 := rfl
@[simp] theorem ι1_apply (p : P) : ι1 g p = -g p := rfl
theorem ι1_eq : ι1 g = -g := rfl

theorem comm : d ∘ₗ ι0 d g = ι1 g ∘ₗ dK d g :=
  LinearMap.ext fun z => eq_neg_of_add_eq_zero_left ((mem_K0_iff d g _).mp z.property)

theorem ι0_prod_dK : (ι0 d g).prod (dK d g) = (K0 d g).subtype :=
  LinearMap.ext fun _ => rfl

/-- A surjective presentation with flat terms has flat relations. -/
theorem flat [Module.Flat R C0] [Module.Flat R C1] [Module.Flat R P]
    (surj : Function.Surjective (d.coprod g)) : Module.Flat R (K0 d g) := by
  have : Module.Flat R (C0 × P) := Module.Flat.prod_iff.mpr ⟨inferInstance, inferInstance⟩
  exact flat_of_flat_of_flat_quotient (K0 d g).subtype (d.coprod g)
    Subtype.val_injective (LinearMap.exact_subtype_ker_map _) surj

end KerCoprod

namespace Mumford

variable (d : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range d)]

theorem representatives :
    ∃ n : ℕ, ∃ s : Fin n → C1,
      Submodule.span R (Set.range ((LinearMap.range d).mkQ ∘ s)) = ⊤ := by
  obtain ⟨n, v, span⟩ := Module.Finite.exists_fin (R := R) (M := C1 ⧸ LinearMap.range d)
  choose s hs using fun i => (LinearMap.range d).mkQ_surjective (v i)
  refine ⟨n, s, ?_⟩
  rwa [show (LinearMap.range d).mkQ ∘ s = v from funext hs]

/-- Number of representatives used in the chosen presentation. -/
def rank : ℕ := (representatives d).choose

/-- Form the corresponding linear combination in degree one. -/
def lift : (Fin (rank d) → R) →ₗ[R] C1 :=
  Fintype.linearCombination R (representatives d).choose_spec.choose

/-- Reduce the chosen linear combinations modulo the boundaries. -/
def quot : (Fin (rank d) → R) →ₗ[R] (C1 ⧸ LinearMap.range d) :=
  (LinearMap.range d).mkQ.comp (lift d)

theorem mkQ_comp_lift : (LinearMap.range d).mkQ ∘ₗ lift d = quot d := rfl

theorem quot_surjective : Function.Surjective (quot d) := by
  let s := (representatives d).choose_spec.choose
  have formula : quot d = Fintype.linearCombination R ((LinearMap.range d).mkQ ∘ s) := by
    apply LinearMap.ext
    intro v
    unfold quot lift
    erw [LinearMap.comp_apply, Fintype.linearCombination_apply, Fintype.linearCombination_apply,
      map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  apply LinearMap.range_eq_top.mp
  erw [formula, Fintype.range_linearCombination]
  exact (representatives d).choose_spec.choose_spec

theorem surjective_coprod : Function.Surjective (d.coprod (lift d)) := by
  intro y
  obtain ⟨v, hv⟩ := quot_surjective d ((LinearMap.range d).mkQ y)
  have diff : y - lift d v ∈ LinearMap.range d :=
    (Submodule.Quotient.eq _).mp hv.symm
  obtain ⟨x, eq⟩ := diff
  exact ⟨(x,v), eq_sub_iff_add_eq.mp eq⟩

/-- Degree-zero module of the finite model. -/
abbrev K0 : Submodule R (C0 × (Fin (rank d) → R)) := KerCoprod.K0 d (lift d)

/-- Differential of the finite model. -/
abbrev dK : K0 d →ₗ[R] (Fin (rank d) → R) := KerCoprod.dK d (lift d)

/-- Comparison map in degree zero. -/
abbrev ι0 : K0 d →ₗ[R] C0 := KerCoprod.ι0 d (lift d)

/-- Comparison map in degree one. -/
abbrev ι1 : (Fin (rank d) → R) →ₗ[R] C1 := KerCoprod.ι1 (lift d)

theorem mem_K0_iff (z : C0 × (Fin (rank d) → R)) : z ∈ K0 d ↔ d z.1 + lift d z.2 = 0 := Iff.rfl
@[simp] theorem dK_apply (z : K0 d) : dK d z = (z : C0 × (Fin (rank d) → R)).2 := rfl
@[simp] theorem ι0_apply (z : K0 d) : ι0 d z = (z : C0 × (Fin (rank d) → R)).1 := rfl
@[simp] theorem ι1_apply (v : Fin (rank d) → R) : ι1 d v = -lift d v := rfl
theorem ι1_eq : ι1 d = -lift d := rfl

theorem comm : d ∘ₗ ι0 d = ι1 d ∘ₗ dK d := KerCoprod.comm d _

theorem ι0_prod_dK : (ι0 d).prod (dK d) = (K0 d).subtype := LinearMap.ext fun _ => rfl

/-- A cycle gives a relation with no generator coordinates. -/
def kerToK0 : LinearMap.ker d →ₗ[R] K0 d :=
  ((LinearMap.ker d).subtype.prod (0 : LinearMap.ker d →ₗ[R] (Fin (rank d) → R))).codRestrict
    (K0 d) fun x => by
      change d x + lift d 0 = 0
      rw [LinearMap.mem_ker.mp x.property, map_zero, zero_add]

theorem zeroSecond (z : K0 d) (h : dK d z = 0) :
    ∃ x : LinearMap.ker d, kerToK0 d x = z := by
  have cycle : d (ι0 d z) = 0 := by
    rw [← LinearMap.comp_apply, comm, LinearMap.comp_apply, h, map_zero]
  exact ⟨⟨_, cycle⟩, Subtype.ext (Prod.ext rfl h.symm)⟩

/-- Projection to the original coordinate identifies the two modules of cycles. -/
def kerEquiv : LinearMap.ker (dK d) ≃ₗ[R] LinearMap.ker d := by
  let f := (kerToK0 d).codRestrict (LinearMap.ker (dK d)) (fun _ => rfl)
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm
  · exact fun x y h => Subtype.ext (congrArg (fun z : LinearMap.ker (dK d) => ι0 d z) h)
  · intro z
    obtain ⟨x, hx⟩ := zeroSecond d z z.property
    exact ⟨x, Subtype.ext hx⟩

theorem finite_K0 [IsNoetherianRing R] [Module.Finite R (LinearMap.ker d)] :
    Module.Finite R (K0 d) := by
  have : Module.Finite R (LinearMap.range (dK d)) := inferInstance
  refine Module.Finite.of_exact (f := kerToK0 d) (g := (dK d).rangeRestrict)
    ?_ (dK d).surjective_rangeRestrict
  intro z
  constructor
  · exact fun h => zeroSecond d z (congrArg Subtype.val h)
  · rintro ⟨x, rfl⟩
    exact Subtype.ext rfl

theorem flat_K0 [Module.Flat R C0] [Module.Flat R C1] : Module.Flat R (K0 d) :=
  KerCoprod.flat d (lift d) (surjective_coprod d)

/-- Finite flat modules over a Noetherian base are projective. -/
theorem _root_.TwoChartCech.Mumford.projective_K0
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 : Type v} {C1 : Type w} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1]
    (d : C0 →ₗ[R] C1) [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range
      d)] :
    Module.Projective R (TwoChartCech.Mumford.K0 d) := by
  have : Module.Flat R (K0 d) := flat_K0 d
  have : Module.Finite R (K0 d) := finite_K0 d
  have : Module.FinitePresentation R (K0 d) := Module.finitePresentation_of_finite R _
  exact Module.Flat.projective_of_finitePresentation

end Mumford

end TwoChartCech

end
