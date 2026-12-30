/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.EtaleFundamentalGroups.GenericTensor.FilteredColimit.CoconeLeg
import Mathlib.Algebra.Category.Ring.FilteredColimits
import StacksFrontier.CategoryTheory.Filtered.FiniteProductColimit
import Nyll.EtaleFundamentalGroups.GenericTensor.FilteredColimit.NativeTensorDescent

/-!
# Descending tensor-product equivalences from filtered colimits

Categorical descent gives a map or an isomorphism at a single stage of
the filtered diagram. The native tensor comparison reads its pushout legs
as the original coefficient maps. For an isomorphism this gives both the
forward and inverse squares at that same stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CategoricalTensorDescent
open scoped TensorProduct

namespace EtaleFundamentalGroups

universe u

attribute [local instance] underCommRingCatAlgebra

/-- Descend one tensor-product morphism to a finite stage of the coefficient
colimit. Only the source algebra needs a finite presentation. The descended
map is an actual algebra homomorphism between the two stage tensor products,
and its scalar extension recovers the given morphism along the literal cocone maps. -/
theorem exists_tensorProduct_algHom_stage_of_filteredColimit
    {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]
    [Algebra R B] [Algebra R D]
    [Algebra.FinitePresentation R B]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R))
    (c : Cocone F) (hc : IsColimit c)
    (f : (c.pt ⊗[R] B) →ₐ[c.pt] (c.pt ⊗[R] D)) :
    ∃ (i : J) (fᵢ : (F.obj i ⊗[R] B) →ₐ[F.obj i] (F.obj i ⊗[R] D)),
      (filteredTensorToColimitAlgHom c i (A := D)).comp (fᵢ.restrictScalars R) =
        (f.restrictScalars R).comp
          (filteredTensorToColimitAlgHom c i (A := B)) := by
  let B₀ := CommRingCat.mkUnder (CommRingCat.of R) B
  let D₀ := CommRingCat.mkUnder (CommRingCat.of R) D
  let : IsFinitelyPresentable.{u} B₀ :=
    CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) B₀
      (CategoricalTensor.native_finitePresentation (CommAlgCat.of R B))
  let g : model c.pt B₀ ⟶ model c.pt D₀ :=
    NativeTensorDescent.homEquiv R c.pt B D f
  obtain ⟨i, gi, hi⟩ := exists_hom_stage B₀ D₀ F c hc g
  obtain ⟨fi, hfi⟩ := (NativeTensorDescent.homEquiv R (F.obj i) B D).surjective gi
  have square := extend_leg (c.ι.app i) gi
  rw [hi, ← hfi] at square
  exact ⟨i, fi, NativeTensorDescent.hom_square R c.pt B D
    (CommRingCat.toAlgHom (c.ι.app i)) fi f square⟩

/-- An equivalence between two fixed finitely presented algebras after base
change to a filtered colimit already exists at one finite stage.

Both displayed equalities use the literal tensor maps induced by the cocone,
so the descended equivalence and its inverse recover the supplied equivalence
at the colimit.  In particular every distinguished coordinate in `B` or `D`
is preserved without an additional comparison hypothesis.

This endpoint deliberately uses one universe for the rings and the filtered
index category.  That is the universe in which Mathlib currently exposes
`CommRingCat.isFinitelyPresentable_under`; applications with a larger index
universe must first choose an equivalent small filtered presentation. -/
theorem exists_tensorProduct_algEquiv_stage_of_filteredColimit
    {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]
    [Algebra R B] [Algebra R D]
    [Algebra.FinitePresentation R B]
    [Algebra.FinitePresentation R D]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R))
    (c : Cocone F) (hc : IsColimit c)
    (e : (c.pt ⊗[R] B) ≃ₐ[c.pt] (c.pt ⊗[R] D)) :
    ∃ (i : J)
      (eᵢ : (F.obj i ⊗[R] B) ≃ₐ[F.obj i] (F.obj i ⊗[R] D)),
      (filteredTensorToColimitAlgHom c i (A := D)).comp
          (eᵢ.toAlgHom.restrictScalars R) =
        (e.toAlgHom.restrictScalars R).comp
          (filteredTensorToColimitAlgHom c i (A := B)) ∧
      (filteredTensorToColimitAlgHom c i (A := B)).comp
          (eᵢ.symm.toAlgHom.restrictScalars R) =
        (e.symm.toAlgHom.restrictScalars R).comp
          (filteredTensorToColimitAlgHom c i (A := D)) := by
  let B₀ := CommRingCat.mkUnder (CommRingCat.of R) B
  let D₀ := CommRingCat.mkUnder (CommRingCat.of R) D
  let : IsFinitelyPresentable.{u} B₀ :=
    CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) B₀
      (CategoricalTensor.native_finitePresentation (CommAlgCat.of R B))
  let : IsFinitelyPresentable.{u} D₀ :=
    CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) D₀
      (CategoricalTensor.native_finitePresentation (CommAlgCat.of R D))
  let g : model c.pt B₀ ≅ model c.pt D₀ :=
    NativeTensorDescent.isoEquiv R c.pt B D e
  obtain ⟨i, gi, hf, hi⟩ := exists_iso_stage B₀ D₀ F c hc g
  obtain ⟨ei, hei⟩ := (NativeTensorDescent.isoEquiv R (F.obj i) B D).surjective gi
  have forward := extend_leg (c.ι.app i) gi.hom
  have inverse := extend_leg (c.ι.app i) gi.inv
  rw [hf, ← hei] at forward
  rw [hi, ← hei] at inverse
  let q : F.obj i →ₐ[R] c.pt := CommRingCat.toAlgHom (c.ι.app i)
  exact ⟨i, ei,
    NativeTensorDescent.hom_square R c.pt B D q ei.toAlgHom e.toAlgHom forward,
    NativeTensorDescent.hom_square R c.pt D B q ei.symm.toAlgHom e.symm.toAlgHom inverse⟩

/-- A finite family of equalities after tensor passage to the filtered
colimit holds after one common stage transition. Apply the finite-product
argument of Stacks Tag 002W to the underlying sets of the base changes. -/
theorem exists_tensorProduct_family_eq_stage_of_filteredColimit
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R))
    (c : Cocone F) (hc : IsColimit c) (k : J)
    {ι : Type*} [Finite ι] (x y : ι → (F.obj k ⊗[R] B))
    (hxy : ∀ a, filteredTensorToColimitAlgHom c k (x a) =
      filteredTensorToColimitAlgHom c k (y a)) :
    ∃ (l : J) (u : k ⟶ l), ∀ a,
      Algebra.TensorProduct.map (CommRingCat.toAlgHom (F.map u)) (AlgHom.id R B) (x a) =
        Algebra.TensorProduct.map (CommRingCat.toAlgHom (F.map u)) (AlgHom.id R B) (y a) := by
  let R₀ := CommRingCat.of R
  let B₀ := CommRingCat.of B
  let tB : Under R₀ ⥤ Under B₀ := CommRingCat.tensorProd R₀ B₀
  let : PreservesColimit F tB :=
    preservesColimit_of_natIso F (CommRingCat.tensorProdIsoPushout R₀ B₀).symm
  let : IsConnected J := IsFiltered.isConnected J
  let G := ((F ⋙ tB) ⋙ Under.forget B₀) ⋙ forget CommRingCat.{u}
  have hcG := isColimitOfPreserves (forget CommRingCat.{u})
    (isColimitOfPreserves (Under.forget B₀) (isColimitOfPreserves tB hc))
  let swap := Algebra.TensorProduct.comm R (F.obj k) B
  let X : ι → G.obj k := fun a => swap (x a)
  let Y : ι → G.obj k := fun a => swap (y a)
  have heq (a : ι) : ∃ (l : J) (u : k ⟶ l), G.map u (X a) = G.map u (Y a) := by
    apply (Types.FilteredColimit.isColimit_eq_iff' hcG (i := k) (X a) (Y a)).mp
    exact (filteredBaseChangeCoconeLegAlgHom_comm c k (x a)).trans
      ((congrArg (Algebra.TensorProduct.comm R c.pt B) (hxy a)).trans
        (filteredBaseChangeCoconeLegAlgHom_comm c k (y a)).symm)
  obtain ⟨l, u, hu⟩ := Stacks.FilteredColimit.exists_hom_forall_of_finite k
    (fun a _ v => G.map v (X a) = G.map v (Y a))
    (fun a _ _ v w hv => by rw [G.map_comp, types_comp_apply, types_comp_apply, hv])
    heq
  refine ⟨l, u, fun a => ?_⟩
  apply (Algebra.TensorProduct.comm R (F.obj l) B).injective
  rw [Algebra.TensorProduct.comm_comp_map_apply, Algebra.TensorProduct.comm_comp_map_apply]
  exact hu a

end EtaleFundamentalGroups

end
