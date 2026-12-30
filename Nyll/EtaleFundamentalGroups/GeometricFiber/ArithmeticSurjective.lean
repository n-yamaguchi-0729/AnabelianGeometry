/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Surjectivity
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps

/-!
# Arithmetic Surjective

A geometrically connected scheme over a field induces a surjection on
the fundamental group of that field.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Connectedness after a constant extension descends to the base. -/
theorem connectedSpace_of_connected_constantField
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)] :
    ConnectedSpace X := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : ConnectedSpace ↥(Limits.pullback f φ) :=
    (pullbackSymmetry f φ).hom.homeomorph.connectedSpace_iff.mpr inferInstance
  exact connectedSpace_of_connectedSpace_pullback_specMap_algebraMap k L f

/-- Transport full faithfulness of base change over a field from the Stacks
category to the finite étale category used for the arithmetic sequence. -/
theorem pullback_fullyFaithful_of_geometricallyConnected
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f] :
    Nonempty (pullback f).FullyFaithful := by
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : ConnectedSpace ↥(Limits.pullback f φ) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.snd f φ)
  obtain ⟨h⟩ := fullyFaithful_finiteEtaleBaseChange_isAlgClosed k (AlgebraicClosure k) f
    (X.algClosedPoint (Classical.arbitrary X))
  exact ⟨(equivStacks (Spec (.of k))).fullyFaithfulFunctor.comp
    (h.comp (equivStacks X).fullyFaithfulInverse)⟩

/-- A geometrically connected scheme over a field induces a surjection on
the fundamental group of that field. -/
theorem fundamentalGroupHom_surjective_of_geometricallyConnected
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) :
    Function.Surjective (fundamentalGroupHom f xi) := by
  let : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton f
  change Function.Surjective
    (autHomOfCompIso (pullback f) (pullbackFiberIso f xi))
  exact ((autHomOfCompIso_surjective_tfae
    (fiber (xi ≫ f)) (fiber xi) (pullback f)
    (pullbackFiberIso f xi)).out 2 1).mp (pullback_fullyFaithful_of_geometricallyConnected f)

/-- The arithmetic map to the absolute Galois group of `k`, with the
comparison of geometric points supplied by the fiber-functor comparison theorem. -/
def arithmeticFundamentalGroupHom
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) : π₁ᵉᵗ(xi) →ₜ* (K ≃ₐ[k] K) := by
  let : IsSepClosed K := IsSepClosure.sep_closed k
  let e : (K ≃ₐ[k] K) ≃ₜ* Aut (fib k K) :=
    { toHomeomorph := toAutHomeo (fib k K) (K ≃ₐ[k] K)
      map_mul' := (toAut (fib k K) (K ≃ₐ[k] K)).map_mul }
  let t : fiber (xi ≫ f) ≅ fib k K :=
    (nonempty_fiber_iso (xi ≫ f) (ξ k K)).some
  exact (ContinuousMonoidHom.ofClass e.symm).comp
    ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom f xi))

/-- The arithmetic fundamental-group map of a geometrically connected
scheme over `k` is surjective. -/
theorem arithmeticFundamentalGroupHom_surjective
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) :
    Function.Surjective (arithmeticFundamentalGroupHom k K f xi) := by
  let : IsSepClosed K := IsSepClosure.sep_closed k
  let e : (K ≃ₐ[k] K) ≃ₜ* Aut (fib k K) :=
    { toHomeomorph := toAutHomeo (fib k K) (K ≃ₐ[k] K)
      map_mul' := (toAut (fib k K) (K ≃ₐ[k] K)).map_mul }
  let t : fiber (xi ≫ f) ≅ fib k K :=
    (nonempty_fiber_iso (xi ≫ f) (ξ k K)).some
  change Function.Surjective
    (fun a ↦ e.symm ((continuousConjAut t) (fundamentalGroupHom f xi a)))
  exact e.symm.surjective.comp ((continuousConjAut t).surjective.comp
    (fundamentalGroupHom_surjective_of_geometricallyConnected f xi))

end AlgebraicGeometry.FiniteEtale
