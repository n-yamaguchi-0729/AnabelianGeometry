/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Nyll.SchemeTheory.Morphisms.GeometricallyConnectedDescent
import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected

/-! # Constant functions on universally closed geometrically connected reduced schemes

Every function factors through a finite scheme over the ground field. The finite
scheme inherits both geometric hypotheses, so proper global sections apply there.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {K : Type u} [Field K] {X : Scheme.{u}}

private theorem finite_image_scalar {A : Type u} [CommRing A] [Algebra K A] [Module.Finite K A]
    (p : X ⟶ Spec (.of A)) [IsSchemeTheoreticallyDominant p]
    (g : Spec (.of A) ⟶ Spec (.of K))
    (hg : g = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    [UniversallyClosed (p ≫ g)] [GeometricallyConnected (p ≫ g)]
    [GeometricallyReduced (p ≫ g)] : Function.Bijective (algebraMap K A) := by
  have : IsFinite g := by
    rw [hg, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : UniversallyClosed p := UniversallyClosed.of_comp_of_isSeparated p g
  have : Surjective p := surjective_of_isDominant_of_isClosed_range p p.isClosedMap.isClosed_range
  have : GeometricallyConnected g := GeometricallyConnected.of_comp_of_surjective p g
  have : GeometricallyReduced g := by
    constructor
    intro L _ y Z a b h
    have hy : Flat y := by
      obtain ⟨φ, rfl⟩ := Spec.map_surjective y
      exact Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField K) φ.hom)
    have : Flat a := MorphismProperty.of_isPullback h.flip hy
    have : IsReduced (pullback p a) :=
      GeometricallyReduced.geometrically_isReduced (f := p ≫ g) y _ _
        ((IsPullback.of_hasPullback p a).paste_vert h)
    exact IsSchemeTheoreticallyDominant.isReduced (pullback.snd p a)
  have hΓ := Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper K g
  rw [hg, ← Scheme.ΓSpecIso_inv_naturality] at hΓ
  have : IsIso (CommRingCat.ofHom (algebraMap K A)) :=
    IsIso.of_isIso_comp_right _ (Scheme.ΓSpecIso (.of A)).inv
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (algebraMap K A))

theorem bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [UniversallyClosed f] [GeometricallyReduced f] [GeometricallyConnected f] :
    Function.Bijective f.appTop := by
  let u := (Scheme.ΓSpecIso (.of K)).inv
  let : Algebra K Γ(X, ⊤) := (u ≫ f.appTop).hom.toAlgebra
  have integral : (algebraMap K Γ(X, ⊤)).IsIntegral := by
    change (f.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).IsIntegral
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  have : IsReduced X := self_of_isIntegral_of_geometrically (P := IsReduced)
    (inferInstance : GeometricallyReduced f).geometrically_isReduced
  have : _root_.IsReduced Γ(X, ⊤) := IsReduced.component_reduced ⊤
  obtain ⟨x⟩ := (GeometricallyConnected.connectedSpace_of_subsingleton f).toNonempty
  have : Nontrivial Γ(X, ⊤) := (X.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsSchemeTheoreticallyDominant X.toSpecΓ := ⟨X.ker_toSpecΓ⟩
  have surj : Function.Surjective (algebraMap K Γ(X, ⊤)) := by
    intro z
    let A := Algebra.adjoin K ({z} : Set Γ(X, ⊤))
    have : Module.Finite K A := Algebra.finite_adjoin_simple_of_isIntegral
      (show _root_.IsIntegral K z from integral z)
    have : _root_.IsReduced A := isReduced_of_injective A.val Subtype.val_injective
    let j := Spec.map (CommRingCat.ofHom A.val.toRingHom)
    have : IsDominant j := ⟨Scheme.Hom.affineSpecMap_denseRange_of_injective _
      (show Function.Injective A.val.toRingHom from Subtype.val_injective)⟩
    have : IsSchemeTheoreticallyDominant j := .of_isDominant j
    let p := X.toSpecΓ ≫ j
    let g := Spec.map (CommRingCat.ofHom (algebraMap K A))
    have factor : p ≫ g = f := by
      unfold p j g
      rw [Category.assoc, ← Spec.map_comp]
      change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) = f
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
        Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    have : UniversallyClosed (p ≫ g) := factor.symm ▸ inferInstance
    have : GeometricallyReduced (p ≫ g) := factor.symm ▸ inferInstance
    have : GeometricallyConnected (p ≫ g) := factor.symm ▸ inferInstance
    obtain ⟨r, hr⟩ := (finite_image_scalar p g rfl).2
      ⟨z, Algebra.subset_adjoin (Set.mem_singleton z)⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  have : IsIso (u ≫ f.appTop) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(algebraMap K Γ(X, ⊤)).injective, surj⟩
  have : IsIso f.appTop := IsIso.of_isIso_comp_left u _
  exact ConcreteCategory.bijective_of_isIso _

end AlgebraicGeometry
