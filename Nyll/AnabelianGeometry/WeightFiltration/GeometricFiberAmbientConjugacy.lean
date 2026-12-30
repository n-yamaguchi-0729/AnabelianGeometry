module

public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceSchemeConjugation
public import Nyll.SchemeTheory.FunctionFields.GenericSourceIso

/-!
# The original scheme comparison under an ambient field equivalence

A scheme isomorphism lifts to the two supplied generic closures. At the
geometric fibers, the resulting comparison intertwines the actual actions
on field-valued points whenever their ambient automorphisms intertwine.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The actual function-field pullback extends to the two supplied generic
closures and gives the actual generic-point compatibility. -/
theorem exists_schemeIso_genericAmbientEquiv
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] (I : X ≅ Y)
    (Ω Λ : Type) [Field Ω] [Field Λ]
    [Algebra X.functionField Ω] [Algebra Y.functionField Λ]
    [Module.IsTorsionFree X.functionField Ω] [Module.IsTorsionFree Y.functionField Λ]
    [IsAlgClosure X.functionField Ω] [IsAlgClosure Y.functionField Λ] :
    ∃ a : Λ ≃+* Ω,
      (∀ r : Y.functionField, a (algebraMap Y.functionField Λ r) =
        algebraMap X.functionField Ω (I.hom.functionFieldRingEquivOfIsOpenImmersion r)) ∧
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Y.genericExtensionMorphism Λ =
        X.genericExtensionMorphism Ω ≫ I.hom := by
  let τ := I.hom.functionFieldRingEquivOfIsOpenImmersion
  let a := IsAlgClosure.equivOfEquiv Λ Ω τ
  have ha (r : Y.functionField) :
      a (algebraMap Y.functionField Λ r) = algebraMap X.functionField Ω (τ r) :=
    IsAlgClosure.equivOfEquiv_algebraMap Λ Ω τ r
  refine ⟨a, ha, ?_⟩
  have hm : a.toRingHom.comp (algebraMap Y.functionField Λ) =
      (algebraMap X.functionField Ω).comp τ.toRingHom := RingHom.ext ha
  have hspec : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ ξ Y.functionField Λ =
      ξ X.functionField Ω ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : Y.functionField →+* Ω => Spec.map (CommRingCat.ofHom r)) hm
  have hgen : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) = X.fromSpecStalk (genericPoint X) ≫ I.hom :=
    EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk I.hom
      I.hom.homeomorph.surjective.denseRange
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      (ξ Y.functionField Λ ≫ Y.fromSpecStalk (genericPoint Y)) =
    (ξ X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)) ≫ I.hom
  rw [← Category.assoc, hspec, Category.assoc, hgen, ← Category.assoc]

private theorem conjAut_trans_symm_apply_eq
    {C : Type*} [Category C] {A B D : C}
    (c : A ≅ D) (d : B ≅ D) (x : Aut A) (y : Aut B)
    (h : c.conjAut x = d.conjAut y) : (c ≪≫ d.symm).conjAut x = y :=
  (Iso.trans_conjAut c d.symm x).trans
    ((congrArg d.symm.conjAut h).trans (d.conjAut.symm_apply_apply y))

/-- The actual geometric fiber path from an ambient equivalence carries the
original source Galois action to the intertwined target action. -/
theorem geometricIso_fiber_conj_of_ambient
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] (I : X ≅ Y)
    (Ω Λ : Type) [Field Ω] [Field Λ]
    [Algebra X.functionField Ω] [Algebra Y.functionField Λ]
    [IsSepClosed Ω] [IsSepClosed Λ]
    [IsSepClosure X.functionField Ω] [IsSepClosure Y.functionField Λ]
    (a : Λ ≃+* Ω)
    (hpoint : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Y.genericExtensionMorphism Λ =
      X.genericExtensionMorphism Ω ≫ I.hom)
    (σ : Gal(Ω/X.functionField)) (τ : Gal(Λ/Y.functionField))
    (h : ∀ z : Λ, a (τ z) = σ (a z)) :
    let x := X.genericExtensionMorphism Ω
    let y := Y.genericExtensionMorphism Λ
    let t := eqToIso (congrArg fiber hpoint.symm) ≪≫
      (fiberSourceIso y (Scheme.Spec.mapIso a.toCommRingCatIso.op)).symm
    t.conjAut (fundamentalGroupHom I.hom x
        (fieldSourceAbsoluteGaloisHom X.functionField Ω (X.fromSpecStalk (genericPoint X)) σ)) =
      fieldSourceAbsoluteGaloisHom Y.functionField Λ (Y.fromSpecStalk (genericPoint Y)) τ := by
  intro x y t
  let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
  let s := fiberSourceIso y e
  let c := eqToIso (congrArg fiber hpoint.symm)
  let jX := X.fromSpecStalk (genericPoint X)
  let jY := Y.fromSpecStalk (genericPoint Y)
  let A : Aut (fiber x) := fieldSourceAbsoluteGaloisHom X.functionField Ω jX σ
  let B : Aut (fiber y) := fieldSourceAbsoluteGaloisHom Y.functionField Λ jY τ
  let b := c.conjAut (fundamentalGroupHom I.hom x A)
  have hA := fundamentalGroupHom_point_of_point_action jX (ξ X.functionField Ω)
    (suppliedGaloisEquivFundamentalGroup X.functionField Ω σ) σ.toRingHom
    (suppliedGaloisEquivFundamentalGroup_point X.functionField Ω σ)
  have hB (W : FiniteEtale Y) (w : (fiber y).obj W) :
      (fiberObjEquivHom y W (B.asIso.hom.app W w)).left =
        Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ (fiberObjEquivHom y W w).left :=
    fundamentalGroupHom_point_of_point_action jY (ξ Y.functionField Λ)
      (suppliedGaloisEquivFundamentalGroup Y.functionField Λ τ) τ.toRingHom
      (suppliedGaloisEquivFundamentalGroup_point Y.functionField Λ τ) W w
  have hb (W : FiniteEtale Y) (z : (fiber (e.hom ≫ y)).obj W) :
      (fiberObjEquivHom (e.hom ≫ y) W (b.asIso.hom.app W z)).left =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
          (fiberObjEquivHom (e.hom ≫ y) W z).left :=
    point_action_of_eqToIso hpoint.symm (fundamentalGroupHom I.hom x A) σ.toRingHom
      (fundamentalGroupHom_point_of_point_action I.hom x A σ.toRingHom hA) W z
  have hspec : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ e.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom τ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : Λ →+* Ω => Spec.map (CommRingCat.ofHom r))
      (RingHom.ext fun z => (h z).symm)
  have hs : B.asIso.hom ≫ s.hom = s.hom ≫ b.asIso.hom := by
    ext W w
    apply (fiberObjEquivHom (e.hom ≫ y) W).injective
    apply Over.OverMorphism.ext
    change (fiberObjEquivHom (e.hom ≫ y) W
        (s.hom.app W (B.asIso.hom.app W w))).left =
      (fiberObjEquivHom (e.hom ≫ y) W (b.asIso.hom.app W (s.hom.app W w))).left
    rw [fiberSourceIso_point, hB, hb, fiberSourceIso_point]
    exact (Category.assoc e.hom (Spec.map (CommRingCat.ofHom τ.toRingHom))
      (fiberObjEquivHom y W w).left).symm.trans
        ((congrArg (fun m => m ≫ (fiberObjEquivHom y W w).left) hspec.symm).trans
          (Category.assoc (Spec.map (CommRingCat.ofHom σ.toRingHom)) e.hom
            (fiberObjEquivHom y W w).left))
  have hb' : b = s.conjAut B := by
    apply Aut.ext
    apply Iso.ext
    rw [Iso.conjAut_hom, Iso.conj_apply_asHom]
    exact (s.inv_hom_id_assoc b.asIso.hom).symm.trans (congrArg (s.inv ≫ ·) hs.symm)
  exact conjAut_trans_symm_apply_eq c s (fundamentalGroupHom I.hom x A) B hb'

end AnabelianGeometry.WeightFiltration
