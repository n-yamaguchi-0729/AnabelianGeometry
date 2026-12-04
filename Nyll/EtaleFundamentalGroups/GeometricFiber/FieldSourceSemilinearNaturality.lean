/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIso

/-! # Semilinear naturality of Galois maps at field-valued points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The actual field-source Galois maps commute with a scheme morphism and
an intertwining isomorphism of the supplied geometric-point fields. The
comparison is the specified source isomorphism followed by equality transport;
no generic-point or dominance hypothesis on the two field points is needed. -/
theorem fieldSourceAbsoluteGaloisHom_semilinear_naturality
    (F₁ F₂ Ω₁ Ω₂ : Type u) [Field F₁] [Field F₂] [Field Ω₁] [Field Ω₂]
    [Algebra F₁ Ω₁] [Algebra F₂ Ω₂]
    [IsSepClosure F₁ Ω₁] [IsSepClosure F₂ Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (j₁ : Spec (.of F₁) ⟶ X) (j₂ : Spec (.of F₂) ⟶ Y)
    (a : Ω₂ ≃+* Ω₁)
    (hpoint : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (ξ F₂ Ω₂ ≫ j₂) =
      (ξ F₁ Ω₁ ≫ j₁) ≫ f)
    (σ₁ : Gal(Ω₁/F₁)) (σ₂ : Gal(Ω₂/F₂))
    (hcomm : ∀ z : Ω₂, a (σ₂ z) = σ₁ (a z)) :
    let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
    let x := ξ F₁ Ω₁ ≫ j₁
    let y := ξ F₂ Ω₂ ≫ j₂
    (eqToIso (congrArg fiber hpoint.symm) ≪≫ (fiberSourceIso y e).symm).conjAut
        (fundamentalGroupHom f x (fieldSourceAbsoluteGaloisHom F₁ Ω₁ j₁ σ₁)) =
      fieldSourceAbsoluteGaloisHom F₂ Ω₂ j₂ σ₂ := by
  intro e x y
  let s : fiber y ≅ fiber (e.hom ≫ y) := fiberSourceIso y e
  let b : Aut (fiber (e.hom ≫ y)) :=
    (eqToIso (congrArg fiber hpoint.symm)).conjAut
      (fundamentalGroupHom f x (fieldSourceAbsoluteGaloisHom F₁ Ω₁ j₁ σ₁))
  have h₁ := fundamentalGroupHom_point_of_point_action
    j₁ (ξ F₁ Ω₁) (suppliedGaloisEquivFundamentalGroup F₁ Ω₁ σ₁)
    σ₁.toRingHom (suppliedGaloisEquivFundamentalGroup_point F₁ Ω₁ σ₁)
  have h₂ (Z : FiniteEtale Y) (z : (fiber y).obj Z) :
      (fiberObjEquivHom y Z
        ((fieldSourceAbsoluteGaloisHom F₂ Ω₂ j₂ σ₂).asIso.hom.app Z z)).left =
        Spec.map (CommRingCat.ofHom σ₂.toRingHom) ≫
          (fiberObjEquivHom y Z z).left :=
    fundamentalGroupHom_point_of_point_action
      j₂ (ξ F₂ Ω₂) (suppliedGaloisEquivFundamentalGroup F₂ Ω₂ σ₂)
      σ₂.toRingHom (suppliedGaloisEquivFundamentalGroup_point F₂ Ω₂ σ₂) Z z
  have hb (Z : FiniteEtale Y) (z : (fiber (e.hom ≫ y)).obj Z) :
      (fiberObjEquivHom (e.hom ≫ y) Z (b.asIso.hom.app Z z)).left =
        Spec.map (CommRingCat.ofHom σ₁.toRingHom) ≫
          (fiberObjEquivHom (e.hom ≫ y) Z z).left :=
    point_action_of_eqToIso hpoint.symm
      (fundamentalGroupHom f x (fieldSourceAbsoluteGaloisHom F₁ Ω₁ j₁ σ₁))
      σ₁.toRingHom
      (fundamentalGroupHom_point_of_point_action f x
        (fieldSourceAbsoluteGaloisHom F₁ Ω₁ j₁ σ₁) σ₁.toRingHom h₁) Z z
  have hr : σ₁.toRingHom.comp a.toRingHom = a.toRingHom.comp σ₂.toRingHom := by
    apply RingHom.ext
    intro z
    exact (hcomm z).symm
  have hspec : Spec.map (CommRingCat.ofHom σ₁.toRingHom) ≫ e.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom σ₂.toRingHom) := by
    change Spec.map (CommRingCat.ofHom σ₁.toRingHom) ≫
        Spec.map (CommRingCat.ofHom a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom σ₂.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : Ω₂ →+* Ω₁ => Spec.map (CommRingCat.ofHom r)) hr
  have hn : (fieldSourceAbsoluteGaloisHom F₂ Ω₂ j₂ σ₂).asIso.hom ≫ s.hom =
      s.hom ≫ b.asIso.hom := by
    ext Z z
    apply (fiberObjEquivHom (e.hom ≫ y) Z).injective
    apply Over.OverMorphism.ext
    change (fiberObjEquivHom (e.hom ≫ y) Z
        (s.hom.app Z
          ((fieldSourceAbsoluteGaloisHom F₂ Ω₂ j₂ σ₂).asIso.hom.app Z z))).left =
      (fiberObjEquivHom (e.hom ≫ y) Z
        (b.asIso.hom.app Z (s.hom.app Z z))).left
    rw [fiberSourceIso_point, h₂, hb, fiberSourceIso_point]
    exact (Category.assoc e.hom (Spec.map (CommRingCat.ofHom σ₂.toRingHom))
      (fiberObjEquivHom y Z z).left).symm.trans
        ((congrArg (fun t => t ≫ (fiberObjEquivHom y Z z).left) hspec.symm).trans
          (Category.assoc (Spec.map (CommRingCat.ofHom σ₁.toRingHom)) e.hom
            (fiberObjEquivHom y Z z).left))
  have hconj : b = s.conjAut (fieldSourceAbsoluteGaloisHom F₂ Ω₂ j₂ σ₂) := by
    apply Aut.ext
    apply Iso.ext
    rw [Iso.conjAut_hom, Iso.conj_apply_asHom]
    exact (s.inv_hom_id_assoc b.asIso.hom).symm.trans
      (congrArg (s.inv ≫ ·) hn.symm)
  calc
    _ = s.symm.conjAut b :=
      Iso.trans_conjAut (eqToIso (congrArg fiber hpoint.symm)) s.symm
        (fundamentalGroupHom f x (fieldSourceAbsoluteGaloisHom F₁ Ω₁ j₁ σ₁))
    _ = s.symm.conjAut (s.conjAut (fieldSourceAbsoluteGaloisHom F₂ Ω₂ j₂ σ₂)) :=
      congrArg s.symm.conjAut hconj
    _ = _ := s.conjAut.symm_apply_apply _

end AlgebraicGeometry.FiniteEtale
