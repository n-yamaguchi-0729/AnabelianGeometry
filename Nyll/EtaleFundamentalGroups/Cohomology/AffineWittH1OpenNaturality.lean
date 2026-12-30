/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittOpenRestriction
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittCohomology
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisPoint

/-!
# Actual Witt H¹ classes under open restriction

One common separable closure is used for the two actual function fields. The original open
immersion supplies the field equivalence, and the existing closure transport proves that the
same field is a separable closure on both sides. Equality of the actual point actions then
proves naturality of the original derived H¹ class. No generic-source comparison is a new
assumption.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ArtinSchreierWittTheory

namespace EtaleFundamentalGroups.Cohomology

private theorem h1Character_equalPointActions
    {X : Scheme} [ConnectedSpace X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x y : Spec (.of Ω) ⟶ X) (h : x = y)
    (A : AddCommGrpCat.{0}) [Finite A]
    (c : Sheaf.H.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj A) 1)
    (g : Aut (FiniteEtale.fiber x)) (d : Aut (FiniteEtale.fiber y)) (r : Ω →+* Ω)
    (hg : ∀ (Z : FiniteEtale X) (z : (FiniteEtale.fiber x).obj Z),
      (FiniteEtale.fiberObjEquivHom x Z (g.asIso.hom.app Z z)).left =
        Spec.map (CommRingCat.ofHom r) ≫ (FiniteEtale.fiberObjEquivHom x Z z).left)
    (hd : ∀ (Z : FiniteEtale X) (z : (FiniteEtale.fiber y).obj Z),
      (FiniteEtale.fiberObjEquivHom y Z (d.asIso.hom.app Z z)).left =
        Spec.map (CommRingCat.ofHom r) ≫ (FiniteEtale.fiberObjEquivHom y Z z).left) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    h1Character A x c g = h1Character A y c d := by
  intro topology
  subst y
  have hgd : g = d := by
    apply Aut.ext
    ext Z z
    apply (FiniteEtale.fiberObjEquivHom x Z).injective
    ext1
    exact (hg Z z).trans (hd Z z).symm
  rw [hgd]

variable {X Y : Scheme} [IsAffine X] [IsIntegral X] [IsNormalIntegral X]
  [IsAffine Y] [IsIntegral Y] [IsNormalIntegral Y]
  (f : Y ⟶ X) [IsOpenImmersion f]
  (Ω : Type) [Field Ω] [Algebra Y.functionField Ω]
  [IsSepClosed Ω] [IsSepClosure Y.functionField Ω]
  (p m : ℕ) [Fact p.Prime] [NeZero (p ^ m)]
  [Nontrivial Γ(X, ⊤)] [Nontrivial Γ(Y, ⊤)]
  [CharP Γ(X, ⊤) p] [CharP Γ(Y, ⊤) p] [CharP Ω p]

/-- Original coefficient pullback equals original finite-coefficient H¹
pullback for an arbitrary open immersion of normal affine integral schemes. -/
theorem affineWittCohomologyClass_openImmersion
    (a : TruncatedWittVector p m Γ(X, ⊤)) :
    let τ := f.functionFieldRingEquivOfIsOpenImmersion
    let : Algebra X.functionField Ω := GaloisCohomology.fieldIsoClosureAlgebra τ
    let : IsSepClosure X.functionField Ω :=
      GaloisCohomology.fieldIsoClosure_isSepClosure τ
    affineWittCohomologyClass Y Ω p m (TruncatedWittVector.map f.appTop.hom a) =
      constantCohomologyPullback f (affineWittCoefficient p m) 1
        (affineWittCohomologyClass X Ω p m a) := by
  intro τ algebraX closureX
  let A := affineWittCoefficient p m
  let : TopologicalSpace (Multiplicative A) := ⊥
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  let qX := X.fromSpecStalk (genericPoint X)
  let qY := Y.fromSpecStalk (genericPoint Y)
  let ηX := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
  let ηY := Spec.map (CommRingCat.ofHom (algebraMap Y.functionField Ω))
  let ξX := ηX ≫ qX
  let ξY := ηY ≫ qY
  have hpoint : ξY ≫ f = ξX := by
    have hd : DenseRange f := f.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace f
    have hq : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ qX = qY ≫ f :=
      EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk f hd
    change (ηY ≫ qY) ≫ f = ηX ≫ qX
    rw [Category.assoc, ← hq, ← Category.assoc, ← Spec.map_comp]
    rfl
  obtain ⟨r, hr, hχX⟩ := affineWittCharacter_spec X Ω p m a
  have hrY : TruncatedWittVector.map (frobenius Ω p) r - r =
      TruncatedWittVector.map (algebraMap Y.functionField Ω)
        (affineWittGenericCoefficient Y p m (TruncatedWittVector.map f.appTop.hom a)) := by
    rw [affineWittGenericCoefficient_openImmersion]
    rw [TruncatedWittVector.map_map]
    exact hr
  have hχY := affineWittCharacter_generic Y Ω p m
    (TruncatedWittVector.map f.appTop.hom a) r hrY
  apply finiteH1_ext_genericFieldAction Y Ω A
  intro σ
  let σX : Ω ≃ₐ[X.functionField] Ω :=
    AlgEquiv.ofCommutes σ.toRingEquiv
      fun k => σ.commutes (τ k)
  let γX := FiniteEtale.fieldSourceAbsoluteGaloisHom X.functionField Ω qX σX
  let γY := FiniteEtale.fieldSourceAbsoluteGaloisHom Y.functionField Ω qY σ
  have hγY (Z : FiniteEtale Y) (z : (FiniteEtale.fiber ξY).obj Z) :
      (FiniteEtale.fiberObjEquivHom ξY Z (γY.asIso.hom.app Z z)).left =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
          (FiniteEtale.fiberObjEquivHom ξY Z z).left :=
    FiniteEtale.fundamentalGroupHom_point_of_point_action qY ηY
      (FiniteEtale.suppliedGaloisEquivFundamentalGroup Y.functionField Ω σ)
      σ.toRingHom (FiniteEtale.suppliedGaloisEquivFundamentalGroup_point
        Y.functionField Ω σ) Z z
  have hγX (Z : FiniteEtale X) (z : (FiniteEtale.fiber ξX).obj Z) :
      (FiniteEtale.fiberObjEquivHom ξX Z (γX.asIso.hom.app Z z)).left =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
          (FiniteEtale.fiberObjEquivHom ξX Z z).left :=
    FiniteEtale.fundamentalGroupHom_point_of_point_action qX ηX
      (FiniteEtale.suppliedGaloisEquivFundamentalGroup X.functionField Ω σX)
      σX.toRingHom (FiniteEtale.suppliedGaloisEquivFundamentalGroup_point
        X.functionField Ω σX) Z z
  have hc := h1Character_equalPointActions (ξY ≫ f) ξX hpoint A
    (affineWittCohomologyClass X Ω p m a)
    (FiniteEtale.fundamentalGroupHom f ξY γY) γX σ.toRingHom
    (FiniteEtale.fundamentalGroupHom_point_of_point_action f ξY γY σ.toRingHom hγY) hγX
  have hp := congrArg (fun χ => χ γY)
    (h1Character_schemePullback f A ξY (affineWittCohomologyClass X Ω p m a))
  have hroot :
      rootCharacter p m Ω
          (affineWittGenericCoefficient Y p m (TruncatedWittVector.map f.appTop.hom a)) r hrY σ =
        rootCharacter p m Ω (affineWittGenericCoefficient X p m a) r hr σX := by
    apply Multiplicative.toAdd.injective
    apply constantCast_injective p m Ω
    rw [rootCharacter_cast, rootCharacter_cast]
  change h1Character A ξY
      (affineWittCohomologyClass Y Ω p m (TruncatedWittVector.map f.appTop.hom a)) γY =
    h1Character A ξY (constantCohomologyPullback f A 1
      (affineWittCohomologyClass X Ω p m a)) γY
  exact (h1Character_affineWittCohomologyClass Y Ω p m
    (TruncatedWittVector.map f.appTop.hom a) γY).trans
    ((DFunLike.congr_fun hχY σ).trans (hroot.trans
      ((DFunLike.congr_fun hχX σX).symm.trans
        ((h1Character_affineWittCohomologyClass X Ω p m a γX).symm.trans
          (hc.symm.trans hp)))))

end EtaleFundamentalGroups.Cohomology
