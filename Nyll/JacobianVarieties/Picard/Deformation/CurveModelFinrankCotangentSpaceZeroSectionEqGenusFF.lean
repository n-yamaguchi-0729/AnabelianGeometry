/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Deformation.SquareZeroDeformation
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Deformation.TangentPointsEquivLinearMapCotangentSpace
public import Nyll.JacobianVarieties.Picard.Deformation.TrivialModDeformationsMapH1TensorNatural
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfUnitEquivStructureSheafSections
public import Nyll.AlgebraicCurves.Models.EqGenusFFEllSubEllEq
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.JacobianVarieties.Picard.Deformation.PicardRepresentabilityKerPointsToRigKerBijective
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Cohomology.FiniteH0H1StructureSheafAlgClosed

/-! # Cotangent dimension at the origin of the Jacobian -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian Scheme.TwoAffineOpenCover

namespace RepresentsRelSubPic

section
variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of K)}
  {ε : SchemeHomOver (𝟙 _) c} {D : RelativePic0Designation K c}
  (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  {V : Type u} [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]

private abbrev overPoint (v : TangentPoints D.toBase D.zeroSection V) :
    SchemeHomOver (SquareZero.toBase K V) D.toBase := ⟨v.val, v.property.1⟩

private noncomputable def tangentBundle (v : TangentPoints D.toBase D.zeroSection V) :
    TrivialModDeformations c ε V := by
  let p := SquareZero.basePointOver K V
  refine ⟨h.poincare.pullbackAlong (overPoint v), ?_⟩
  have atZero : postComp (overPoint v) p =
      (⟨D.zeroSection, D.zeroSection_toBase⟩ : SchemeHomOver (𝟙 _) D.toBase) :=
    Subtype.ext v.property.2
  have unit := h.zero
  rw [← atZero] at unit
  exact unit.map ((h.poincare.pullbackAlongPullbackAlongIso (overPoint v) p) ≪≫ ·)

/-- Only ordinary dual numbers are needed to check bijectivity. -/
private theorem at_field (L : TrivialModDeformations c ε K) : FibrewiseAlgEquivZero L.val := by
  let i : SchemeHomOver (specMap K K) (𝟙 (Spec (CommRingCat.of K))) :=
    ⟨𝟙 _, (Category.comp_id _).trans (Spec.map_id _).symm⟩
  let p := SquareZero.basePointOver K K
  have eq : postComp p i = dualNumberReductionOver K K := Subtype.ext (Category.id_comp _)
  have u := (L.val.pullbackAlongPullbackAlongIso p i).symm ≪≫
    (Scheme.Modules.pullback (baseChangeSnd c i)).mapIso L.property.some ≪≫
    Scheme.Modules.pullbackUnitIso _
  rw [eq] at u
  exact RigKerDualNumber.fibrewise (c := c) (ε := ε) (A := K) ⟨L.val, ⟨u⟩⟩

include h in
private theorem realized (L : TrivialModDeformations c ε K) :
    ∃ v : TangentPoints D.toBase D.zeroSection K,
      Nonempty ((tangentBundle h v).val.L ≅ L.val.L) := by
  obtain ⟨p, ⟨i⟩, -⟩ := h.univ _ L.val (at_field L)
  let r := SquareZero.basePointOver K K
  have eq : postComp p r = (⟨D.zeroSection, D.zeroSection_toBase⟩ : SchemeHomOver (𝟙 _) D.toBase) :=
    h.ext_of_iso _ _ _ ⟨(h.poincare.pullbackAlongPullbackAlongIso p r).symm ≪≫
      (Scheme.Modules.pullback (baseChangeSnd c r)).mapIso i ≪≫ L.property.some ≪≫ h.zero.some.symm⟩
  exact ⟨⟨p.val, p.property, congrArg Subtype.val eq⟩, ⟨i⟩⟩

/-- Evaluating a tensor on a covector is linear in the covector. -/
private noncomputable def evaluateUniversal {T H : Type u}
    [AddCommGroup T] [Module K T] [AddCommGroup H] [Module K H] (w : H ⊗[K] T) :
    Module.Dual K T →ₗ[K] H ⊗[K] K where
  toFun f := LinearMap.lTensor H f w
  map_add' f g := by rw [LinearMap.lTensor_add, LinearMap.add_apply]
  map_smul' a f := by rw [LinearMap.lTensor_smul, LinearMap.smul_apply, RingHom.id_apply]

end

theorem nonempty_cotangentDual_equiv_H1
    {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of K)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c}
    {D : RelativePic0Designation K c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (𝒱 : C.TwoAffineOpenCover) :
    let : Algebra K (D.P.presheaf.stalk (D.zeroSection.base (IsLocalRing.closedPoint K))) :=
      ((D.P.presheaf.germ ⊤ (D.zeroSection.base (IsLocalRing.closedPoint K)) trivial).hom.comp
        (D.toBase.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
    Nonempty (Module.Dual K (IsLocalRing.CotangentSpace
      (D.P.presheaf.stalk (D.zeroSection.base (IsLocalRing.closedPoint K)))) ≃ₗ[K]
      (𝒱.structureSheafSections c).H1) := by
  intro alg
  let T := IsLocalRing.CotangentSpace
    (D.P.presheaf.stalk (D.zeroSection.base (IsLocalRing.closedPoint K)))
  let : Module Kᵐᵒᵖ T := Module.compHom T ((RingHom.id K).fromOpposite mul_comm)
  have : IsCentralScalar K T := ⟨fun _ _ => rfl⟩
  obtain ⟨γ, natural⟩ := Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace
    D.toBase D.zeroSection D.zeroSection_toBase
  obtain ⟨β, iso, onto, map⟩ := exists_trivialModDeformations_map_H1_tensor_natural c ε 𝒱
  let u := (γ T).symm LinearMap.id
  let L := tangentBundle h u
  let F := evaluateUniversal (β T L)
  have eval (f : Module.Dual K T) :
      F f = β K (tangentBundle h ((γ K).symm f)) := by
    have eq : (γ K).symm f = u.map f := by
      apply (γ K).injective
      rw [Equiv.apply_symm_apply, natural, show γ T u = LinearMap.id from
        (γ T).apply_symm_apply _, LinearMap.comp_id]
    change LinearMap.lTensor _ f (β T L) = _
    rw [← map, eq, iso]
    exact ⟨h.poincare.pullbackAlongPullbackAlongIso (overPoint u) (SquareZero.specMapOver K f)⟩
  have bij : Function.Bijective F := by
    constructor
    · intro f g he
      rw [eval, eval, iso] at he
      apply (γ K).symm.injective
      have eq := h.ext_of_iso _
        (overPoint ((γ K).symm f)) (overPoint ((γ K).symm g)) he
      have hval := congrArg Subtype.val eq
      exact Subtype.ext hval
    · intro y
      obtain ⟨L', rfl⟩ := onto K y
      obtain ⟨v, e⟩ := realized h L'
      refine ⟨γ K v, ?_⟩
      rw [eval, Equiv.symm_apply_apply, iso]
      exact e
  exact ⟨(LinearEquiv.ofBijective F bij).trans (TensorProduct.rid K _)⟩

/-- At a rational point the residue-field dimension equals the dimension of the
dual over the ground field. -/
private theorem cotangentDual_finrank {K : Type u} [Field K] {S : Type u} [CommRing S]
    [IsLocalRing S] [Algebra K S] (r : S →ₐ[K] K)
    (ker : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal S) :
    Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) =
      Module.finrank K (Module.Dual K (IsLocalRing.CotangentSpace S)) := by
  have onto : Function.Surjective r :=
    fun x ↦ ⟨algebraMap K S x, (r.commutes x).trans (Algebra.algebraMap_self_apply x)⟩
  let e := (Ideal.quotientEquivAlgOfEq K ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective onto)
  have dim : Module.finrank K (IsLocalRing.ResidueField S) = 1 :=
    e.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  have : IsScalarTower K (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) :=
    IsScalarTower.of_algebraMap_smul fun r v => by
      rw [IsScalarTower.algebraMap_apply K S (IsLocalRing.ResidueField S),
        IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  rw [Subspace.dual_finrank_eq, ← Module.finrank_mul_finrank K (IsLocalRing.ResidueField S)
    (IsLocalRing.CotangentSpace S), dim, one_mul]

theorem finrank_cotangentSpace_eq_H1
    {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of K)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c}
    {D : RelativePic0Designation K c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (𝒱 : C.TwoAffineOpenCover) :
    Module.finrank
        (IsLocalRing.ResidueField
          (D.P.presheaf.stalk (D.zeroSection.base (IsLocalRing.closedPoint K))))
        (IsLocalRing.CotangentSpace
          (D.P.presheaf.stalk (D.zeroSection.base (IsLocalRing.closedPoint K)))) =
      Module.finrank K (𝒱.structureSheafSections c).H1 := by
  let x := D.zeroSection (IsLocalRing.closedPoint K)
  let S := D.P.presheaf.stalk x
  let : Algebra K S := stalkAlgebra D.toBase x
  obtain ⟨i⟩ := h.nonempty_cotangentDual_equiv_H1 𝒱
  exact (cotangentDual_finrank
    (Scheme.rationalPointStalkAlgHom D.toBase D.zeroSection D.zeroSection_toBase)
    (Scheme.rationalPointStalkAlgHom_ker D.toBase D.zeroSection D.zeroSection_toBase)).trans
    i.finrank_eq

end RepresentsRelSubPic

end AlgebraicGeometry.RelPicard

namespace AlgebraicCurve.CurveModel

universe v
open AlgebraicGeometry AlgebraicGeometry.RelPicard GoodReductionJacobian

theorem finrank_cotangentSpace_zeroSection_eq_genusFF_of_representsRelSubPic
    (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F]
    (_hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (D : RelativePic0Designation K M.toBase)
    (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D) :
    Module.finrank
        (IsLocalRing.ResidueField
          (D.P.presheaf.stalk (D.zeroSection.base (IsLocalRing.closedPoint K))))
        (IsLocalRing.CotangentSpace
          (D.P.presheaf.stalk (D.zeroSection.base (IsLocalRing.closedPoint K)))) =
      genusFF K F := by
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K M.toBase
  let _ := M.functionFieldAlgebra
  have dim := (finite_H0_H1_structureSheaf_of_isAlgClosed V M.toBase).2.2.2
  exact (h.finrank_cotangentSpace_eq_H1 V).trans
    (dim.trans (genusFF_eq_of_algEquiv M.ffAlgEquiv.symm))

end AlgebraicCurve.CurveModel
