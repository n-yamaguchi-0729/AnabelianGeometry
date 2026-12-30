/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Points.AlgEquivPointPlaceCompHomEqAlgAutSmulPointPlace
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear

public import Nyll.SchemeTheory.FunctionFields.SemilinearCoefficients
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
import Nyll.AlgebraicCurves.Models.Points.PointPlaceEqSmulPointPlace

/-! # Semilinear pullback along an automorphism over a coefficient twist -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u v

namespace AlgebraicCurves.Models.Proofs
namespace CurveModel_exists_semilinearAut_baseAut_eq_and_pointEquivPlace_eq_smul
namespace AlgebraicCurve.CurveModel.GalPtSol

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-- Pullback on the model field. -/
noncomputable def gRingEquiv (M : CurveModel K L) (e : M.C ≅ M.C) : L ≃+* L :=
  M.fieldPullbackIso M e

/-- Semilinear action induced by the coefficient square. -/
noncomputable def gSL (M : CurveModel K L) (e : M.C ≅ M.C) (τ : K ≃+* K)
    (he : e.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom (τ : K →+* K))) :
    SemilinearAut K L := by
  refine ⟨(gRingEquiv M e, τ), fun b => ?_⟩
  have d := e.hom.surjective.denseRange
  have square := functionFieldMap_semilinear_coefficients M.toBase M.toBase e.hom d τ.toRingHom he
  change M.ffEquiv.symm (AlgebraicGeometry.functionFieldMap e.hom
    (M.ffEquiv (algebraMap K L b))) = algebraMap K L (τ b)
  rw [RingEquiv.symm_apply_eq, M.ffEquiv_algebraMap, M.ffEquiv_algebraMap]
  exact DFunLike.congr_fun square b

theorem germ_clause (M : CurveModel K L) (e : M.C ≅ M.C) (τ : K ≃+* K)
    (he : e.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom (τ : K →+* K)))
    (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)] [Nonempty (Scheme.Opens.toScheme (e.hom
      ⁻¹ᵁ U))]
    (t : Γ(M.C, U)) :
    gSL M e τ he • M.ffEquiv.symm (M.C.germToFunctionField U t) =
      M.ffEquiv.symm (M.C.germToFunctionField (e.hom ⁻¹ᵁ U) ((e.hom.app U).hom t)) := by
  have nat := e.hom.functionFieldMap_comp_germToFunctionField e.hom.surjective.denseRange U
  change M.ffEquiv.symm (AlgebraicGeometry.functionFieldMap e.hom
    (M.ffEquiv (M.ffEquiv.symm (M.C.germToFunctionField U t)))) = _
  rw [RingEquiv.apply_symm_apply]
  exact congrArg M.ffEquiv.symm (DFunLike.congr_fun nat t)

theorem point_clause [IsAlgClosed K] (M : CurveModel K L) (e : M.C ≅ M.C) (τ : K ≃+* K)
    (he : e.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom (τ : K →+* K)))
    (x y : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _})
    (hxy : y.val ≫ e.hom = Spec.map (CommRingCat.ofHom (τ : K →+* K)) ≫ x.val) :
    M.pointEquivPlace y = gSL M e τ he • M.pointEquivPlace x := by
  refine M.pointEquivPlace_eq_smul_pointEquivPlace_of_fromSpecStalk_comp_eq_of_apply_closedPoint_eq
    (gSL M e τ he) e.inv (M.fieldPullbackSquare M e.symm) x y ?_
  have eq := congrArg (fun q : Spec (.of K) ⟶ M.C => q (IsLocalRing.closedPoint K)) hxy
  have fixed : Spec.map (CommRingCat.ofHom τ.toRingHom) (IsLocalRing.closedPoint K) =
      IsLocalRing.closedPoint K := Subsingleton.elim _ _
  apply e.hom.isOpenEmbedding.injective
  change e.hom (y.val (IsLocalRing.closedPoint K)) =
    e.hom (e.inv (x.val (IsLocalRing.closedPoint K)))
  rw [← Scheme.Hom.comp_apply e.inv e.hom, Iso.inv_hom_id]
  exact eq.trans (congrArg x.val fixed)

end AlgebraicCurve.CurveModel.GalPtSol
end CurveModel_exists_semilinearAut_baseAut_eq_and_pointEquivPlace_eq_smul
end AlgebraicCurves.Models.Proofs

namespace AlgebraicCurve.CurveModel
open AlgebraicCurves.Models.Proofs
open CurveModel_exists_semilinearAut_baseAut_eq_and_pointEquivPlace_eq_smul
open AlgebraicCurve.CurveModel.GalPtSol

theorem exists_semilinearAut_baseAut_eq_and_pointEquivPlace_eq_smul
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : AlgebraicCurve.CurveModel K L) (τ : K ≃+* K) (h : M.C ⟶ M.C) [IsIso h]
    (hh : h ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom (τ : K →+* K))) :
    ∃ g : AlgebraicCurve.SemilinearAut K L,
      AlgebraicCurve.SemilinearAut.baseAut g = τ ∧
      (∀ (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)] [Nonempty (Scheme.Opens.toScheme (h
        ⁻¹ᵁ U))]
        (t : Γ(M.C, U)),
        g • M.ffEquiv.symm (M.C.germToFunctionField U t) =
          M.ffEquiv.symm (M.C.germToFunctionField (h ⁻¹ᵁ U) ((h.app U).hom t))) ∧
      ∀ x y : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _},
        y.val ≫ h = Spec.map (CommRingCat.ofHom (τ : K →+* K)) ≫ x.val →
          M.pointEquivPlace y = g • M.pointEquivPlace x := by
  let e := asIso h
  refine ⟨gSL M e τ hh, rfl, ?_, point_clause M e τ hh⟩
  intro U hu hv t
  have : Nonempty (Scheme.Opens.toScheme (e.hom ⁻¹ᵁ U)) := hv
  exact germ_clause M e τ hh U t

end AlgebraicCurve.CurveModel
