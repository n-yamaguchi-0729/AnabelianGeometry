/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffineScheme
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassCoordinateRingBaseChange
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality

/-! # The affine Weierstrass scheme over an extended coefficient field -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace WeierstrassCurve

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)

/-- Base change of the actual affine scheme is the affine scheme of the
coefficient-wise base-changed Weierstrass equation. -/
def affineSchemeBaseChangeIso :
    pullback (Spec.algebraMap k K) W.affineSchemeToBase ≅
      (W.map (algebraMap k K)).affineScheme :=
  let E := W.toAffine.coordinateRingBaseChangeEquiv (K := K)
  (pullbackSpecIso k K W.toAffine.CoordinateRing) ≪≫
    (Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op).symm

/-- The affine base-change isomorphism commutes with the new literal coefficient morphism. -/
theorem affineSchemeBaseChangeIso_inv_base :
    (W.affineSchemeBaseChangeIso (K := K)).inv ≫
        pullback.fst (Spec.algebraMap k K) W.affineSchemeToBase =
      (W.map (algebraMap k K)).affineSchemeToBase := by
  rw [affineSchemeBaseChangeIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackSpecIso_inv_fst' k K W.toAffine.CoordinateRing]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (W.toAffine.coordinateRingBaseChangeEquiv (K := K)).commutes

/-- The scheme function field and the Weierstrass fraction field have the
same coefficient algebra over the ground field. -/
def affineSchemeFunctionFieldEquivOver :
    let _ : Algebra k W.affineScheme.functionField :=
      (baseToFunctionField W.affineSchemeToBase).toAlgebra
    W.toAffine.FunctionField ≃ₐ[k] W.affineScheme.functionField := by
  intro alg
  let R := W.toAffine.CoordinateRing
  let S := CommRingCat.of R
  let : IsDomain S := inferInstanceAs (IsDomain R)
  let : Algebra S (Spec S).functionField := AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec S
  let E := W.affineSchemeFunctionFieldEquiv
  refine AlgEquiv.ofCommutes E.toRingEquiv fun a => ?_
  have hΓ : (W.affineSchemeToBase).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) =
      (Scheme.ΓSpecIso S).inv (algebraMap k R a) :=
    (congrArg (fun f : CommRingCat.of k ⟶ Γ(Spec S, ⊤) => f a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R)))).symm
  change E (algebraMap k W.toAffine.FunctionField a) = baseToFunctionField W.affineSchemeToBase a
  rw [IsScalarTower.algebraMap_apply k S W.toAffine.FunctionField, E.commutes]
  change algebraMap S (Spec S).functionField (algebraMap k R a) = _
  change _ = W.affineScheme.germToFunctionField ⊤
    (W.affineSchemeToBase.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a))
  rw [hΓ]
  rfl

end WeierstrassCurve
