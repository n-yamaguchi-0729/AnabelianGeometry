/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.InteriorStalkInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseContraction

/-!
# Actual place inertia dies on the original proper curve

Every place of the supplied function field has its actual closed-point center on the proper
smooth curve. The canonical stalk/valuation-ring comparison carries the same normalization
prime and the same full inertia. The native strict-local theorem then kills its original
generic-field image.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationCommAlgGaloisAction

/-- Every full actual place inertia subgroup has trivial image on the
original proper smooth curve, for the same supplied generic field. -/
theorem proper_fieldSource_place_inertia_image_eq_bot
    {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (v : Place k F) :
    let _ : Algebra v.toValuationSubring Ω := Algebra.ofSubsemiring v.toValuationSubring
    let _ : IsScalarTower v.toValuationSubring F Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal],
      (Q.inertia Gal(Ω/F)).map (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom = ⊥ := by
  let : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
  let x := (closedPointSourcePlaceEquiv c p hp).symm v
  have hv : closedPointSourcePlace c p hp x = v :=
    (closedPointSourcePlaceEquiv c p hp).apply_symm_apply v
  rw [← hv]
  intro algRΩ towerRFΩ Q hQ
  have : Q.IsMaximal := hQ
  let v := closedPointSourcePlace c p hp x
  let A := X.presheaf.stalk x.val
  let R := v.toValuationSubring
  let : Algebra A F := genericFieldSourceStalkAlgebra (L := F) p x.val
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (L := F) p x.val
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let e := closedPointSourceStalkValuationEquiv c p hp x
  let : Algebra A R := e.toRingHom.toAlgebra
  have : IsScalarTower A R Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap F Ω (algebraMap A F a) =
      algebraMap F Ω (algebraMap R F (e a))
    exact congrArg (algebraMap F Ω)
      (closedPointSourceStalkValuationEquiv_toField c p hp x a).symm
  have : Algebra.IsIntegral A R := by
    constructor
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    exact isIntegral_algebraMap
  let eN : normalizationCommAlgCat R Ω ≃+* normalizationCommAlgCat A Ω :=
    normalizationIntegralBaseRingEquiv A R Ω
  let QA : Ideal (normalizationCommAlgCat A Ω) := Q.map eN.toRingHom
  have : QA.IsMaximal := Ideal.map_isMaximal_of_equiv eN
  have hQback : QA.comap eN.toRingHom = Q :=
    Ideal.comap_map_of_bijective eN.toRingHom eN.bijective
  have hI : QA.inertia Gal(Ω/F) = Q.inertia Gal(Ω/F) := by
    have hbase := normalizationCommAlg_integralBase_inertia_comap
      (A := A) (B := R) (F := F) (L := F) (Ω := Ω) QA
    change (QA.inertia Gal(Ω/F)).comap (AlgEquiv.restrictScalarsHom F) =
      (show Ideal (normalizationCommAlgCat R Ω) from QA.comap eN.toRingHom).inertia
        Gal(Ω/F) at hbase
    rw [hQback] at hbase
    apply Subgroup.ext
    intro σ
    have hσ : σ.restrictScalars F = σ := by ext z; rfl
    have h := congrArg (fun H : Subgroup Gal(Ω/F) => σ ∈ H) hbase
    change (σ.restrictScalars F ∈ QA.inertia Gal(Ω/F)) =
      (σ ∈ Q.inertia Gal(Ω/F)) at h
    rw [hσ] at h
    exact h.to_iff
  have hbotAll := genericFieldSourceStalk_inertia_image_eq_bot F Ω p x.val
  have hbot := @hbotAll QA (inferInstance : QA.IsMaximal)
  have hbot' : (QA.inertia Gal(Ω/F)).map
      (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom = ⊥ := hbot
  rw [hI] at hbot'
  exact hbot'

end EtaleFundamentalGroups.Inertia
