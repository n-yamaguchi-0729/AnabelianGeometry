/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFractionTensor
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFractionFieldMap
public import Nyll.SchemeTheory.RingTheory.Localization.LocalizationTensorTower
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalLocalExactSequence


/-!
# The actual strict generic tensor product

The field map is induced from the actual injection into the geometric stalk.
The generic tensor product over the original fraction field is identified
with scalar extension directly from the original ring to the actual stalk.
The stalk is a henselization in the sense of Stacks. The integral closure
of a split generic algebra is therefore finite étale by Stacks descent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct nonZeroDivisors

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
  [Field Ω] (φ : R →+* Ω) [IsLocalHom φ]

/-- Compare the actual generic tensor over the original fraction field with
the tensor over the original ring, retaining the actual stalk's scalars. -/
def geometricStalkGenericTensorEquiv
    (B : Type u) [CommRing B] [Algebra R B] [Algebra (FractionRing R) B]
    [IsScalarTower R (FractionRing R) B] :
    letI : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    letI : Algebra (FractionRing R)
        (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) :=
      (geometricStalkFractionFieldMap φ).toAlgebra
    (geometricStalk (Spec.map (CommRingCat.ofHom φ)) ⊗[R] B) ≃ₐ[
      geometricStalk (Spec.map (CommRingCat.ofHom φ))]
      (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))) ⊗[FractionRing R] B) := by
  let A := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let K := FractionRing R
  let F := FractionRing A
  letI : Algebra R A := (geometricStalkStructureMap φ).toAlgebra
  letI : Algebra K F := (geometricStalkFractionFieldMap φ).toAlgebra
  let e : (A ⊗[R] K) ≃ₐ[A] F := geometricStalkFractionTensorEquiv φ
  letI : Algebra K (A ⊗[R] K) := Algebra.TensorProduct.rightAlgebra
  have hmap : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[R] (A ⊗[R] K)).toRingHom =
      geometricStalkFractionFieldMap φ := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro r
    change e ((Algebra.TensorProduct.includeRight : K →ₐ[R] (A ⊗[R] K))
      (algebraMap R K r)) = geometricStalkFractionFieldMap φ (algebraMap R K r)
    rw [AlgHom.commutes]
    change e (algebraMap A (A ⊗[R] K) (geometricStalkStructureMap φ r)) = _
    rw [e.commutes]
    exact (geometricStalkFractionFieldMap_algebraMap φ r).symm
  let eK : (A ⊗[R] K) ≃ₐ[K] F :=
    AlgEquiv.ofCommutes (R := K) e.toRingEquiv (RingHom.congr_fun hmap)
  let et : ((A ⊗[R] K) ⊗[K] B) ≃ₐ[K] (F ⊗[K] B) :=
    Algebra.TensorProduct.congr eK (AlgEquiv.refl : B ≃ₐ[K] B)
  let etA := AlgEquiv.ofCommutes (R := ↥A)
    (A₁ := (A ⊗[R] K) ⊗[K] B) (A₂ := F ⊗[K] B) et.toRingEquiv fun a =>
      congrArg (fun x : F => x ⊗ₜ[K] (1 : B)) (e.commutes a)
  exact (SchemeTheory.localizationTensorTowerEquiv R K A B R⁰).symm.trans etA

/-- A splitting over the stalk makes the original integral closure étale.
The split algebra need not be finitely presented over the base. -/
theorem integralClosure_etale_of_geometricStalk_generic_split
    {R Ω B : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    [Field Ω] [CommRing B] [Algebra R B]
    (φ : R →+* Ω) [IsLocalHom φ] (ι : Type u) [Finite ι] :
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    Nonempty ((geometricStalk (Spec.map (CommRingCat.ofHom φ)) ⊗[R] B) ≃ₐ[
      geometricStalk (Spec.map (CommRingCat.ofHom φ))]
      (ι → FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))))) →
    Algebra.Etale R (integralClosure R B) := by
  let A := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R A := (geometricStalkStructureMap φ).toAlgebra
  have : IsLocalHom (algebraMap R A) := geometricStalkStructureMap_isLocalHom φ
  have : IsLocalRing.IsHenselization R (IsLocalRing.ResidueField A) A :=
    IsLocalRing.IsHenselization.of_ind_etale.{u, u, u} inferInstance
      (geometricStalk_ind_etale φ) ⟨RingEquiv.refl _, fun _ => rfl⟩
  intro alg
  rintro ⟨e⟩
  let : Fintype ι := Fintype.ofFinite ι
  let e' := e.trans
    (AlgEquiv.piCongrLeft' A (fun _ : ι => FractionRing A) (Fintype.equivFin ι))
  exact (module_finite_and_etale_integralClosure_of_split_of_isHenselization
    R A (IsLocalRing.ResidueField A) B
    ⟨Fintype.card ι, nonempty_integralClosure_algEquiv_pi_of_algEquiv_pi_fractionField
      R A (FractionRing A) B (Fintype.card ι) e'⟩).2

/-- An actual strict-generic splitting of a fraction-field algebra
makes its actual integral closure étale over the original normal local domain. -/
theorem integralClosure_etale_of_normal_strictGeneric_tensor_split
    {R Ω B : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    [Field Ω] [CommRing B]
    [Algebra R B] [Algebra (FractionRing R) B]
    [IsScalarTower R (FractionRing R) B]
    (φ : R →+* Ω) [IsLocalHom φ] (ι : Type u) [Finite ι] :
    let : Algebra (FractionRing R)
        (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) :=
      (geometricStalkFractionFieldMap φ).toAlgebra
    Nonempty ((FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))) ⊗[FractionRing R] B)
      ≃ₐ[FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ)))]
        (ι → FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))))) →
    Algebra.Etale R (integralClosure R B) := by
  intro scalarAction he
  obtain ⟨e⟩ := he
  let A := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R A := (geometricStalkStructureMap φ).toAlgebra
  exact integralClosure_etale_of_geometricStalk_generic_split (B := B) φ ι
    ⟨(geometricStalkGenericTensorEquiv φ B).trans (e.restrictScalars A)⟩

end EtaleFundamentalGroups.StrictHenselian
