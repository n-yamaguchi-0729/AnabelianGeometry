/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNormalDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Algebraic.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalLocalExactSequence
import StacksFrontier.RingTheory.Etale.IndEtaleUniverse


/-!
# Field base changes of the actual geometric stalk are integral

Stacks gives ind-étaleness after base change. Over a field its
algebraicity theorem then gives integrality.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [Field Ω]
  (φ : R →+* Ω)

/-- Ind-étaleness persists under an arbitrary base change of the stalk. -/
theorem geometricStalk_tensor_ind_etale (K : Type u) [CommRing K] [Algebra R K] :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    (CommAlgCat.etale.{u} K).ind.{u} (CommAlgCat.of K (K ⊗[R] H)) := by
  intro H actualStructureAlgebra
  exact StacksDraft.indEtale_iff.mp (StacksDraft.indEtale_tensorProduct K
    (StacksDraft.indEtale_iff.mpr (geometricStalk_ind_etale φ)))

/-- Base change of the actual geometric stalk to any field over the base is
an integral algebra over that field. -/
theorem geometricStalk_tensor_isIntegral (K : Type u) [Field K] [Algebra R K] :
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    Algebra.IsIntegral K (K ⊗[R] geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  intro actualStructureAlgebra
  have : Algebra.IsAlgebraic K
      (K ⊗[R] geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
    isAlgebraic_of_indEtale K K _ (geometricStalk_tensor_ind_etale φ K)
  exact Algebra.IsAlgebraic.isIntegral

/-- At an injective geometric point of a normal domain, the actual geometric
étale stalk is a field. Its field structure follows from the integral field
base change, not from an assumed identification with a separable closure. -/
theorem geometricStalk_isField_of_injective [IsDomain R] [IsIntegrallyClosed R]
    (hφ : Function.Injective φ) :
    IsField (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  let s := Spec.map (CommRingCat.ofHom φ)
  let A := geometricStalk s
  let K := FractionRing R
  let : Algebra R A := (geometricStalkStructureMap φ).toAlgebra
  have hm : ∀ r : nonZeroDivisors R, IsUnit (geometricStalkStructureMap φ r) := by
    intro r
    apply geometricStalk_isUnit_of_evaluation_ne_zero s
    rw [geometricStalkStructureMap_evaluation_apply]
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp r.property)
      (hφ (h.trans (map_zero φ).symm))
  let f : K →+* A := IsLocalization.lift (S := K)
    (g := geometricStalkStructureMap φ) hm
  let : Algebra K A := f.toAlgebra
  have : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq fun r =>
    (RingHom.congr_fun (IsLocalization.lift_comp hm) r).symm
  have : Algebra.IsIntegral K (K ⊗[R] A) := geometricStalk_tensor_isIntegral φ K
  let e : (K ⊗[R] A) →ₐ[K] A :=
    AlgHom.liftEquiv R K A A (AlgHom.id R A)
  have he : Function.Surjective e := by
    intro a
    refine ⟨1 ⊗ₜ[R] a, ?_⟩
    change (1 : K) • a = a
    exact one_smul K a
  have : Algebra.IsIntegral K A := Algebra.IsIntegral.of_surjective e he
  exact isField_of_isIntegral_of_isField' (R := K) (S := A) (Field.toIsField K)

end EtaleFundamentalGroups.StrictHenselian
