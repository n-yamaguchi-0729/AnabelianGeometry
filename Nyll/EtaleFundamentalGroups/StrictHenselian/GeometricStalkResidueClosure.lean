/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStructure
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkPrimeResidueSeparable
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableClosure
import Nyll.ValuedFieldTheory.Valuation.Completion.SeparableClosedRange

/-!
# Identifying the geometric stalk's residue field with the chosen closure

The stalk residue field is separably closed and separable over the base
residue field. Its evaluation image consists exactly of the separable
elements in the chosen geometric field, even if the latter is larger.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The actual residue embedding is linear over the original residue field,
as witnessed on residues of original coefficients. -/
def geometricStalkResidueAlgHom
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [IsSepClosed Ω]
    [Algebra (IsLocalRing.ResidueField R) Ω] :
    let φ := (algebraMap (IsLocalRing.ResidueField R) Ω).comp (IsLocalRing.residue R)
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    let : IsLocalHom (algebraMap R (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
      change IsLocalHom (geometricStalkStructureMap φ)
      exact geometricStalkStructureMap_isLocalHom φ
    IsLocalRing.ResidueField (geometricStalk (Spec.map (CommRingCat.ofHom φ))) →ₐ[
      IsLocalRing.ResidueField R] Ω := by
  intro φ actualStructureAlgebra actualStructureLocal
  refine { geometricStalkResidueEmbedding (Spec.map (CommRingCat.ofHom φ)) with
    commutes' := ?_ }
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := R) x
  change geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ))
    (geometricStalkStructureMap φ a) = algebraMap (IsLocalRing.ResidueField R) Ω
      (IsLocalRing.residue R a)
  exact geometricStalkStructureMap_evaluation_apply φ a

/-- The image of the actual geometric-stalk residue consists exactly of
separable elements over the original residue field. -/
theorem geometricStalkResidueEmbedding_mem_range_iff
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [IsSepClosed Ω]
    [Algebra (IsLocalRing.ResidueField R) Ω] (α : Ω) :
    α ∈ Set.range (geometricStalkResidueEmbedding
      (Spec.map (CommRingCat.ofHom
        ((algebraMap (IsLocalRing.ResidueField R) Ω).comp (IsLocalRing.residue R))))) ↔
      IsSeparable (IsLocalRing.ResidueField R) α := by
  let φ := (algebraMap (IsLocalRing.ResidueField R) Ω).comp (IsLocalRing.residue R)
  let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
    (geometricStalkStructureMap φ).toAlgebra
  have : IsLocalHom (algebraMap R (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
    change IsLocalHom (geometricStalkStructureMap φ)
    exact geometricStalkStructureMap_isLocalHom φ
  have : Algebra.IsSeparable (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) :=
    geometricStalk_residue_isSeparable R Ω φ
  constructor
  · rintro ⟨x, rfl⟩
    exact (Algebra.IsSeparable.isSeparable (IsLocalRing.ResidueField R) x).map
      (geometricStalkResidueAlgHom R Ω) (geometricStalkResidueAlgHom R Ω).injective
  · intro h
    exact AlgHom.mem_fieldRange.mp
      (ValuationTheory.Completion.mem_fieldRange_of_isSeparable_of_isSepClosed
        (geometricStalkResidueAlgHom R Ω) h)

/-- The residue embedding of the actual geometric étale stalk is onto a
chosen separable closure, since every element is separable. -/
theorem geometricStalkResidueEmbedding_bijective
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [IsSepClosed Ω]
    [Algebra (IsLocalRing.ResidueField R) Ω]
    [Algebra.IsSeparable (IsLocalRing.ResidueField R) Ω] :
    Function.Bijective (geometricStalkResidueEmbedding
      (Spec.map (CommRingCat.ofHom
        ((algebraMap (IsLocalRing.ResidueField R) Ω).comp
          (IsLocalRing.residue R))))) :=
  ⟨(geometricStalkResidueEmbedding _).injective,
    fun α => (geometricStalkResidueEmbedding_mem_range_iff R Ω α).mpr
      (Algebra.IsSeparable.isSeparable (IsLocalRing.ResidueField R) α)⟩

/-- The actual residue image is precisely the separable part of the geometric
field. In particular this statement applies to the normalization residue
field even when it contains inseparable elements over the base residue field. -/
theorem geometricStalkResidueAlgHom_fieldRange
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [IsSepClosed Ω]
    [Algebra (IsLocalRing.ResidueField R) Ω] :
    let φ := (algebraMap (IsLocalRing.ResidueField R) Ω).comp (IsLocalRing.residue R)
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    let : IsLocalHom (algebraMap R (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
      change IsLocalHom (geometricStalkStructureMap φ)
      exact geometricStalkStructureMap_isLocalHom φ
    (geometricStalkResidueAlgHom R Ω).fieldRange =
      separableClosure (IsLocalRing.ResidueField R) Ω := by
  intro φ actualStructureAlgebra actualStructureLocal
  apply IntermediateField.ext
  intro α
  exact geometricStalkResidueEmbedding_mem_range_iff R Ω α

/-- The constructed stalk residue is the actual separable closure inside the
chosen geometric field, with the original residue coefficient action. -/
def geometricStalkResidueSeparableClosureEquiv
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [IsSepClosed Ω]
    [Algebra (IsLocalRing.ResidueField R) Ω] :
    let φ := (algebraMap (IsLocalRing.ResidueField R) Ω).comp (IsLocalRing.residue R)
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    let : IsLocalHom (algebraMap R (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
      change IsLocalHom (geometricStalkStructureMap φ)
      exact geometricStalkStructureMap_isLocalHom φ
    IsLocalRing.ResidueField (geometricStalk (Spec.map (CommRingCat.ofHom φ))) ≃ₐ[
      IsLocalRing.ResidueField R] separableClosure (IsLocalRing.ResidueField R) Ω := by
  intro φ actualStructureAlgebra actualStructureLocal
  exact (geometricStalkResidueAlgHom R Ω).equivFieldRange.trans
    (IntermediateField.equivOfEq (geometricStalkResidueAlgHom_fieldRange R Ω))

/-- The residue comparison retains the literal embedding into the chosen
geometric field. -/
theorem geometricStalkResidueSeparableClosureEquiv_apply
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [IsSepClosed Ω]
    [Algebra (IsLocalRing.ResidueField R) Ω] :
    let φ := (algebraMap (IsLocalRing.ResidueField R) Ω).comp (IsLocalRing.residue R)
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    let : IsLocalHom (algebraMap R (geometricStalk (Spec.map (CommRingCat.ofHom φ)))) := by
      change IsLocalHom (geometricStalkStructureMap φ)
      exact geometricStalkStructureMap_isLocalHom φ
    ∀ x : IsLocalRing.ResidueField (geometricStalk (Spec.map (CommRingCat.ofHom φ))),
      ((geometricStalkResidueSeparableClosureEquiv R Ω x :
        separableClosure (IsLocalRing.ResidueField R) Ω) : Ω) =
          geometricStalkResidueEmbedding (Spec.map (CommRingCat.ofHom φ)) x := by
  intro φ actualStructureAlgebra actualStructureLocal x
  rfl

/-- In residue characteristic zero the residue field of the constructed
geometric stalk is canonically identified with the very algebraic closure
used to define its closed geometric point. -/
def geometricStalkResidueAlgebraicClosureEquiv
    (R : Type u) [CommRing R] [IsLocalRing R]
    [CharZero (IsLocalRing.ResidueField R)] :
    IsLocalRing.ResidueField
      (geometricStalk (Spec.map (CommRingCat.ofHom
        ((algebraMap (IsLocalRing.ResidueField R)
            (AlgebraicClosure (IsLocalRing.ResidueField R))).comp
          (IsLocalRing.residue R))))) ≃+*
      AlgebraicClosure (IsLocalRing.ResidueField R) :=
  RingEquiv.ofBijective _ (geometricStalkResidueEmbedding_bijective R
    (AlgebraicClosure (IsLocalRing.ResidueField R)))

end EtaleFundamentalGroups.StrictHenselian
