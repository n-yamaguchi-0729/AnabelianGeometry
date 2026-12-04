/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.RationalClosedPointEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldFunctoriality
public import Nyll.ClassFieldTheory.Algebra.GaloisRestrictionFinrankOne

/-!
# Original rational-point maps and the same point in residue coordinates

The original residue point at the center of a rational section is its
actual scalar extension. Equality of the resulting geometric points gives
the specified comparison of the original field-source Galois maps. The
degree-one restriction equivalence then presents both maps on the same
original base Galois group.

All point morphisms, residue fields, and fiber comparisons are the existing
ones. The comparison of Galois maps is derived from their actual geometric
points, rather than supplied as an additional compatibility hypothesis.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace EtaleFundamentalGroups.Inertia

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

/-- The actual place-residue point at the center of a rational section is
the scalar extension of that same section. -/
theorem closedPointPlaceResiduePoint_eq_scalarExtension_of_rationalPoint
    (x : closedPoints X) (P : Spec (.of k) ⟶ X) (hP : P ≫ c = 𝟙 _)
    (hcenter : P (IsLocalRing.closedPoint k) = x.val) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    closedPointPlaceResiduePoint c x = ξ k (closedPointPlace c x).ResidueField ≫ P := by
  intro baseAlgebra
  exact Scheme.fieldPoint_eq_comp_rationalSection_of_center_eq c P hP
    (ξ k (closedPointPlace c x).ResidueField) (closedPointPlaceResiduePoint c x)
    (closedPointPlaceResiduePoint_comp_base c x)
    ((closedPointPlaceResiduePoint_apply c x _).trans hcenter.symm)

/-- A specified comparison for the original rational point induces a
comparison for its actual residue point, intertwining the original Galois
maps by literal scalar restriction on every automorphism. -/
theorem exists_repointedResidueGaloisHom_eq_rationalPoint_restrictScalars
    (x : closedPoints X) (P : Spec (.of k) ⟶ X) (hP : P ≫ c = 𝟙 _)
    (hcenter : P (IsLocalRing.closedPoint k) = x.val) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    let v := closedPointPlace c x
    ∀ (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
      [Algebra v.ResidueField κ] [IsScalarTower k v.ResidueField κ]
      [IsSepClosure v.ResidueField κ]
      {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
      (tP : fiber (ξ k κ ≫ P) ≅ fiber y),
    ∃ tR : fiber (ξ v.ResidueField κ ≫ closedPointPlaceResiduePoint c x) ≅ fiber y,
      ∀ σ : Gal(κ/v.ResidueField),
        repointedFieldPointGaloisHom v.ResidueField κ
            (closedPointPlaceResiduePoint c x) y tR σ =
          repointedFieldPointGaloisHom k κ P y tP (σ.restrictScalars k) := by
  intro baseAlgebra v κ fieldκ baseAlgebraκ baseClosure closedκ
    residueAlgebra residueTower residueClosure Ω fieldΩ closedΩ y tP
  have hpoint : ξ v.ResidueField κ ≫ closedPointPlaceResiduePoint c x =
      ξ k κ ≫ P := by
    rw [closedPointPlaceResiduePoint_eq_scalarExtension_of_rationalPoint c x P hP hcenter,
      ← Category.assoc, fieldGeometricPoint_comp k v.ResidueField κ]
  let e : fiber (ξ v.ResidueField κ ≫ closedPointPlaceResiduePoint c x) ≅
      fiber (ξ k κ ≫ P) := eqToIso (congrArg fiber hpoint)
  refine ⟨e ≪≫ tP, ?_⟩
  intro σ
  change (e ≪≫ tP).conjAut
      (fieldSourceAbsoluteGaloisHom v.ResidueField κ (closedPointPlaceResiduePoint c x) σ) =
    tP.conjAut (fieldSourceAbsoluteGaloisHom k κ P (σ.restrictScalars k))
  rw [Iso.trans_conjAut]
  exact congrArg tP.conjAut (fieldSourceAbsoluteGaloisHom_eqToIso k v.ResidueField κ
    (closedPointPlaceResiduePoint c x) P hpoint σ)

/-- The existing rational-point/degree-one closed-point equivalence and
the existing degree-one Galois restriction equivalence identify the two
original point maps on the single base Galois group. -/
theorem exists_repointedDegreeOneClosedPointGaloisHom_eq_rationalPoint
    (P : {P : Spec (.of k) ⟶ X // P ≫ c = 𝟙 _}) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    let x := (rationalPointEquivDegreeOneClosedPoint c P).val
    let v := closedPointPlace c x
    ∀ (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
      [Algebra v.ResidueField κ] [IsScalarTower k v.ResidueField κ]
      [IsSepClosure v.ResidueField κ]
      {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
      (tP : fiber (ξ k κ ≫ P.val) ≅ fiber y),
    let e := ClassFieldTheory.galoisRestrictScalarsEquivOfFinrankOne
      (E := κ) (show Module.finrank k v.ResidueField = 1 from
        (rationalPointEquivDegreeOneClosedPoint c P).property)
    ∃ tR : fiber (ξ v.ResidueField κ ≫ closedPointPlaceResiduePoint c x) ≅ fiber y,
      ∀ σ : Gal(κ/k),
        repointedFieldPointGaloisHom v.ResidueField κ
            (closedPointPlaceResiduePoint c x) y tR (e.symm σ) =
          repointedFieldPointGaloisHom k κ P.val y tP σ := by
  intro baseAlgebra x v κ fieldκ baseAlgebraκ baseClosure closedκ
    residueAlgebra residueTower residueClosure Ω fieldΩ closedΩ y tP e
  have hcenter : P.val (IsLocalRing.closedPoint k) = x.val :=
    (rationalPointEquivDegreeOneClosedPoint_apply_val c P).symm
  obtain ⟨tR, htR⟩ := exists_repointedResidueGaloisHom_eq_rationalPoint_restrictScalars
    c x P.val P.property hcenter κ y tP
  refine ⟨tR, ?_⟩
  intro σ
  have h := htR (e.symm σ)
  have he : (e.symm σ).restrictScalars k = σ := e.apply_symm_apply σ
  rw [he] at h
  exact h

end EtaleFundamentalGroups.Inertia
