/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceCompleteValuationModel

/-! # The local and original scalar towers of a completed valuation -/

public section

noncomputable section

open IsLocalRing
open CategoryTheory AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

/-- The extension valuation used for the primary kernel computation has the
actual scalar towers on both the fraction and the residue fields. -/
theorem exists_extensionValuation_with_scalarTowers
    {E L Γ : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [IsSepClosed (ResidueField v.valuationSubring)] :
    let R := v.valuationSubring
    ∀ [Algebra R L],
      (algebraMap R L : R →+* L) = (algebraMap E L).comp R.subtype →
    ∃ (V : ValuationSubring L) (_ : Algebra R V) (_ : IsScalarTower R V L)
      (_ : IsLocalHom (algebraMap R V)) (_ : Algebra R (ResidueField V))
      (_ : IsScalarTower R V (ResidueField V))
      (_ : Algebra (ResidueField R) (ResidueField V)),
      IsScalarTower R (ResidueField R) (ResidueField V) ∧
      Function.Surjective ((V.decompositionSubgroup E).subtype.comp
        (V.inertiaSubgroup E).subtype) := by
  intro R hAlg hRL
  obtain ⟨V, j, hj, hV, hSurj⟩ :
      ∃ (V : ValuationSubring L) (j : R →+* V), IsLocalHom j ∧
        V.subtype.comp j = (algebraMap E L).comp R.subtype ∧
        Function.Surjective ((V.decompositionSubgroup E).subtype.comp
          (V.inertiaSubgroup E).subtype) := by
    let _ : Algebra R L := ((algebraMap E L).comp R.subtype).toAlgebra
    exact exists_extensionValuation_inertia_surjective (L := L) v
  let _ : Algebra R V := j.toAlgebra
  let hT : IsScalarTower R V L := IsScalarTower.of_algebraMap_eq' (hRL.trans hV.symm)
  let _ : IsLocalHom (algebraMap R V) := hj
  let _ : Algebra R (ResidueField V) := ((residue V).comp j).toAlgebra
  let hTV : IsScalarTower R V (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (ResidueField R) (ResidueField V) := (ResidueField.map j).toAlgebra
  let hTκ : IsScalarTower R (ResidueField R) (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (ResidueField.map_residue j x).symm)
  exact ⟨V, inferInstance, hT, hj, inferInstance, hTV, inferInstance, hTκ, hSurj⟩

/-- The original and completed geometric generic fields have the same
structure map to the original valuation ring. -/
theorem completedDVR_originalGenericCoefficientSquare
    {A R F E K L : Type} [CommRing A] [CommRing R]
    [Field F] [Field E] [Field K] [Field L]
    [Algebra A F] [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    [Algebra F E] [Algebra F K] [Algebra K L] (i : A →+* R)
    (hi : (algebraMap R E).comp i = (algebraMap F E).comp (algebraMap A F))
    (hb : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K)) :
    Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F := by
  change Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ Spec.map (CommRingCat.ofHom i) =
    Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A F))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq R E L,
    RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hb, RingHom.comp_assoc]

end AnabelianGeometry.WeightFiltration
