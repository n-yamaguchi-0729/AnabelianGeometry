/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.GenusZeroTwoPunctures
public import Nyll.AlgebraicCurves.Cohomology.FiniteH0H1StructureSheafAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelIsoFunctionFieldGermEq
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# The two-puncture chart from coherent genus zero

Starting from the actual structure-sheaf H¹ dimension of a smooth proper integral curve,
we construct its curve model and transport both specified punctures. The resulting scheme
isomorphism identifies their complement with the spectrum of the Laurent polynomial ring.
This geometric theorem alone does not assert the structure of its étale fundamental group.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- Over an algebraically closed field, a smooth proper integral curve of coherent genus zero
minus any two distinct closed points is isomorphic as a scheme to the Laurent polynomial chart.
There is no characteristic assumption, and neither coordinates nor a curve model are inputs. -/
theorem nonempty_laurent_iso_of_finrank_H1_eq_zero_complement_pair
    {K : Type} [Field K] [IsAlgClosed K]
    (X : Scheme.{0}) [IsIntegral X] (c : X ⟶ Spec (.of K))
    [IsProper c] [SmoothOfRelativeDimension 1 c] (𝒱 : X.TwoAffineOpenCover)
    (hg : Module.finrank K (𝒱.structureSheafSections c).H1 = 0)
    (x y : closedPoints X) (hne : x ≠ y)
    (U : X.Opens) (hU : (U : Set X) = {x.val, y.val}ᶜ) :
    Nonempty (U.toScheme ≅ Spec (.of (LaurentPolynomial K))) := by
  let fieldAlgebra : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
  have comparison : Module.finrank K (𝒱.structureSheafSections c).H1 =
      genusFF K X.functionField := (finite_H0_H1_structureSheaf_of_isAlgClosed 𝒱 c).2.2.2
  have genusZero : genusFF K X.functionField = 0 := comparison.symm.trans hg
  obtain ⟨fieldCurve, fieldFiniteType, M, i, _, _⟩ :=
    SmoothProperCurve.exists_curveModel_iso_germToFunctionField_eq_of_isAlgClosed K X c
  let z : closedPoints M.C := ⟨i.inv.base x.val, by
    change IsClosed ({i.inv.base x.val} : Set M.C)
    rw [← Set.image_singleton]
    exact (Scheme.homeoOfIso i.symm).isClosedMap _ x.property⟩
  let w : closedPoints M.C := ⟨i.inv.base y.val, by
    change IsClosed ({i.inv.base y.val} : Set M.C)
    rw [← Set.image_singleton]
    exact (Scheme.homeoOfIso i.symm).isClosedMap _ y.property⟩
  have hzw : z ≠ w := by
    intro heq
    apply hne
    apply Subtype.ext
    exact (Scheme.homeoOfIso i.symm).injective (congrArg Subtype.val heq)
  have hz : i.hom.base z.val = x.val := (Scheme.homeoOfIso i).apply_symm_apply x.val
  have hw : i.hom.base w.val = y.val := (Scheme.homeoOfIso i).apply_symm_apply y.val
  let V : M.C.Opens := i.hom ⁻¹ᵁ U
  have hV : (V : Set M.C) = {z.val, w.val}ᶜ := by
    apply Set.ext
    intro a
    change i.hom.base a ∈ (U : Set X) ↔ a ∉ {z.val, w.val}
    rw [hU, ← hz, ← hw]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact not_congr (or_congr (Scheme.homeoOfIso i).injective.eq_iff
      (Scheme.homeoOfIso i).injective.eq_iff)
  obtain ⟨j⟩ := nonempty_laurent_iso_of_genus_zero_complement_pair M genusZero z w hzw V hV
  exact ⟨(i.hom.preimageIso U).symm ≪≫ j⟩

end AnabelianGeometry.GeometricFundamentalGroup
