/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverGeometricOrbitSeparation
public import Nyll.AnabelianGeometry.FiniteField.PointSections.OriginalPointNormalizers

/-!
# Separatedness on the original first cover

Actual Lang and Kummer covers first put the two original points in one
geometric orbit. Full-inertia fixed vanishing identifies the geometric
normalizer of the same original stabilizer. The resulting displacement
therefore fixes the point. The conclusion concerns the actual first-cover
points, includes arbitrary closed residue degrees and boundary points,
and retains the genus-zero types with three or four geometric punctures.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ))

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

include hhyperbolic

/-- Equality of the original full first-cover decomposition stabilizers
separates the original first-cover images of arbitrary closed normalization
points. The geometric displacement and its fixedness are both proved. -/
theorem firstCoverNormalizationPointMk_eq_of_stabilizer_eq
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z})
    (hz' : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z'})
    (hD : MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z) =
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z')) :
    firstCoverNormalizationPointMk j Ω π z = firstCoverNormalizationPointMk j Ω π z' := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  let x := firstCoverNormalizationPointMk j Ω π z
  let y := firstCoverNormalizationPointMk j Ω π z'
  let A := (arithmeticFirstProjection π).toMonoidHom.ker
  let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x
  have horbit := firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq
    k κ Ω c j hhyperbolic z z' hz hz' hD
  obtain ⟨a, ha⟩ := (firstCoverGeometricNormalizationOrbit_eq_iff j Ω π x y).mp horbit
  have hnorm : (a : ArithmeticFirstQuotient (π).toMonoidHom.ker) ∈
      Subgroup.normalizer D := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj
      (a : ArithmeticFirstQuotient (π).toMonoidHom.ker) x).symm.trans
        ((congrArg (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)) ha).trans
          hD.symm)
  have hnormal : (Subgroup.normalizer D).subgroupOf A = D.subgroupOf A :=
    firstCoverNormalizationPoint_geometric_normalizer_eq_inertia k κ Ω c j z hz
  have hfix : a ∈ D.subgroupOf A :=
    hnormal ▸ (show a ∈ (Subgroup.normalizer D).subgroupOf A from hnorm)
  exact (ha.symm.trans hfix).symm

/-- S10: actual closed points of the original first cover are determined by
their actual decomposition subgroups, for every affine hyperbolic type. -/
theorem firstCoverNormalizationPoint_eq_of_stabilizer_eq
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C))
    (hy : IsClosed ({firstCoverNormalizationBase j Ω π y} : Set C))
    (hD : MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x =
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) y) : x = y := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  obtain ⟨z', rfl⟩ := Quotient.exists_rep y
  exact firstCoverNormalizationPointMk_eq_of_stabilizer_eq
    k κ Ω c j hhyperbolic z z' hx hy hD

/-- The literal decomposition-subgroup map is injective on the original
closed first-cover points. -/
theorem firstCoverDecomposition_injective_on_closed :
    Function.Injective (fun x :
      {x : FirstCoverNormalizationPoint j Ω π //
        IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C)} =>
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x.val) := by
  intro x y h
  exact Subtype.ext (firstCoverNormalizationPoint_eq_of_stabilizer_eq
    k κ Ω c j hhyperbolic x.val y.val x.property y.property h)

end AnabelianGeometry.FiniteField
