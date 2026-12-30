/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.OriginalOpenPointFillingFixed
public import Nyll.AnabelianGeometry.FiniteField.PointSections.PositiveGenusFirstCoverOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Original first-cover point normalizers from actual point fillings

The actual global normalization point supplies a maximal prime in the
literal stalk of the filled open. Applying the all-prime affine fixed
theorem there identifies the geometric normalizer of the original point
stabilizer with its original inertia intersection. The field coefficients,
the generic source, and the normalization-prime comparison are constructed.

For positive genus the original Lang-cover separation supplies the
geometric displacement, so equality of original stabilizers gives equality
of the original first-cover points whenever this rational point filling
remains affine. This theorem does not cover a proper filling or assert
separatedness for all closed points.
-/

@[expose] public section
universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian NeronModelInfra TopologicalSpace
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

private local instance integralOpenDominant
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

variable (k κ Ω : Type u) [Field k] [Fintype k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  {C X U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : X ⟶ C) [IsOpenImmersion i]
  [QuasiCompact (i ≫ c)] [QuasiSeparated (i ≫ c)]
  [IsSeparated (i ≫ c)] [SmoothOfRelativeDimension 1 (i ≫ c)]
  (j : U ⟶ X) [IsOpenImmersion j]
  (P : Spec (.of k) ⟶ X) (hP : P ≫ (i ≫ c) = 𝟙 _)
  (hrange : Set.range j = ({P (IsLocalRing.closedPoint k)} : Set X)ᶜ)
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

variable
  [IsAffine (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  [IsNormalIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  [CompactSpace (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  (p : ℕ) [Fact p.Prime] [CharP κ p]

include hP hrange p

omit [IsNormalIntegral C] in
/-- The full inertia quotient at the same original first-cover point
has no nonidentity fixed class under any positive Frobenius power.
The actual local prime and affine point filling are constructed internally. -/
theorem firstCoverPointFilling_inertiaQuotient_frobenius_fixed_eq_one
    (z : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z =
      i (P (IsLocalRing.closedPoint k))) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ (i ≫ c))
      (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk (j ≫ i) Ω π z)
    let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
    ∀ n : ℕ, n ≠ 0 → ∀ d : D,
      arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ w : A₁ ⧸ D.subgroupOf A₁,
      decompositionInertiaQuotientConj A₁ D d w = w → w = 1 := by
  intro π D
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ (i ≫ c)) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  let g := U.fromSpecStalk (genericPoint U)
  have : IsDominant g := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
  have hgbase : (g ≫ j) ≫ (i ≫ c) = ξ k F := by
    rw [Category.assoc]
    exact fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra
      (j ≫ (i ≫ c)) (genericPoint U)
  let v := P (IsLocalRing.closedPoint k)
  let A := X.presheaf.stalk v
  let : Algebra k A := stalkAlgebra (i ≫ c) v
  let : Algebra A F := genericFieldSourceStalkAlgebra (g ≫ j) v
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (g ≫ j) v
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨Q, hQ, hD⟩ := firstCoverNormalizationPoint_exists_stalkPrime
    i j Ω π z v hz
  have : (show Ideal (integralClosure A Ω) from Q).IsMaximal := hQ
  let fixedAt (H : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) : Prop :=
    let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
    ∀ n : ℕ, n ≠ 0 → ∀ d : H,
      arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ w : A₁ ⧸ H.subgroupOf A₁,
      decompositionInertiaQuotientConj A₁ H d w = w → w = 1
  have hlocal := originalOpenPointFilling_inertiaQuotient_frobenius_fixed_eq_one
    (k := k) (κ := κ) c i p F Ω j P hP hrange g hgbase Q
  exact (congrArg fixedAt hD).mpr hlocal

omit [Fintype k] in
/-- The geometric normalizer of the stabilizer of the same original
first-cover point equals its full inertia intersection. All comparisons
to the actual affine point filling are proved internally. -/
theorem firstCoverPointFilling_geometric_normalizer_eq_inertia
    [Finite k]
    (z : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z =
      i (P (IsLocalRing.closedPoint k))) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ (i ≫ c))
      (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk (j ≫ i) Ω π z)
    (Subgroup.normalizer D).subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker =
      D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  let : Fintype k := Fintype.ofFinite k
  intro π D
  have hPbase : (P ≫ i) ≫ c = 𝟙 _ := by
    rw [Category.assoc]
    exact hP
  have hsurj := firstCoverNormalizationPoint_exists_arithmetic_lift_of_rational
    k κ Ω c (j ≫ i) (P ≫ i) hPbase z hz
  obtain ⟨d, hd⟩ := hsurj (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  apply normalizer_subgroupOf_eq_inertia_of_no_fixed
    (arithmeticFirstProjection π).toMonoidHom.ker D d
  exact firstCoverPointFilling_inertiaQuotient_frobenius_fixed_eq_one
    k κ Ω c i j P hP hrange p z hz 1 one_ne_zero d (hd.trans (pow_one _).symm)

omit [Fintype k] in
/-- Once the actual geometric orbit is known, equal original stabilizers
separate actual first-cover points over an affine rational point filling.
The normalizer input is supplied by the preceding native theorem. -/
theorem firstCoverPointFilling_eq_of_geometricOrbit_eq_of_stabilizer_eq
    [Finite k]
    (z : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z =
      i (P (IsLocalRing.closedPoint k))) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ (i ≫ c))
      (U.genericExtensionMorphism Ω)
    let x := firstCoverNormalizationPointMk (j ≫ i) Ω π z
    ∀ y : FirstCoverNormalizationPoint (j ≫ i) Ω π,
      firstCoverGeometricNormalizationOrbit (j ≫ i) Ω π x =
        firstCoverGeometricNormalizationOrbit (j ≫ i) Ω π y →
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) y =
        MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x → y = x := by
  intro π x y horbit hD
  let A := (arithmeticFirstProjection π).toMonoidHom.ker
  let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x
  obtain ⟨a, ha⟩ :=
    (firstCoverGeometricNormalizationOrbit_eq_iff (j ≫ i) Ω π x y).mp horbit
  have hnorm : (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈ Subgroup.normalizer D := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj
      (a : ArithmeticFirstQuotient π.toMonoidHom.ker) x).symm.trans
        ((congrArg (MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)) ha).trans hD)
  have hnormal : (Subgroup.normalizer D).subgroupOf A = D.subgroupOf A :=
    firstCoverPointFilling_geometric_normalizer_eq_inertia
      k κ Ω c i j P hP hrange p z hz
  have hfix : a ∈ D.subgroupOf A :=
    hnormal ▸ (show a ∈ (Subgroup.normalizer D).subgroupOf A from hnorm)
  exact ha.symm.trans hfix

variable [IsLocallyNoetherian U] [GeometricallyConnected ((j ≫ i) ≫ c)]

omit [Fintype k] in
/-- Positive genus and the original Lang-cover comparison supply the
geometric orbit. Therefore the actual original first-cover points are
separated at a rational boundary point whose filling is affine. -/
theorem firstCoverPointFilling_eq_of_stabilizer_eq_of_genus_pos
    [Finite k]
    (hg : 0 < SmoothProperCurve.geometricGenus k c)
    (z z' : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization)
    (hcenter : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z =
      i (P (IsLocalRing.closedPoint k)))
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z})
    (hz' : IsClosed {(U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z'})
    (hD :
      let π := arithmeticFundamentalGroupHom k κ ((j ≫ i) ≫ c)
        (U.genericExtensionMorphism Ω)
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (j ≫ i) Ω π z) =
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (j ≫ i) Ω π z')) :
    let π := arithmeticFundamentalGroupHom k κ ((j ≫ i) ≫ c)
      (U.genericExtensionMorphism Ω)
    firstCoverNormalizationPointMk (j ≫ i) Ω π z =
      firstCoverNormalizationPointMk (j ≫ i) Ω π z' := by
  intro π
  have horbit := firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq_of_genus_pos
    k κ Ω c (j ≫ i) hg z z' hz hz' hD
  have hseparate := firstCoverPointFilling_eq_of_geometricOrbit_eq_of_stabilizer_eq
    k κ Ω c i j P hP hrange p z hcenter
  simp only [π] at horbit hD ⊢
  exact (hseparate (firstCoverNormalizationPointMk (j ≫ i) Ω
    (arithmeticFundamentalGroupHom k κ (j ≫ (i ≫ c))
      (U.genericExtensionMorphism Ω)) z') horbit hD.symm).symm

end AnabelianGeometry.FiniteField
