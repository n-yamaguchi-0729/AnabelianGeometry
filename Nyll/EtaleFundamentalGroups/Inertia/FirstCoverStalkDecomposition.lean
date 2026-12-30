/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

public import Nyll.EtaleFundamentalGroups.Inertia.AffineNormalizationStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationArithmeticInertiaKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Actual first-cover point stabilizers in an intermediate-open stalk

An actual normalization point whose center lies in an intermediate open
determines a maximal prime over that open's literal local ring. Its full
decomposition image is the stabilizer of the same original first-cover
point. The chart prime, its localization and the comparison of all original
generic Galois maps are constructed in the proof.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory
open ProCGroups.Abelian TopologicalSpace NeronModelInfra
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

universe u v

attribute [local instance] normalizationCommAlgGaloisAction

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

/-- A genuine point of the original first cover supplies the local
normalization prime used by filling. Its decomposition image is exactly
the original point stabilizer, even when the ambient compactification is
larger than the filled open. -/
theorem firstCoverNormalizationPoint_exists_stalkPrime
    {C X U : Scheme.{u}} [IsIntegral C] [IsIntegral X]
    [IsIntegral U] [IsNormalIntegral U]
    (i : X ⟶ C) [IsOpenImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)
    (z : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization)
    (x : X)
    (hx : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z = i x) :
    let A := X.presheaf.stalk x
    let : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) x
    let : IsFractionRing A U.functionField :=
      genericFieldSourceStalk_isFractionRing (U.fromSpecStalk (genericPoint U) ≫ j) x
    let : Algebra A Ω := ((algebraMap U.functionField Ω).comp
      (algebraMap A U.functionField)).toAlgebra
    let : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∃ Q : Ideal (normalizationCommAlgCat A Ω), Q.IsMaximal ∧
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (j ≫ i) Ω π z) =
      (((arithmeticFirstMk π.toMonoidHom.ker).comp
        (fieldSourceAbsoluteGaloisHom U.functionField Ω
          (U.fromSpecStalk (genericPoint U)))).toMonoidHom.comp
        (normalizationDecompositionInclusion A U.functionField Ω Q)).range := by
  intro A instAF fractionA instAΩ towerA
  let V := (C.affineCover.f (C.affineCover.idx (i x))).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange (C.affineCover.f _)
  have hmem : i x ∈ V := C.affineCover.covers (i x)
  have : Nonempty V := ⟨⟨i x, hmem⟩⟩
  let R := Γ(C, V)
  let : Algebra R U.functionField :=
    (j ≫ i).functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing R U.functionField :=
    (j ≫ i).functionField_isFractionRing_of_isOpenImmersionAffine V hV
  let : Algebra C.functionField Ω :=
    ((algebraMap U.functionField Ω).comp
      (j ≫ i).functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let : Algebra R Ω := C.affineExtensionAlgebra V Ω
  have : IsScalarTower R U.functionField Ω :=
    (j ≫ i).functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  have hzV : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z ∈ V :=
    hx.symm ▸ hmem
  obtain ⟨q, hq, hqbase⟩ :=
    exists_openGenericNormalizationChart_point (j ≫ i) Ω V hV z hzV
  have hunder : q.asIdeal.under R = (hV.primeIdealOf ⟨i x, hmem⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (hqbase.trans (congrArg hV.primeIdealOf (Subtype.ext hx)))
  have : (show Ideal (normalizationCommAlgCat R Ω) from q.asIdeal).IsPrime := q.isPrime
  have : (show Ideal (normalizationCommAlgCat R Ω) from q.asIdeal).LiesOver
      (hV.primeIdealOf ⟨i x, hmem⟩).asIdeal := ⟨hunder.symm⟩
  obtain ⟨Q, hQ, hD⟩ := exists_openAffineNormalizationStalkPrime
    i j Ω V hV x hmem q.asIdeal
  refine ⟨Q, hQ, ?_⟩
  have hchart := firstCoverNormalizationPoint_stabilizer_chart (j ≫ i) Ω π V hV
    (show PrimeSpectrum (normalizationCommAlgCat R Ω) from q)
  have hpoint := congrArg
    (fun z' : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization =>
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (j ≫ i) Ω π z')) hq
  refine (hpoint.symm.trans hchart).trans ?_
  ext a
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d.val, hD ▸ d.property⟩, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d.val, hD.symm ▸ d.property⟩, rfl⟩

/- The arithmetic calculation uses the same chart prime and the same
localization for both subgroups. In particular the residue calculation
does not require the original closed point to be rational. -/

/-- At a closed original point over a finite field, one actual stalk
normalization prime supplies both the full first-cover decomposition
image and its full geometric inertia intersection. -/
theorem firstCoverNormalizationPoint_exists_stalkPrime_decomposition_inertia
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    {C X U : Scheme.{u}} [IsIntegral C] [IsIntegral X]
    [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k)) [IsProper c]
    (i : X ⟶ C) [IsOpenImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization)
    (x : X)
    (hx : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z = i x)
    (hclosed : IsClosed ({i x} : Set C)) :
    let π := arithmeticFundamentalGroupHom k κ ((j ≫ i) ≫ c)
      (U.genericExtensionMorphism Ω)
    let A := X.presheaf.stalk x
    let : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) x
    let : IsFractionRing A U.functionField :=
      genericFieldSourceStalk_isFractionRing (U.fromSpecStalk (genericPoint U) ≫ j) x
    let : Algebra A Ω := ((algebraMap U.functionField Ω).comp
      (algebraMap A U.functionField)).toAlgebra
    let : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let q := (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom.comp
      (fieldSourceAbsoluteGaloisHom U.functionField Ω
        (U.fromSpecStalk (genericPoint U))).toMonoidHom
    ∃ Q : Ideal (normalizationCommAlgCat A Ω), Q.IsMaximal ∧
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk (j ≫ i) Ω π z) =
        (q.comp (normalizationDecompositionInclusion A U.functionField Ω Q)).range ∧
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk (j ≫ i) Ω π z) ⊓
          (arithmeticFirstProjection π).toMonoidHom.ker =
        (Q.inertia Gal(Ω/U.functionField)).map q := by
  intro π A instAF fractionA instAΩ towerA q
  let F := U.functionField
  let g := U.fromSpecStalk (genericPoint U)
  let : Algebra k F := stalkAlgebra ((j ≫ i) ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have hbase : g ≫ ((j ≫ i) ≫ c) = Spec.algebraMap k F :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra ((j ≫ i) ≫ c) (genericPoint U)
  have hΩbase : U.genericExtensionMorphism Ω ≫ ((j ≫ i) ≫ c) = Spec.algebraMap k Ω := by
    change (Spec.algebraMap F Ω ≫ g) ≫ ((j ≫ i) ≫ c) = _
    rw [Category.assoc, hbase, ← Spec.map_comp]
    rfl
  let V := (C.affineCover.f (C.affineCover.idx (i x))).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange (C.affineCover.f _)
  have hmem : i x ∈ V := C.affineCover.covers (i x)
  have : Nonempty V := ⟨⟨i x, hmem⟩⟩
  let R := Γ(C, V)
  let : Algebra R F := (j ≫ i).functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing R F :=
    (j ≫ i).functionField_isFractionRing_of_isOpenImmersionAffine V hV
  let : Algebra C.functionField Ω :=
    ((algebraMap F Ω).comp
      (j ≫ i).functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let : Algebra R Ω := C.affineExtensionAlgebra V Ω
  have : IsScalarTower R F Ω :=
    (j ≫ i).functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  have hzV : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z ∈ V :=
    hx.symm ▸ hmem
  have hzclosed :
      IsClosed ({(U.genericExtensionMorphism Ω ≫ (j ≫ i)).fromNormalization z} : Set C) :=
    hx.symm ▸ hclosed
  obtain ⟨Qchart, hchart, hchartbase, hchartmax⟩ :=
    exists_openGenericNormalizationChart_maximalPoint (j ≫ i) Ω V hV z hzV hzclosed
  have : Qchart.asIdeal.IsMaximal := hchartmax
  let cR := hV.fromSpec ≫ c
  let : Algebra k R := (Spec.homEquiv cR).hom.toAlgebra
  have hcR : Spec.algebraMap k R = cR := Spec.homEquiv.symm_apply_apply cR
  have hfinite : (algebraMap k R).FiniteType := by
    have : LocallyOfFiniteType (Spec.algebraMap k R) := by rw [hcR]; infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp hfinite
  have : IsScalarTower k R Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    have he : CommRingCat.ofHom (algebraMap k Ω) =
        CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom (algebraMap R Ω) := by
      apply Spec.map_injective
      have hgeneric : Spec.algebraMap R Ω ≫ hV.fromSpec =
          U.genericExtensionMorphism Ω ≫ (j ≫ i) :=
        spec_algebraMap_openGenericNormalizationChart_fromSpec (j ≫ i) Ω V hV
      have hs : Spec.algebraMap k Ω = Spec.algebraMap R Ω ≫ Spec.algebraMap k R :=
        hΩbase.symm.trans ((Category.assoc (U.genericExtensionMorphism Ω) (j ≫ i) c).symm.trans
          ((congrArg (fun p : Spec (.of Ω) ⟶ C => p ≫ c) hgeneric.symm).trans
            ((Category.assoc (Spec.algebraMap R Ω) hV.fromSpec c).trans
              (congrArg (fun p : Spec (.of R) ⟶ Spec (.of k) => Spec.algebraMap R Ω ≫ p)
                hcR.symm))))
      exact hs.trans (Spec.map_comp _ _).symm
    exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of Ω => f.hom) he
  have hunder : Qchart.asIdeal.under R = (hV.primeIdealOf ⟨i x, hmem⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (hchartbase.trans (congrArg hV.primeIdealOf (Subtype.ext hx)))
  have : Qchart.asIdeal.LiesOver (hV.primeIdealOf ⟨i x, hmem⟩).asIdeal := ⟨hunder.symm⟩
  have hlocal := exists_openAffineNormalizationStalkPrime_and_inertia i j Ω V hV x hmem
  obtain ⟨Q, hQ, hD, hI⟩ := @hlocal Qchart.asIdeal Qchart.isPrime ⟨hunder.symm⟩
  have : (show Ideal (normalizationCommAlgCat R Ω) from Qchart.asIdeal).IsMaximal := hchartmax
  have hchartD := firstCoverNormalizationPoint_stabilizer_chart (j ≫ i) Ω π V hV
    (show PrimeSpectrum (normalizationCommAlgCat R Ω) from Qchart)
  have hpoint := congrArg
    (fun z' : (U.genericExtensionMorphism Ω ≫ (j ≫ i)).normalization =>
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (j ≫ i) Ω π z')) hchart
  have hdecomp := hpoint.symm.trans hchartD
  refine ⟨Q, hQ, ?_, ?_⟩
  · apply hdecomp.trans
    apply Subgroup.ext
    intro a
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨⟨d.val, hD ▸ d.property⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨⟨d.val, hD.symm ▸ d.property⟩, rfl⟩
  · apply (congrArg
      (fun D : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
        D ⊓ (arithmeticFirstProjection π).toMonoidHom.ker) hdecomp).trans
    have h := normalization_arithmetic_quotient_decomposition_inf_ker_eq_inertia_of_finiteType
      k R F κ Ω Qchart.asIdeal ((j ≫ i) ≫ c) g hΩbase
      (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
      (arithmeticFirstProjection π).toMonoidHom rfl
    exact h.trans (congrArg (fun I : Subgroup Gal(Ω/F) => I.map q) hI)

end EtaleFundamentalGroups.Inertia
