/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSectionFamilies
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSeparatedness
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorFirstCoverDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# A common original interior germ determines the same actual point

Two representatives of the same raw germ agree on an actual open constant
subgroup. On that subgroup's finite constant cover, their common section is
a full arithmetic section. At each of the two original interior points,
trivial full inertia makes its range the entire decomposition group.
Separatedness applies on this same hyperbolic constant cover, and its actual
first-cover point equivalence returns equality of the original points.

The argument does not replace an open subgroup of a decomposition group by
the original whole group. Equality of the whole groups is used only after
passing to the indicated actual constant cover.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

private theorem top_section_range_eq_of_inf_ker_eq_bot
    {P Γ : Type*} [Group P] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (D : Subgroup P)
    (s : ArithmeticSection π (⊤ : OpenSubgroup Γ))
    (hcap : D ⊓ π.toMonoidHom.ker = ⊥)
    (hs : s.hom.toMonoidHom.range ≤ D) : s.hom.toMonoidHom.range = D := by
  apply le_antisymm hs
  intro x hx
  let g : (⊤ : OpenSubgroup Γ) := ⟨π x, by trivial⟩
  have hmem : s.hom g * x⁻¹ ∈ D ⊓ π.toMonoidHom.ker := by
    refine ⟨D.mul_mem (hs ⟨g, rfl⟩) (D.inv_mem hx), ?_⟩
    change π (s.hom g * x⁻¹) = 1
    rw [map_mul, map_inv, s.over g]
    exact mul_inv_cancel (π x)
  exact ⟨g, mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hcap ▸ hmem))⟩

variable (k κ Ω : Type uGeom) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C U : Scheme.{uGeom}} [IsIntegral C] [IsNormalIntegral C]
  [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ))

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

include hhyperbolic in
/-- Actual closed interior points carrying the same raw germ coincide.
The equality of whole decomposition groups is proved on the common actual
finite constant cover before invoking S10. -/
theorem firstCoverInteriorPoint_eq_of_sameGerm
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C))
    (hy : IsClosed ({firstCoverNormalizationBase j Ω π y} : Set C))
    (hxin : firstCoverNormalizationBase j Ω π x ∈ Set.range j)
    (hyin : firstCoverNormalizationBase j Ω π y ∈ Set.range j)
    {G H : OpenSubgroup Gal(κ/k)}
    (s : ArithmeticSection (arithmeticFirstProjection π) G)
    (t : ArithmeticSection (arithmeticFirstProjection π) H)
    (hs : s.hom.toMonoidHom.range ≤
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x)
    (ht : t.hom.toMonoidHom.range ≤
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) y)
    (hst : SameGerm s t) : x = y := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  have : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  obtain ⟨J, hJG, hJH, heq⟩ := hst
  let r := s.restrict J hJG
  have hrx : r.hom.toMonoidHom.range ≤
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x := by
    rintro z ⟨g, rfl⟩
    exact hs ⟨⟨g.val, hJG g.property⟩, rfl⟩
  have hry : r.hom.toMonoidHom.range ≤
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) y := by
    rintro z ⟨g, rfl⟩
    change s.hom ⟨g.val, hJG g.property⟩ ∈ _
    rw [heq g]
    exact ht ⟨⟨g.val, hJH g.property⟩, rfl⟩
  obtain ⟨E, hfin, hfix, a, ha⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply J
  have : FiniteDimensional k E := hfin
  have : Finite E := Module.finite_of_finite k
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  let cE := constantBaseChangeCompactificationStructure k E c
  let jE := constantBaseChangeOpen k E c j
  let fE := Limits.pullback.fst (originalConstantFieldCover k E).hom (j ≫ c)
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsNormalIntegral W.left := isNormalIntegral_left_of_isConnected_finiteEtale W
  have : IsLocallyNoetherian W.left := isLocallyNoetherian_left_finiteEtale W
  have : IsAffineHom (show W.left ⟶ U from W.hom) :=
    (show IsFiniteEtale W.hom from W.prop).toIsFinite.toIsAffineHom
  have : IsAffine W.left := isAffine_of_isAffineHom (X := W.left) (Y := U) W.hom
  have : SmoothOfRelativeDimension 1 cE := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  have : GeometricallyIntegral cE := inferInstanceAs
    (GeometricallyIntegral (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  have hstructure : jE ≫ cE = fE := constantBaseChangeOpen_structure k E c j
  have hconnected : GeometricallyConnected fE :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @GeometricallyConnected))
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j ≫ c)).flip
      (inferInstance : GeometricallyConnected (j ≫ c))
  have : GeometricallyConnected (jE ≫ cE) := hstructure.symm ▸ hconnected
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let instLΩ : Algebra W.left.functionField Ω :=
    constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  have : IsScalarTower U.functionField W.left.functionField Ω :=
    constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  have : IsSepClosure W.left.functionField Ω := constantCover_isSepClosure k κ Ω (j ≫ c) E
  let πE := arithmeticFundamentalGroupHom E κ fE (W.left.genericExtensionMorphism Ω)
  let : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) :=
    firstCoverNormalizationPointAction (U := W.left) jE Ω πE
  let eX : FirstCoverNormalizationPoint j Ω π ≃
      FirstCoverNormalizationPoint (U := W.left) jE Ω πE :=
    constantCoverFirstNormalizationPointEquiv k κ Ω c j E J hfix a ha
  let rE := constantCoverGenericSection k κ Ω c j E J hfix a ha r
  have hxE := (constantCoverFirstNormalizationPointEquiv_closed_interior_iff
    k κ Ω c j E J hfix a ha x).mp ⟨hx, hxin⟩
  have hyE := (constantCoverFirstNormalizationPointEquiv_closed_interior_iff
    k κ Ω c j E J hfix a ha y).mp ⟨hy, hyin⟩
  have hrxE : rE.hom.toMonoidHom.range ≤
      MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) (eX x) :=
    (constantCoverGenericSection_range_le_stabilizer_iff
      k κ Ω c j E J hfix a ha r x).mpr hrx
  have hryE : rE.hom.toMonoidHom.range ≤
      MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) (eX y) :=
    (constantCoverGenericSection_range_le_stabilizer_iff
      k κ Ω c j E J hfix a ha r y).mpr hry
  let interiorKernelAt (q : W.left ⟶ Spec (.of E)) : Prop :=
    let πq := arithmeticFundamentalGroupHom E κ q (W.left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πq.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := W.left) jE Ω πq) :=
      firstCoverNormalizationPointAction (U := W.left) jE Ω πq
    ∀ (z : FirstCoverNormalizationPoint (U := W.left) jE Ω πq),
      IsClosed ({firstCoverNormalizationBase jE Ω πq z} :
        Set (constantBaseChangeCompactification k E c)) →
      firstCoverNormalizationBase jE Ω πq z ∈ Set.range jE →
      MulAction.stabilizer (ArithmeticFirstQuotient πq.toMonoidHom.ker) z ⊓
        (arithmeticFirstProjection πq).toMonoidHom.ker = ⊥
  have hcap := firstCoverInteriorPoint_decomposition_inf_ker_eq_bot E κ Ω cE jE
  have hcapTyped : interiorKernelAt (jE ≫ cE) := hcap
  have hcapE := (congrArg interiorKernelAt hstructure).mp hcapTyped
  have hDx := top_section_range_eq_of_inf_ker_eq_bot (arithmeticFirstProjection πE)
    (MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) (eX x)) rE
    (hcapE (eX x) hxE.1 hxE.2) hrxE
  have hDy := top_section_range_eq_of_inf_ker_eq_bot (arithmeticFirstProjection πE)
    (MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) (eX y)) rE
    (hcapE (eX y) hyE.1 hyE.2) hryE
  have hhyperE := (constantCover_hyperbolic_iff k E κ c j).mpr hhyperbolic
  let separatedAt (q : W.left ⟶ Spec (.of E)) : Prop :=
    let πq := arithmeticFundamentalGroupHom E κ q (W.left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πq.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := W.left) jE Ω πq) :=
      firstCoverNormalizationPointAction (U := W.left) jE Ω πq
    ∀ (xE yE : FirstCoverNormalizationPoint (U := W.left) jE Ω πq),
      IsClosed ({firstCoverNormalizationBase jE Ω πq xE} :
        Set (constantBaseChangeCompactification k E c)) →
      IsClosed ({firstCoverNormalizationBase jE Ω πq yE} :
        Set (constantBaseChangeCompactification k E c)) →
      MulAction.stabilizer (ArithmeticFirstQuotient πq.toMonoidHom.ker) xE =
        MulAction.stabilizer (ArithmeticFirstQuotient πq.toMonoidHom.ker) yE → xE = yE
  have hsep := firstCoverNormalizationPoint_eq_of_stabilizer_eq E κ Ω cE jE hhyperE
  have hsepTyped : separatedAt (jE ≫ cE) := hsep
  have hsepE := (congrArg separatedAt hstructure).mp hsepTyped
  exact eX.injective (hsepE (eX x) (eX y) hxE.1 hyE.1 (hDx.symm.trans hDy))

include hhyperbolic in
/-- The actual singleton interior families are disjoint unless they belong
to the same original first-cover point. -/
theorem firstCoverInteriorPoint_eq_of_common_quasiSection
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C))
    (hy : IsClosed ({firstCoverNormalizationBase j Ω π y} : Set C))
    (hxin : firstCoverNormalizationBase j Ω π x ∈ Set.range j)
    (hyin : firstCoverNormalizationBase j Ω π y ∈ Set.range j)
    (q : QuasiSection (arithmeticFirstProjection π))
    (hqx : q ∈ firstCoverPointQuasiSections j Ω π x)
    (hqy : q ∈ firstCoverPointQuasiSections j Ω π y) : x = y := by
  obtain ⟨G, s, hs, hsD⟩ := hqx
  obtain ⟨H, t, ht, htD⟩ := hqy
  exact firstCoverInteriorPoint_eq_of_sameGerm k κ Ω c j hhyperbolic
    x y hx hy hxin hyin s t hsD htD ((quasiSection_eq_iff s t).mp (hs.trans ht.symm))

end AnabelianGeometry.FiniteField.ArithmeticSection
