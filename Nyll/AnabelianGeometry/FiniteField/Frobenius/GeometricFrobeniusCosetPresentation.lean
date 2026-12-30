/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.FrobeniusSectionCosets
public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSectionFamilies
public import Nyll.AnabelianGeometry.FiniteField.PointCount
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.AffineNormalizationStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorFirstCoverDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The native finite coset presentation of geometric Frobenius values

At the original finite constant field, every geometric full section lies
over an actual rational point. Choose one actual absolute-normalization lift
of each rational point. The geometric first kernel acts transitively on all
other lifts, and conjugation leaves their abelianized Frobenius sets and
inertia images unchanged. The original geometric value set is therefore the
union of the selected rational-point cosets.

At an interior point the full inertia vanishes. Thus this union consists of
finitely many interior values and one full native inertia coset for each
actual rational boundary point. The inertia directions are identified with
the full inertia at a prime of the same original stalk. No classification
of section families, distinctness of the cosets, or inertia separation is
assumed here.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian NeronModelInfra SchemeTheory

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

attribute [local instance] normalizationCommAlgGaloisAction

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c]
  (j : U ⟶ C) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
local notation "π₁" => arithmeticFirstProjection π
local notation "χ" => TopologicalAbelianization.mk P₁
local notation "Fr" => FiniteField.frobeniusAlgEquivOfAlgebraic k κ
local notation "RC" => SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c
local notation "D" => MulAction.stabilizer P₁

private local instance firstQuotientTotallyDisconnected : TotallyDisconnectedSpace P₁ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (arithmeticFirstKernel (π).toMonoidHom.ker)
    (arithmeticFirstKernel_isClosed (π).toMonoidHom.ker)

private local instance compactPointDecomposition (x : FirstCoverNormalizationPoint j Ω π) :
    CompactSpace (D x) :=
  isCompact_iff_compactSpace.mp
    (firstCoverNormalizationPoint_decomposition_isCompact j Ω π x)

/-- The value set of literal full-domain geometric sections in the actual
topological abelianization of the original entire first quotient. -/
def geometricAbelianizedFrobeniusValues [Fintype k] : Set (TopologicalAbelianization P₁) :=
  {b | ∃ s : ArithmeticSection π₁ (⊤ : OpenSubgroup Gal(κ/k)),
    s.IsGeometric j Ω (arithmeticFirstMk (π).toMonoidHom.ker) ∧
      χ (s.hom ⟨Fr, by trivial⟩) = b}

/-- One actual absolute-normalization lift of each original rational point. -/
def rationalNormalizationLift (P : RC) : (U.genericExtensionMorphism Ω ≫ j).normalization :=
  Classical.choose (openGenericNormalization_fromNormalization_surjective
    j Ω (P.val (IsLocalRing.closedPoint k)))

omit [Finite k] [IsNormalIntegral C] [IsNormalIntegral U]
  [IsProper c] [IsSepClosure U.functionField Ω] [IsSepClosed Ω] in
/-- The selected normalization point has the specified original rational center. -/
theorem rationalNormalizationLift_base (P : RC) :
    (U.genericExtensionMorphism Ω ≫ j).fromNormalization
      (rationalNormalizationLift k Ω c j P) = P.val (IsLocalRing.closedPoint k) :=
  Classical.choose_spec (openGenericNormalization_fromNormalization_surjective
    j Ω (P.val (IsLocalRing.closedPoint k)))

/-- The actual first-cover point represented by the selected original lift. -/
def rationalFirstCoverPoint (P : RC) : FirstCoverNormalizationPoint j Ω π :=
  firstCoverNormalizationPointMk j Ω π (rationalNormalizationLift k Ω c j P)

omit [IsAlgClosed κ] [Finite k] [IsNormalIntegral C] [IsNormalIntegral U]
  [IsProper c] in
theorem rationalFirstCoverPoint_base (P : RC) :
    firstCoverNormalizationBase j Ω π (rationalFirstCoverPoint k κ Ω c j P) =
      P.val (IsLocalRing.closedPoint k) := rationalNormalizationLift_base k Ω c j P

omit [IsAlgClosed κ] [Finite k] [IsNormalIntegral C] [IsNormalIntegral U] in
theorem rationalFirstCoverPoint_closed (P : RC) :
    IsClosed ({firstCoverNormalizationBase j Ω π (rationalFirstCoverPoint k κ Ω c j P)} :
      Set C) := by
  rw [rationalFirstCoverPoint_base]
  exact rationalPoint_center_isClosed k c P

omit [IsProper c] in
/-- The full original arithmetic image at the selected rational lift. -/
theorem rationalFirstCoverPoint_arithmetic_lifts (P : RC) :
    ∀ γ : Gal(κ/k), ∃ d : D (rationalFirstCoverPoint k κ Ω c j P), π₁ d.val = γ := by
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  exact firstCoverNormalizationPoint_exists_arithmetic_lift_of_rational
    k κ Ω c j P.val P.property (rationalNormalizationLift k Ω c j P)
    (rationalNormalizationLift_base k Ω c j P)

/-- A Frobenius lift in the selected actual decomposition subgroup. -/
def rationalFirstCoverFrobenius [Fintype k] (P : RC) : D (rationalFirstCoverPoint k κ Ω c j P) :=
  Classical.choose (rationalFirstCoverPoint_arithmetic_lifts k κ Ω c j P Fr)

omit [IsProper c] in
theorem rationalFirstCoverFrobenius_arithmetic [Fintype k] (P : RC) :
    π₁ (rationalFirstCoverFrobenius k κ Ω c j P).val = Fr :=
  Classical.choose_spec (rationalFirstCoverPoint_arithmetic_lifts k κ Ω c j P Fr)

/-- The whole inertia intersection at the selected rational first-cover
point. Its equality with the full original stalk inertia is proved below. -/
def rationalFirstCoverInertia (P : RC) : Subgroup P₁ :=
  D (rationalFirstCoverPoint k κ Ω c j P) ⊓ (π₁).toMonoidHom.ker

/-- The original inertia direction in the actual abelianized first quotient. -/
def rationalFirstCoverAbelianInertia (P : RC) : Subgroup (TopologicalAbelianization P₁) :=
  (rationalFirstCoverInertia k κ Ω c j P).map χ

/-- The selected arithmetic Frobenius value in that same abelianization. -/
def rationalFirstCoverAbelianFrobenius [Fintype k] (P : RC) : TopologicalAbelianization P₁ :=
  χ (rationalFirstCoverFrobenius k κ Ω c j P).val

omit [IsProper c] in
/-- The direction above is the image of full inertia at one prime of the
same literal rational stalk, through the original generic first map. -/
theorem rationalFirstCoverInertia_eq_native_stalk (P : RC) :
    let v := P.val (IsLocalRing.closedPoint k)
    let A := C.presheaf.stalk v
    let : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) v
    let : IsFractionRing A U.functionField :=
      genericFieldSourceStalk_isFractionRing (U.fromSpecStalk (genericPoint U) ≫ j) v
    let : Algebra A Ω := ((algebraMap U.functionField Ω).comp
      (algebraMap A U.functionField)).toAlgebra
    let : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let q := (arithmeticFirstMk (π).toMonoidHom.ker).comp
      (fieldSourceAbsoluteGaloisHom U.functionField Ω (U.fromSpecStalk (genericPoint U)))
    ∃ Q : Ideal (normalizationCommAlgCat A Ω), Q.IsMaximal ∧
      rationalFirstCoverInertia k κ Ω c j P =
        (Q.inertia Gal(Ω/U.functionField)).map q.toMonoidHom := by
  intro v A instAF fraction instAΩ tower q
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  obtain ⟨Q, hQ, -, hI, -⟩ := exists_rationalFirstCover_stalkPrime_arithmetic_data
    k κ Ω c j P.val P.property (rationalNormalizationLift k Ω c j P)
    (rationalNormalizationLift_base k Ω c j P)
  exact ⟨Q, hQ, hI⟩

omit [IsProper c] in
/-- All original section values at the selected rational point form exactly
its full native inertia coset in the actual topological abelianization. -/
theorem rationalFirstCover_abelianizedFrobeniusValues_eq_coset [Fintype k] (P : RC) :
    abelianizedFrobeniusValues k κ π₁ (D (rationalFirstCoverPoint k κ Ω c j P)) =
      CuspCosetGeometry.coset (rationalFirstCoverAbelianFrobenius k κ Ω c j P)
        (rationalFirstCoverAbelianInertia k κ Ω c j P) :=
  abelianizedFrobeniusValues_eq_coset k κ π₁
    (D (rationalFirstCoverPoint k κ Ω c j P))
    (rationalFirstCoverFrobenius k κ Ω c j P).val
    (rationalFirstCoverFrobenius k κ Ω c j P).property
    (rationalFirstCoverFrobenius_arithmetic k κ Ω c j P)

omit [IsNormalIntegral C] [IsProper c] in
private theorem abelianizedFrobeniusValues_subset_of_geometric_smul [Fintype k]
    (x y : FirstCoverNormalizationPoint j Ω π) (a : (π₁).toMonoidHom.ker)
    (ha : (a : P₁) • x = y) :
    abelianizedFrobeniusValues k κ π₁ (D x) ⊆
      abelianizedFrobeniusValues k κ π₁ (D y) := by
  rintro b ⟨d, hd, rfl⟩
  obtain ⟨hdD, hdπ⟩ := (mem_frobeniusValues_iff k κ π₁ (D x) d).mp hd
  refine ⟨a.val * d * a.val⁻¹, (mem_frobeniusValues_iff k κ π₁ (D y) _).mpr
    ⟨?_, ?_⟩, ?_⟩
  · rw [← ha, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact ⟨d, hdD, rfl⟩
  · have haπ : π₁ a.val = 1 := a.property
    rw [map_mul, map_mul, map_inv, haπ, one_mul, inv_one, mul_one]
    exact hdπ
  · rw [map_mul, map_mul, map_inv, mul_comm (χ a.val) (χ d), mul_assoc,
      mul_inv_cancel, mul_one]

omit [IsProper c] in
/-- Different actual lifts of the same rational point give the same
abelianized section-value set, by actual geometric-kernel conjugation. -/
theorem firstCover_abelianizedFrobeniusValues_eq_over_rationalPoint [Fintype k]
    (P : RC) (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : firstCoverNormalizationBase j Ω π x = P.val (IsLocalRing.closedPoint k))
    (hy : firstCoverNormalizationBase j Ω π y = P.val (IsLocalRing.closedPoint k)) :
    abelianizedFrobeniusValues k κ π₁ (D x) =
      abelianizedFrobeniusValues k κ π₁ (D y) := by
  obtain ⟨a, ha⟩ := firstCoverRationalPoint_exists_geometric_smul k κ Ω c j P x y hx hy
  obtain ⟨b, hb⟩ := firstCoverRationalPoint_exists_geometric_smul k κ Ω c j P y x hy hx
  exact Set.Subset.antisymm
    (abelianizedFrobeniusValues_subset_of_geometric_smul k κ Ω c j x y a ha)
    (abelianizedFrobeniusValues_subset_of_geometric_smul k κ Ω c j y x b hb)

omit [Finite k] [IsAlgClosed κ] [IsIntegral C] [IsNormalIntegral C]
  [IsProper c] in
private theorem abelianInertia_le_of_geometric_smul
    (x y : FirstCoverNormalizationPoint j Ω π) (a : (π₁).toMonoidHom.ker)
    (ha : (a : P₁) • x = y) :
    ((D x) ⊓ (π₁).toMonoidHom.ker).map χ ≤ ((D y) ⊓ (π₁).toMonoidHom.ker).map χ := by
  rintro b ⟨d, hd, rfl⟩
  refine ⟨a.val * d * a.val⁻¹, ⟨?_, ?_⟩, ?_⟩
  · rw [← ha, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact ⟨d, hd.1, rfl⟩
  · change π₁ (a.val * d * a.val⁻¹) = 1
    have haπ : π₁ a.val = 1 := a.property
    have hdπ : π₁ d = 1 := hd.2
    simp only [map_mul, map_inv, haπ, hdπ, inv_one, one_mul]
  · rw [map_mul, map_mul, map_inv, mul_comm (χ a.val) (χ d), mul_assoc,
      mul_inv_cancel, mul_one]

omit [Finite k] [IsProper c] in
/-- The full abelianized inertia direction is also independent of the
actual normalization lift over the same rational point. -/
theorem firstCover_abelianInertia_eq_over_rationalPoint
    (P : RC) (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : firstCoverNormalizationBase j Ω π x = P.val (IsLocalRing.closedPoint k))
    (hy : firstCoverNormalizationBase j Ω π y = P.val (IsLocalRing.closedPoint k)) :
    ((D x) ⊓ (π₁).toMonoidHom.ker).map χ = ((D y) ⊓ (π₁).toMonoidHom.ker).map χ := by
  obtain ⟨a, ha⟩ := firstCoverRationalPoint_exists_geometric_smul k κ Ω c j P x y hx hy
  obtain ⟨b, hb⟩ := firstCoverRationalPoint_exists_geometric_smul k κ Ω c j P y x hy hx
  exact le_antisymm
    (abelianInertia_le_of_geometric_smul k κ Ω c j x y a ha)
    (abelianInertia_le_of_geometric_smul k κ Ω c j y x b hb)

/-- The full-domain geometric value set is the union over the actual
rational points, with one selected original normalization lift per point. -/
theorem geometricAbelianizedFrobeniusValues_eq_rationalPoint_cosets [Fintype k] :
    geometricAbelianizedFrobeniusValues k κ Ω c j =
      ⋃ P : RC, CuspCosetGeometry.coset
        (rationalFirstCoverAbelianFrobenius k κ Ω c j P)
        (rationalFirstCoverAbelianInertia k κ Ω c j P) := by
  apply Set.ext
  intro b
  constructor
  · rintro ⟨s, hs, hsb⟩
    obtain ⟨x, hx, hsD⟩ :=
      (s.isGeometric_iff_exists_firstCoverNormalizationPoint j Ω π).mp hs
    have hlifts : ∀ γ : Gal(κ/k), ∃ d : D x, π₁ d.val = γ := by
      intro γ
      exact ⟨⟨s.hom ⟨γ, by trivial⟩, hsD ⟨⟨γ, by trivial⟩, rfl⟩⟩,
        s.over ⟨γ, by trivial⟩⟩
    obtain ⟨P, hP⟩ := exists_rationalPoint_of_firstCover_arithmetic_lifts
      k κ Ω c j x hx hlifts
    have hb : b ∈ abelianizedFrobeniusValues k κ π₁ (D x) :=
      ⟨s.hom ⟨Fr, by trivial⟩, ⟨s, hsD, rfl⟩, hsb⟩
    rw [firstCover_abelianizedFrobeniusValues_eq_over_rationalPoint k κ Ω c j P x
      (rationalFirstCoverPoint k κ Ω c j P) hP.symm
      (rationalFirstCoverPoint_base k κ Ω c j P),
      rationalFirstCover_abelianizedFrobeniusValues_eq_coset] at hb
    exact Set.mem_iUnion.mpr ⟨P, hb⟩
  · intro hb
    obtain ⟨P, hP⟩ := Set.mem_iUnion.mp hb
    rw [← rationalFirstCover_abelianizedFrobeniusValues_eq_coset] at hP
    obtain ⟨d, ⟨s, hsD, hsd⟩, hdb⟩ := hP
    refine ⟨s, ?_, (congrArg χ hsd).trans hdb⟩
    exact (s.isGeometric_iff_exists_firstCoverNormalizationPoint j Ω π).mpr
      ⟨rationalFirstCoverPoint k κ Ω c j P,
        rationalFirstCoverPoint_closed k κ Ω c j P, hsD⟩

/-- Actual rational boundary points, retaining their original morphisms. -/
abbrev RationalBoundaryPointOfOpen :=
  {P : RC // P.val (IsLocalRing.closedPoint k) ∉ Set.range j}

/-- Actual rational interior points, retaining their original morphisms. -/
abbrev RationalInteriorPointOfOpen :=
  {P : RC // P.val (IsLocalRing.closedPoint k) ∈ Set.range j}

/-- The selected abelianized values of the actual rational interior points. -/
def interiorAbelianizedFrobeniusValues [Fintype k] : Set (TopologicalAbelianization P₁) :=
  Set.range (fun P : RationalInteriorPointOfOpen k c j =>
    rationalFirstCoverAbelianFrobenius k κ Ω c j P.val)

omit [IsIntegral C] [IsNormalIntegral C] [IsIntegral U]
  [IsNormalIntegral U] [IsOpenImmersion j] in
theorem rationalBoundaryPointOfOpen_finite : Finite (RationalBoundaryPointOfOpen k c j) := by
  have : Finite RC :=
    Stacks.EtaleCohomology.finite_rationalPoints c
  infer_instance

theorem interiorAbelianizedFrobeniusValues_finite [Fintype k] :
    (interiorAbelianizedFrobeniusValues k κ Ω c j).Finite := by
  have : Finite RC :=
    Stacks.EtaleCohomology.finite_rationalPoints c
  exact Set.finite_range _

/-- At an actual interior rational point, the whole original inertia
direction vanishes, so its Frobenius coset is a singleton. -/
theorem rationalInteriorPoint_frobeniusCoset_eq_singleton [Fintype k]
    (P : RationalInteriorPointOfOpen k c j) :
    CuspCosetGeometry.coset (rationalFirstCoverAbelianFrobenius k κ Ω c j P.val)
        (rationalFirstCoverAbelianInertia k κ Ω c j P.val) =
      {rationalFirstCoverAbelianFrobenius k κ Ω c j P.val} := by
  have hcap := firstCoverInteriorPoint_decomposition_inf_ker_eq_bot k κ Ω c j
    (rationalFirstCoverPoint k κ Ω c j P.val)
    (rationalFirstCoverPoint_closed k κ Ω c j P.val)
    ((rationalFirstCoverPoint_base k κ Ω c j P.val).symm ▸ P.property)
  have hI : rationalFirstCoverAbelianInertia k κ Ω c j P.val = ⊥ := by
    change (rationalFirstCoverInertia k κ Ω c j P.val).map χ = ⊥
    rw [show rationalFirstCoverInertia k κ Ω c j P.val = ⊥ from hcap, Subgroup.map_bot]
  rw [hI]
  apply Set.ext
  intro b
  change _⁻¹ * b = 1 ↔ b = _
  constructor
  · intro h
    exact (inv_mul_eq_one.mp h).symm
  · intro h
    rw [h, inv_mul_cancel]

/-- The native finite coset presentation: full geometric section values are
exactly finitely many actual interior values together with the full inertia
cosets of the actual rational boundary points. -/
theorem geometricAbelianizedFrobeniusValues_finite_coset_presentation [Fintype k] :
    geometricAbelianizedFrobeniusValues k κ Ω c j =
      interiorAbelianizedFrobeniusValues k κ Ω c j ∪
        ⋃ P : RationalBoundaryPointOfOpen k c j,
          CuspCosetGeometry.coset (rationalFirstCoverAbelianFrobenius k κ Ω c j P.val)
            (rationalFirstCoverAbelianInertia k κ Ω c j P.val) := by
  classical
  rw [geometricAbelianizedFrobeniusValues_eq_rationalPoint_cosets]
  apply Set.ext
  intro b
  constructor
  · intro hb
    obtain ⟨P, hP⟩ := Set.mem_iUnion.mp hb
    by_cases hin : P.val (IsLocalRing.closedPoint k) ∈ Set.range j
    · left
      refine ⟨⟨P, hin⟩, ?_⟩
      have hsingleton := rationalInteriorPoint_frobeniusCoset_eq_singleton
        k κ Ω c j ⟨P, hin⟩
      rw [hsingleton] at hP
      exact (Set.mem_singleton_iff.mp hP).symm
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨P, hin⟩, hP⟩)
  · rintro (⟨P, rfl⟩ | hb)
    · exact Set.mem_iUnion.mpr ⟨P.val, CuspCosetGeometry.center_mem_coset _ _⟩
    · obtain ⟨P, hP⟩ := Set.mem_iUnion.mp hb
      exact Set.mem_iUnion.mpr ⟨P.val, hP⟩

end AnabelianGeometry.FiniteField
