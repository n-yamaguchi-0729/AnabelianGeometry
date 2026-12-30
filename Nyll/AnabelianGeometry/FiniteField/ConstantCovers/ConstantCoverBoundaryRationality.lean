/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationRationality
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointArithmeticImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointOrbits
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# One actual finite constant field for every boundary point

The complement of the original nonempty open in the proper smooth curve
is finite. Choose an actual normalization lift of each of these finitely
many points and intersect their open arithmetic decomposition images.
Transitivity over a fixed original center and commutativity of the original
constant Galois group show that this one subgroup is contained in the
arithmetic image at every boundary lift.

Every finite constant field whose fixing subgroup is contained in this
subgroup therefore makes every point of its actual boundary rational.
The proof uses the original normalization isomorphism and the literal
pullback open, so it includes all points over nonrational original points.
The property persists under smaller open subgroups, allowing several
curves to use the same finite constant field.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open TopologicalSpace

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

private theorem boundaryPoint_isClosed
    (k : Type u) [Field k] {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j] (x : C) (hx : x ∉ Set.range j) :
    IsClosed ({x} : Set C) := by
  have hη : genericPoint C ∈ Set.range j :=
    ((genericPoint_spec C).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
      ⟨j (Classical.choice (inferInstance : Nonempty U)),
        Set.mem_univ _, Set.mem_range_self _⟩
  exact AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x
    (fun h => hx (h.symm ▸ hη))

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) (j : U ⟶ C) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

omit [IsSepClosed κ] [IsAlgClosed κ] in
private theorem arithmeticImage_eq_of_firstCover_base_eq
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hbase : firstCoverNormalizationBase j Ω π x = firstCoverNormalizationBase j Ω π y) :
    (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x).map
        (arithmeticFirstProjection π).toMonoidHom =
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) y).map
        (arithmeticFirstProjection π).toMonoidHom := by
  obtain ⟨γ, hγ⟩ := firstCoverNormalizationPoint_exists_smul_of_base_eq j Ω π x y hbase
  have hproj : (arithmeticFirstProjection π).toMonoidHom.comp
      (MulAut.conj γ).toMonoidHom = (arithmeticFirstProjection π).toMonoidHom := by
    apply MonoidHom.ext
    intro d
    change arithmeticFirstProjection π (γ * d * γ⁻¹) = arithmeticFirstProjection π d
    rw [map_mul, map_mul, map_inv]
    exact GaloisCohomology.galois_conjugation_eq_of_finite_base k κ _ _
  rw [← hγ, MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, hproj]

variable [IsProper c] [SmoothOfRelativeDimension 1 c]

omit [IsSepClosed κ] in
/-- A single actual open constant subgroup lies in every original boundary
decomposition image. Finiteness of the boundary and openness of each image
are proved from the original curve and its actual finite residue fields. -/
theorem exists_openConstantSubgroup_le_boundary_arithmetic_images :
    ∃ H : OpenSubgroup Gal(κ/k),
      ∀ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
        (U.genericExtensionMorphism Ω ≫ j).fromNormalization z ∉ Set.range j →
        H.toSubgroup ≤
          (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
            (firstCoverNormalizationPointMk j Ω π z)).map
              (arithmeticFirstProjection π).toMonoidHom := by
  classical
  let V : C.Opens := ⟨Set.range j, j.isOpenEmbedding.isOpen_range⟩
  have hV : (V : Set C).Nonempty :=
    ⟨j (Classical.choice (inferInstance : Nonempty U)), Set.mem_range_self _⟩
  have hfinite : ((Set.range j)ᶜ : Set C).Finite :=
    AlgebraicCurve.finite_compl_of_isOpen c V hV
  let B := {x : C // x ∉ Set.range j}
  let : Fintype B := hfinite.fintype
  choose z hz using fun x : B =>
    openGenericNormalization_fromNormalization_surjective j Ω x.val
  let D : B → Subgroup Gal(κ/k) := fun x =>
    (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π (z x))).map
        (arithmeticFirstProjection π).toMonoidHom
  have hD : ∀ x : B, IsOpen (D x : Set Gal(κ/k)) := by
    intro x
    apply firstCoverNormalizationPoint_arithmeticImage_isOpen k κ Ω c j (z x)
    rw [hz x]
    exact boundaryPoint_isClosed k c j x.val x.property
  have hcarrier : (((⨅ x : B, D x) : Subgroup Gal(κ/k)) : Set Gal(κ/k)) =
      ⋂ x : B, (D x : Set Gal(κ/k)) := by
    exact Subgroup.coe_iInf (S := D)
  have hopen : IsOpen (((⨅ x : B, D x) : Subgroup Gal(κ/k)) : Set Gal(κ/k)) := by
    rw [hcarrier]
    exact isOpen_iInter_of_finite hD
  refine ⟨⟨⨅ x : B, D x, hopen⟩, ?_⟩
  intro w hw
  let x : B := ⟨(U.genericExtensionMorphism Ω ≫ j).fromNormalization w, hw⟩
  have he : D x =
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π w)).map
          (arithmeticFirstProjection π).toMonoidHom :=
    arithmeticImage_eq_of_firstCover_base_eq k κ Ω c j
      (firstCoverNormalizationPointMk j Ω π (z x))
      (firstCoverNormalizationPointMk j Ω π w) (hz x)
  rw [← he]
  exact iInf_le D x

variable [GeometricallyConnected c] [GeometricallyConnected (j ≫ c)]

include Ω in
/-- There is one open arithmetic subgroup such that every actual finite
constant field below it rationalizes the whole actual boundary. Quantifying
over all such fields permits one common field for several original curves. -/
theorem exists_openConstantSubgroup_boundaryRational :
    ∃ H : OpenSubgroup Gal(κ/k),
      ∀ (E : IntermediateField k κ) (hfin : FiniteDimensional k E),
        let : FiniteDimensional k E := hfin
        let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
          constantField_specMap_isFiniteEtale k E
        E.fixingSubgroup ≤ H.toSubgroup →
        ∀ x : constantBaseChangeCompactification k E c,
          x ∉ Set.range (constantBaseChangeOpen k E c j) →
          ∃ P : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of E)))
              (constantBaseChangeCompactificationStructure k E c),
            P.val (IsLocalRing.closedPoint E) = x := by
  obtain ⟨H, hH⟩ := exists_openConstantSubgroup_le_boundary_arithmetic_images k κ Ω c j
  refine ⟨H, ?_⟩
  intro E hfin instFinite instEtale hEH x hx
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let G : OpenSubgroup Gal(κ/k) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  let a : G ≃ₜ* Gal(κ/E) := KummerTheory.fixingSubgroupContinuousEquiv E
  have ha : ∀ (σ : G) (t : κ), a σ t = (σ : Gal(κ/k)) t := fun _ _ => rfl
  let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let : Algebra W.left.functionField Ω := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  let jE := constantBaseChangeOpen k E c j
  let f := U.genericExtensionMorphism Ω ≫ j
  let p := W.left.genericExtensionMorphism Ω ≫ jE
  let b := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have hfactor : p ≫ b = f := by
    change (W.left.genericExtensionMorphism Ω ≫ jE) ≫ b = _
    rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp]
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E
  obtain ⟨zE, hzE⟩ := openGenericNormalization_fromNormalization_surjective jE Ω x
  let z := eN.inv zE
  have hez : eN.hom z = zE :=
    congrArg (fun m : p.normalization ⟶ p.normalization => m zE) eN.inv_hom_id
  have hbase : b (p.fromNormalization (eN.hom z)) = f.fromNormalization z :=
    congrArg (fun m => m z) (finiteTargetNormalizationIso_hom_fromNormalization f p b hfactor)
  have hbaseE : f.fromNormalization z = b x :=
    hbase.symm.trans (congrArg b ((congrArg p.fromNormalization hez).trans hzE))
  have hz : f.fromNormalization z ∉ Set.range j := by
    intro h
    apply hx
    rw [range_constantBaseChangeOpen]
    exact (congrArg (fun y : C => y ∈ Set.range j) hbaseE).mp h
  have hclosed : IsClosed ({f.fromNormalization z} : Set C) :=
    boundaryPoint_isClosed k c j (f.fromNormalization z) hz
  obtain ⟨P, hP⟩ := exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    k κ Ω c j E G rfl a ha z hclosed (hEH.trans (hH z hz))
  exact ⟨P, hP.trans ((congrArg p.fromNormalization hez).trans hzE)⟩

include Ω in
/-- An actual finite constant extension inside the prescribed closure makes
every boundary point rational and may simultaneously refine any specified
open arithmetic subgroup. No rationality data or finite residue comparison
is an input. -/
theorem exists_finiteConstantField_boundaryRational_below
    (H₀ : OpenSubgroup Gal(κ/k)) :
    ∃ (E : IntermediateField k κ) (hfin : FiniteDimensional k E),
      let : FiniteDimensional k E := hfin
      let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
        constantField_specMap_isFiniteEtale k E
      E.fixingSubgroup ≤ H₀.toSubgroup ∧
        ∀ x : constantBaseChangeCompactification k E c,
          x ∉ Set.range (constantBaseChangeOpen k E c j) →
          ∃ P : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of E)))
              (constantBaseChangeCompactificationStructure k E c),
            P.val (IsLocalRing.closedPoint E) = x := by
  obtain ⟨H, hH⟩ := exists_openConstantSubgroup_boundaryRational k κ Ω c j
  obtain ⟨E, hfin, hfix, -, -⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply (H₀ ⊓ H)
  refine ⟨E, hfin, ?_⟩
  intro instFinite instEtale
  have hE₀ : E.fixingSubgroup ≤ H₀.toSubgroup := by
    rw [hfix]
    exact inf_le_left
  have hEH : E.fixingSubgroup ≤ H.toSubgroup := by
    rw [hfix]
    exact inf_le_right
  exact ⟨hE₀, hH E hfin hEH⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
