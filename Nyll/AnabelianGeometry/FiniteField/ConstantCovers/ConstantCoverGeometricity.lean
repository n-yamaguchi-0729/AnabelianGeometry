/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Normalization.IntegralTarget
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldGeometricCriterion
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.EtaleFundamentalGroups.Inertia.PointedCoverStabilizerPreimage
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisNaturality
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Original normalization points across finite constant covers

The absolute normalizations before and after a finite constant extension are
compared through their original common generic source. The comparison retains
the base maps, closed base points, and the action of every source automorphism
that fixes the covering generic point.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

section FiniteTarget

variable {A Y X : Scheme.{u}}
  (f : A ⟶ X) (p : A ⟶ Y) (a : Y ⟶ X) [IsFinite a]
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact p] [QuasiSeparated p]
  (h : p ≫ a = f)

/-- The original common source identifies the two actual relative
normalizations across a finite intermediate target. -/
def finiteTargetNormalizationIso : f.normalization ≅ p.normalization :=
  have : QuasiSeparated (p ≫ a) := h.symm ▸ (inferInstance : QuasiSeparated f)
  (Scheme.Hom.normalizationSourceIso f (p ≫ a) (Iso.refl A)
    ((Category.id_comp (p ≫ a)).trans h)).trans
      (Scheme.Hom.normalizationIntegralTargetIso p a)

@[reassoc]
theorem toNormalization_finiteTargetNormalizationIso_hom :
    f.toNormalization ≫ (finiteTargetNormalizationIso f p a h).hom =
      p.toNormalization := by
  rw [finiteTargetNormalizationIso, Iso.trans_hom, ← Category.assoc,
    Scheme.Hom.toNormalization_normalizationSourceIso_hom,
    Iso.refl_hom, Category.id_comp,
    Scheme.Hom.toNormalization_normalizationIntegralTargetIso_hom]

@[reassoc]
theorem finiteTargetNormalizationIso_hom_fromNormalization :
    (finiteTargetNormalizationIso f p a h).hom ≫ p.fromNormalization ≫ a =
      f.fromNormalization := by
  rw [finiteTargetNormalizationIso, Iso.trans_hom, Category.assoc,
    Scheme.Hom.normalizationIntegralTargetIso_hom_fromNormalization,
    Scheme.Hom.normalizationSourceIso_hom_fromNormalization]

/-- The comparison commutes with the literal source endomorphism. -/
theorem finiteTargetNormalizationIso_hom_sourceMap
    (σ : A ⟶ A) (hp : σ ≫ p = p) :
    Scheme.Hom.normalizationSourceMap f f σ
        (by rw [← h, ← Category.assoc, hp]) ≫
          (finiteTargetNormalizationIso f p a h).hom =
      (finiteTargetNormalizationIso f p a h).hom ≫
        Scheme.Hom.normalizationSourceMap p p σ hp := by
  apply Scheme.Hom.normalization.hom_ext f _ _ (p.fromNormalization ≫ a)
  · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationSourceMap,
      Category.assoc, toNormalization_finiteTargetNormalizationIso_hom,
      ← Category.assoc, toNormalization_finiteTargetNormalizationIso_hom,
      Scheme.Hom.toNormalization_normalizationSourceMap]
  · rw [Category.assoc, finiteTargetNormalizationIso_hom_fromNormalization,
      Scheme.Hom.normalizationSourceMap_fromNormalization]
  · rw [Category.assoc, ← Category.assoc (Scheme.Hom.normalizationSourceMap p p σ hp),
      Scheme.Hom.normalizationSourceMap_fromNormalization,
      finiteTargetNormalizationIso_hom_fromNormalization]

/-- Fixedness of an actual normalization point is preserved by the comparison. -/
theorem finiteTargetNormalizationIso_fixed_iff
    (σ : A ⟶ A) (hp : σ ≫ p = p) (z : f.normalization) :
    Scheme.Hom.normalizationSourceMap f f σ
        (by rw [← h, ← Category.assoc, hp]) z = z ↔
      Scheme.Hom.normalizationSourceMap p p σ hp
          ((finiteTargetNormalizationIso f p a h).hom z) =
        (finiteTargetNormalizationIso f p a h).hom z := by
  have he := congrArg (fun m => m z)
    (finiteTargetNormalizationIso_hom_sourceMap f p a h σ hp)
  constructor
  · intro hz
    exact he.symm.trans (congrArg (finiteTargetNormalizationIso f p a h).hom hz)
  · intro hz
    apply (finiteTargetNormalizationIso f p a h).hom.isOpenEmbedding.injective
    exact he.trans hz

private theorem isClosed_singleton_finite_iff {Y X : Scheme.{u}}
    (a : Y ⟶ X) [IsFinite a] (y : Y) :
    IsClosed ({y} : Set Y) ↔ IsClosed ({a y} : Set X) := by
  constructor
  · intro hy
    simpa only [Set.image_singleton] using a.isClosedMap {y} hy
  · intro hx
    have : DiscreteTopology (a ⁻¹' {a y}) :=
      (a.isDiscrete_preimage_singleton (a y)).to_subtype
    have hf : IsClosed (a ⁻¹' {a y}) := hx.preimage a.continuous
    have hc := hf.isClosedMap_subtypeVal
      ({⟨y, rfl⟩} : Set (a ⁻¹' {a y})) (isClosed_discrete _)
    simpa only [Set.image_singleton] using hc

/-- In particular, closedness of the base point is retained in both directions;
the generic point cannot become a geometric witness after constant extension. -/
theorem finiteTargetNormalizationIso_closed_base_iff (z : f.normalization) :
    IsClosed ({f.fromNormalization z} : Set X) ↔
      IsClosed ({p.fromNormalization ((finiteTargetNormalizationIso f p a h).hom z)} : Set Y) := by
  have he := congrArg (fun m => m z)
    (finiteTargetNormalizationIso_hom_fromNormalization f p a h)
  exact he ▸ (isClosed_singleton_finite_iff a
    (p.fromNormalization ((finiteTargetNormalizationIso f p a h).hom z))).symm

end FiniteTarget

section ConstantCover

attribute [local instance] isIntegral_left_of_isConnected_finiteEtale

private theorem exists_genericGalois_lift_of_fixed_point
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W)
    (g : Over.mk (U.genericExtensionMorphism Ω) ⟶ W.toComma)
    (hg : fiberObjEquivHom (U.genericExtensionMorphism Ω) W w = g)
    (σ : Gal(Ω/U.functionField))
    (hσ : absoluteGenericGaloisToFundamentalGroup U Ω σ ∈
      MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w) :
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let β := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra W.left.functionField Ω := β.toRingHom.toAlgebra
    let : IsScalarTower U.functionField W.left.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm
    ∃ τ : Gal(Ω/W.left.functionField), τ.restrictScalars U.functionField = σ := by
  subst g
  intro instFL β instLΩ towerFLΩ
  have hrange := Inertia.pointedCoverStabilizer_comap_absoluteGenericGalois Ω W w
  exact Eq.mp (congrArg (fun H : Subgroup Gal(Ω/U.functionField) => σ ∈ H) hrange) hσ

variable (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme.{u}}
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k))
  (j : U ⟶ X) [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]

/-- The generic extension has quasi-compact composite since its source is Noetherian. -/
local instance genericCompositeQuasiCompact
    {V Z : Scheme.{u}} [IsIntegral V] {L : Type u} [Field L] [Algebra V.functionField L]
    (i : V ⟶ Z) : QuasiCompact (V.genericExtensionMorphism L ≫ i) :=
  quasiCompact_of_noetherianSpace_source _

/-- The generic extension has quasi-separated composite since its source is affine. -/
local instance genericCompositeQuasiSeparated
    {V Z : Scheme.{u}} [IsIntegral V] {L : Type u} [Field L] [Algebra V.functionField L]
    (i : V ⟶ Z) : QuasiSeparated (V.genericExtensionMorphism L ≫ i) :=
  QuasiSeparated.of_quasiSeparatedSpace _

/-- The selected generic point of the actual constant cover identifies the
absolute normalizations over the original and the base-changed model. -/
def constantCoverAbsoluteNormalizationIso :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    (U.genericExtensionMorphism Ω ≫ j).normalization ≅
      ((((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω) ≫
        constantBaseChangeOpen k E c j).normalization := by
  intro instLΩ
  let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  let p := W.left.genericExtensionMorphism Ω ≫ constantBaseChangeOpen k E c j
  let a := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have h : p ≫ a = U.genericExtensionMorphism Ω ≫ j := by
    change (W.left.genericExtensionMorphism Ω ≫ constantBaseChangeOpen k E c j) ≫ a = _
    rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp]
  exact finiteTargetNormalizationIso (U.genericExtensionMorphism Ω ≫ j) p a h

omit [IsSepClosure k κ] [IsSepClosure U.functionField Ω] in
/-- The actual constant-cover normalization comparison retains the
original map from the common source field. -/
@[reassoc]
theorem toNormalization_constantCoverAbsoluteNormalizationIso :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    (U.genericExtensionMorphism Ω ≫ j).toNormalization ≫
        (constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom =
      (((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω ≫
        constantBaseChangeOpen k E c j).toNormalization := by
  intro algLΩ
  exact toNormalization_finiteTargetNormalizationIso_hom
    (U.genericExtensionMorphism Ω ≫ j)
    (((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω ≫
      constantBaseChangeOpen k E c j)
    ((pullback c).obj (originalConstantFieldCover k E)).hom
    (by rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp])

omit [IsSepClosure k κ] [IsSepClosure U.functionField Ω] in
/-- The actual constant-cover normalization comparison retains the
original projection to the compactified curve. -/
@[reassoc]
theorem constantCoverAbsoluteNormalizationIso_base :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    (constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom ≫
        (((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω ≫
          constantBaseChangeOpen k E c j).fromNormalization ≫
            ((pullback c).obj (originalConstantFieldCover k E)).hom =
      (U.genericExtensionMorphism Ω ≫ j).fromNormalization := by
  intro algLΩ
  exact finiteTargetNormalizationIso_hom_fromNormalization
    (U.genericExtensionMorphism Ω ≫ j)
    (((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω ≫
      constantBaseChangeOpen k E c j)
    ((pullback c).obj (originalConstantFieldCover k E)).hom
    (by rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp])

omit [IsSepClosure k κ] in
/-- An original generic automorphism fixing the selected actual constant-cover
point is the restriction of an automorphism over that cover's own function field. -/
theorem constantCover_exists_genericGalois_lift
    (σ : Gal(Ω/U.functionField)) :
    let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
    let w : (fiber (U.genericExtensionMorphism Ω)).obj W :=
      arithmeticConstantFieldFiberPoint k E κ (j ≫ c) (U.genericExtensionMorphism Ω)
    absoluteGenericGaloisToFundamentalGroup U Ω σ ∈
      MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w →
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    ∃ τ : Gal(Ω/W.left.functionField), τ.restrictScalars U.functionField = σ := by
  intro W w hσ instFL instLΩ towerFLΩ
  let g : Over.mk (U.genericExtensionMorphism Ω) ⟶ W.toComma :=
    Over.homMk (arithmeticConstantFieldLift k E κ (j ≫ c) (U.genericExtensionMorphism Ω))
      (arithmeticConstantFieldLift_comp k E κ (j ≫ c) (U.genericExtensionMorphism Ω))
  have hg : fiberObjEquivHom (U.genericExtensionMorphism Ω) W w = g :=
    (congrArg (fiberObjEquivHom (U.genericExtensionMorphism Ω) W)
      (arithmeticConstantFieldLift_fiberPoint k E κ (j ≫ c)
        (U.genericExtensionMorphism Ω))).symm.trans (Equiv.apply_symm_apply _ _)
  exact exists_genericGalois_lift_of_fixed_point Ω W w g hg σ hσ

/-- An original generic automorphism with arithmetic label in the selected
constant fixing subgroup is literally an automorphism over the original
constant cover's own function field. -/
theorem constantCover_genericGalois_lift_of_arithmetic_mem
    (σ : Gal(Ω/U.functionField))
    (hσ : arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
      (absoluteGenericGaloisToFundamentalGroup U Ω σ) ∈ E.fixingSubgroup) :
    let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    ∃ τ : Gal(Ω/W.left.functionField), τ.restrictScalars U.functionField = σ := by
  apply constantCover_exists_genericGalois_lift k κ Ω c j E σ
  apply MulAction.mem_stabilizer_iff.mpr
  apply (arithmeticConstantFieldFiberPoint_fixed_iff k E κ (j ≫ c)
    (U.genericExtensionMorphism Ω) _).mpr
  intro x
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mp hσ x x.property

end ConstantCover

end AnabelianGeometry.FiniteField.ArithmeticSection
