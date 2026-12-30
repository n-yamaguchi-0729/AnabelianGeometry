/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.NativeLangConstantDisplacement
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverDecompositionMatching
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueAlgebra
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationFiberSpecialization
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Native Lang evaluation at the original normalization primes

The original generic Lang lift extends to the original integral closure.
Its constant displacement is detected generically by separatedness and
then evaluated at the prescribed residue embedding of each prime. The
original decomposition action specializes to literal constant Frobenius.
Thus matching first-quotient decomposition elements give equal actual
group-scheme values at the two original geometric residue points.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale NeronModelInfra SchemeTheory
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

attribute [local instance] normalizationBaseAlgebra normalizationBaseScalarTower
  normalizationAmbientAlgebra normalizationAmbientScalarTower Ideal.Quotient.field
  normalizationCommAlgGaloisAction

variable (k : Type u) [Field k] [Fintype k]
  (A : Scheme.{u}) [A.Over (Spec (.of k))]
  (G : RelativeGroupLaw k (A ↘ Spec (.of k))) (hc : G.IsCommutative)
  (hA : AbelianSchemePropertyBundle k (A ↘ Spec (.of k)))

local notation "baseProjection" => (A ↘ Spec (CommRingCat.of k))
local notation "langMap" => Subtype.val (originalFiniteFieldLangMap k A G hc)

variable (R Ω : Type u) [CommRing R] [Field Ω]
  [Algebra k R] [Algebra k Ω] [Algebra R Ω] [IsScalarTower k R Ω]
  [IsSepClosed Ω]
  (a : SchemeHomOver (Spec.algebraMap k R) (A ↘ Spec (CommRingCat.of k)))

local notation "NormB" => normalizationCommAlgCat R Ω
local notation "genericSource" => Spec.algebraMap R Ω
local notation "V" =>
  Functor.obj (FiniteEtale.pullback (Subtype.val a)) (originalLangCover k A G hc hA)
local notation "yΩ" =>
  Equiv.symm (Spec.homEquivAlgHom (R := k) (A := R) (B := Ω)) (IsScalarTower.toAlgHom k R Ω)

/-- The original generic Lang coordinate extends to a point over the
literal integral closure, using the same native covering lift. -/
def langNormalizationCoordinate (z : (fiber genericSource).obj V) : G.AlgPoints hc NormB := by
  let : IsFiniteEtale (V).hom := (V).prop
  let w : Spec (.of NormB) ⟶ (V).left :=
    affineNormalizationLift R Ω (V).hom
      (fiberObjEquivHom genericSource V z).left
      (Over.w (fiberObjEquivHom genericSource V z))
  have hwBase : w ≫ (V).hom = Spec.algebraMap R NormB :=
    affineNormalizationLift_comp R Ω (V).hom
      (fiberObjEquivHom genericSource V z).left
      (Over.w (fiberObjEquivHom genericSource V z))
  refine AlgPoints.ofPoint ⟨w ≫ pullback.fst langMap a.val, ?_⟩
  have hw : (w ≫ pullback.fst langMap a.val) ≫ langMap =
      Spec.algebraMap R NormB ≫ a.val :=
    (Category.assoc w (pullback.fst langMap a.val) langMap).trans
      ((congrArg (fun q : pullback langMap a.val ⟶ A => w ≫ q)
        (pullback.condition (f := langMap) (g := a.val))).trans
          ((Category.assoc w (pullback.snd langMap a.val) a.val).symm.trans
            (congrArg (fun q : Spec (.of NormB) ⟶ Spec (.of R) => q ≫ a.val) hwBase)))
  calc
    (w ≫ pullback.fst langMap a.val) ≫ baseProjection =
        ((w ≫ pullback.fst langMap a.val) ≫ langMap) ≫ baseProjection :=
      (congrArg (fun q : A ⟶ Spec (.of k) =>
        (w ≫ pullback.fst langMap a.val) ≫ q)
          (originalFiniteFieldLangMap k A G hc).property).symm.trans
            (Category.assoc (w ≫ pullback.fst langMap a.val) langMap baseProjection).symm
    _ = (Spec.algebraMap R NormB ≫ a.val) ≫ baseProjection := congrArg (· ≫ baseProjection) hw
    _ = Spec.algebraMap k NormB :=
      (Category.assoc (Spec.algebraMap R NormB) a.val baseProjection).trans
        ((congrArg (fun q : Spec (.of R) ⟶ Spec (.of k) =>
          Spec.algebraMap R NormB ≫ q) a.property).trans
            (AlgPoints.specMap_comp_algebraMap (IsScalarTower.toAlgHom k R NormB)))

/-- Extending the normalized coordinate back to the original coefficient
field recovers the same native generic coordinate. -/
theorem langNormalizationCoordinate_generic (z : (fiber genericSource).obj V) :
    AlgPoints.map (normalizationInclusionAlgHom k R Ω)
        (langNormalizationCoordinate k A G hc hA R Ω a z) =
      langNativeCoordinate k A G hc hA (Spec.algebraMap k R) a Ω yΩ z := by
  let : IsFiniteEtale (V).hom := (V).prop
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (integralClosure R Ω).val.toRingHom) ≫
      (affineNormalizationLift R Ω (V).hom (fiberObjEquivHom genericSource V z).left
        (Over.w (fiberObjEquivHom genericSource V z)) ≫ pullback.fst langMap a.val) =
    (fiberObjEquivHom genericSource V z).left ≫ pullback.fst langMap a.val
  exact (Category.assoc
    (Spec.map (CommRingCat.ofHom (integralClosure R Ω).val.toRingHom))
    (affineNormalizationLift R Ω (V).hom
      (fiberObjEquivHom genericSource V z).left
      (Over.w (fiberObjEquivHom genericSource V z)))
    (pullback.fst langMap a.val)).symm.trans
      (congrArg (fun q : Spec (.of Ω) ⟶ pullback langMap a.val =>
        q ≫ pullback.fst langMap a.val)
          (affineNormalizationLift_generic R Ω (V).hom
            (fiberObjEquivHom genericSource V z).left
            (Over.w (fiberObjEquivHom genericSource V z))))

variable (κ : Type u) [Field κ] [Algebra k κ] [Algebra κ Ω]
  [IsScalarTower k κ Ω] [Algebra.IsAlgebraic k κ]
  [Algebra.FiniteType k R] [IsAlgClosed κ]
  (Q : Ideal (normalizationCommAlgCat R Ω)) [Q.IsMaximal]

/-- Evaluation uses the prescribed geometric residue of the same prime. -/
def langNormalizationResidueCoordinate (z : (fiber genericSource).obj V) : G.AlgPoints hc κ :=
  AlgPoints.map (normalizationResidueAlgHom k R Ω κ Q)
    (langNormalizationCoordinate k A G hc hA R Ω a z)

/-- This algebra-valued coordinate is exactly the coordinate of the original
finite-étale specialization, with its actual covering projection. -/
theorem langNormalizationResidueCoordinate_toPoint (z : (fiber genericSource).obj V) :
    (AlgPoints.toPoint (langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q z)).val =
      normalizationFiberSpecialization k R κ Ω Q V z ≫ pullback.fst langMap a.val := by
  let : IsFiniteEtale (V).hom := (V).prop
  exact (Category.assoc (normalizationResiduePoint k R κ Ω Q)
    (affineNormalizationLift R Ω (V).hom
      (fiberObjEquivHom genericSource V z).left
      (Over.w (fiberObjEquivHom genericSource V z)))
    (pullback.fst langMap a.val)).symm

/-- The specialized native coordinate solves the original Lang equation
at the selected geometric residue embedding, including at nonrational points. -/
theorem langNormalizationResidueCoordinate_lang (z : (fiber genericSource).obj V) :
    originalLangPointHom k A G hc κ
        (langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q z) =
      AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q)) a) := by
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  change (AlgPoints.toPoint
      (langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q z)).val ≫ langMap =
    Spec.map (CommRingCat.ofHom (normalizationResidueConstantMap k R κ Ω Q).toRingHom) ≫ a.val
  rw [langNormalizationResidueCoordinate_toPoint]
  let p : Spec (.of κ) ⟶ pullback langMap a.val :=
    normalizationFiberSpecialization k R κ Ω Q V z
  change (p ≫ pullback.fst langMap a.val) ≫ langMap = _
  exact (Category.assoc p (pullback.fst langMap a.val) langMap).trans
    ((congrArg (fun q : pullback langMap a.val ⟶ A => p ≫ q)
      (pullback.condition (f := langMap) (g := a.val))).trans
        ((Category.assoc p (pullback.snd langMap a.val) a.val).symm.trans
          (congrArg (fun q : Spec (.of κ) ⟶ Spec (.of R) => q ≫ a.val)
            (normalizationFiberSpecialization_comp k R κ Ω Q V z))))

/-- A constant generic displacement specializes to that same constant at
every original normalization prime. Separatedness proves the equality
over the entire integral closure before the residue map is applied. -/
theorem langNormalizationResidue_difference_constant
    (z w : (fiber genericSource).obj V) (t : G.AlgPoints hc κ)
    (ht : AlgPoints.map (IsScalarTower.toAlgHom k κ Ω) t =
      langNativeCoordinate k A G hc hA (Spec.algebraMap k R) a Ω yΩ w -
        langNativeCoordinate k A G hc hA (Spec.algebraMap k R) a Ω yΩ z) :
    langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q w -
        langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q z = t := by
  have : IsProper baseProjection := hA.proper
  let i := normalizationInclusionAlgHom k R Ω
  let c := arithmeticConstantNormalizationAlgHom k R Ω κ
  let r := normalizationResidueAlgHom k R Ω κ Q
  have hinj : Function.Injective (AlgPoints.map (L := G) (hc := hc) i) := by
    intro x y h
    apply AlgPoints.toPoint_injective
    apply Subtype.ext
    apply affineNormalization_hom_ext_of_isSeparated R Ω baseProjection
      ((AlgPoints.toPoint x).property.trans (AlgPoints.toPoint y).property.symm)
    exact congrArg (fun p : G.AlgPoints hc Ω => (AlgPoints.toPoint p).val) h
  have hN : langNormalizationCoordinate k A G hc hA R Ω a w -
        langNormalizationCoordinate k A G hc hA R Ω a z = AlgPoints.map c t := by
    apply hinj
    calc
      AlgPoints.map i (langNormalizationCoordinate k A G hc hA R Ω a w -
          langNormalizationCoordinate k A G hc hA R Ω a z) =
        langNativeCoordinate k A G hc hA (Spec.algebraMap k R) a Ω yΩ w -
          langNativeCoordinate k A G hc hA (Spec.algebraMap k R) a Ω yΩ z := by
            rw [map_sub, langNormalizationCoordinate_generic, langNormalizationCoordinate_generic]
      _ = AlgPoints.map (IsScalarTower.toAlgHom k κ Ω) t := ht.symm
      _ = AlgPoints.map i (AlgPoints.map c t) := by
        rw [← normalizationInclusionAlgHom_comp_constants k R Ω κ]
        exact congrArg (fun h : G.AlgPoints hc κ →+ G.AlgPoints hc Ω => h t)
          (AlgPoints.map_comp c i)
  have hE := congrArg (AlgPoints.map (L := G) (hc := hc) r) hN
  rw [map_sub] at hE
  calc
    langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q w -
        langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q z =
      AlgPoints.map r (AlgPoints.map c t) := hE
    _ = AlgPoints.map (r.comp c) t :=
      (congrArg (fun h : G.AlgPoints hc κ →+ G.AlgPoints hc κ => h t)
        (AlgPoints.map_comp c r)).symm
    _ = t := by
      rw [normalizationResidueAlgHom_comp_constants k R Ω κ Q, AlgPoints.map_id]
      rfl

variable (F : Type u) [Field F] [Algebra k F] [Algebra R F] [IsFractionRing R F]
  [Algebra F Ω] [IsScalarTower R F Ω] [IsScalarTower k F Ω]
  [IsGalois F Ω] [IsAlgClosure k κ] [IsSepClosure F Ω]

/-- The native field-source decomposition action specializes to the literal
action on constants in the original group of points. -/
theorem langNormalizationResidueCoordinate_fieldSource
    (d : normalizationDecompositionGroup R F Ω Q) (z : (fiber genericSource).obj V) :
    langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q
        (affineFieldSourceHom R F Ω d.val • z) =
      ((d.val.restrictScalars k).restrictNormal κ) •
        langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q z := by
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  rw [AlgPoints.toPoint_smul_coe, langNormalizationResidueCoordinate_toPoint,
    langNormalizationResidueCoordinate_toPoint,
    normalizationFiberSpecialization_fieldSource]
  exact Category.assoc
    (Spec.map (CommRingCat.ofHom ((d.val.restrictScalars k).restrictNormal κ).toRingHom))
    (normalizationFiberSpecialization k R κ Ω Q V z)
    (pullback.fst langMap a.val)

/-- An actual decomposition lift of constant Frobenius has displacement
equal to the original morphism evaluated at that same geometric residue. -/
theorem langNormalizationResidueFrobenius_displacement
    (d : normalizationDecompositionGroup R F Ω Q)
    (hd : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ) (z : (fiber genericSource).obj V) :
    langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q
        (affineFieldSourceHom R F Ω d.val • z) -
      langNormalizationResidueCoordinate k A G hc hA R Ω a κ Q z =
        AlgPoints.ofPoint (L := G) (hc := hc)
          (NeronModelInfra.schemeHomOverComp
            (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q)) a) := by
  rw [langNormalizationResidueCoordinate_fieldSource, hd,
    ← originalLangPointHom_eq_frobenius_sub]
  exact langNormalizationResidueCoordinate_lang k A G hc hA R Ω a κ Q z

include hA

/-- Matching decomposition elements in the first quotient of the original
scheme `U` give equal residue values on a chart. The two Lang pullbacks
have the same original generic group-scheme value; equality of their native
actions is derived from that square, without changing the decomposition
images to those of the chart. -/
theorem normalizationLangValues_eq_of_pointed_firstMk_eq [IsSepClosure k κ]
    {U : Scheme.{u}} (u : U ⟶ Spec (.of k)) (aU : SchemeHomOver u baseProjection)
    (jU : Spec (.of F) ⟶ U)
    (yU : SchemeHomOver (Spec.algebraMap k Ω) u)
    (hyU : Spec.algebraMap F Ω ≫ jU = yU.val)
    (hgeneric : jU ≫ aU.val = Spec.algebraMap R F ≫ a.val)
    (Q' : Ideal NormB) [Q'.IsMaximal]
    (d : normalizationDecompositionGroup R F Ω Q)
    (e : normalizationDecompositionGroup R F Ω Q')
    (hd : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (he : (e.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (heq : arithmeticFirstMk
        (arithmeticFundamentalGroupHom k κ u yU.val).toMonoidHom.ker
        (pointedFieldSourceHom jU yU.val hyU d.val) =
      arithmeticFirstMk
        (arithmeticFundamentalGroupHom k κ u yU.val).toMonoidHom.ker
        (pointedFieldSourceHom jU yU.val hyU e.val)) :
    AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q)) a) =
      AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q')) a) := by
  let z : (fiber genericSource).obj V := Classical.choice
    (langNativeFiber_nonempty k A G hc hA (Spec.algebraMap k R) a Ω yΩ)
  have himage : yU.val ≫ aU.val = (yΩ).val ≫ a.val := by
    change yU.val ≫ aU.val = Spec.algebraMap R Ω ≫ a.val
    rw [← hyU, Category.assoc, hgeneric, ← Category.assoc, affineFieldSource_comp]
  have hz : affineFieldSourceHom R F Ω d.val • z =
      affineFieldSourceHom R F Ω e.val • z :=
    langNativeFieldSource_smul_eq_of_firstMk_eq_at_common_image
      k A G hc hA u aU Ω κ (Spec.algebraMap k R) a jU yU hyU
      (Spec.algebraMap R F) yΩ (affineFieldSource_comp R F Ω)
      himage d.val e.val heq z
  obtain ⟨t, _, ht⟩ := exists_langNativeCoordinate_difference_constant
    k A G hc hA (Spec.algebraMap k R) a Ω κ yΩ z
      (affineFieldSourceHom R F Ω d.val • z)
  have hQ := langNormalizationResidue_difference_constant
    k A G hc hA R Ω a κ Q z (affineFieldSourceHom R F Ω d.val • z) t ht
  have ht' : AlgPoints.map (IsScalarTower.toAlgHom k κ Ω) t =
      langNativeCoordinate k A G hc hA (Spec.algebraMap k R) a Ω yΩ
          (affineFieldSourceHom R F Ω e.val • z) -
        langNativeCoordinate k A G hc hA (Spec.algebraMap k R) a Ω yΩ z := by
    rw [← hz]
    exact ht
  have hQ' := langNormalizationResidue_difference_constant
    k A G hc hA R Ω a κ Q' z (affineFieldSourceHom R F Ω e.val • z) t ht'
  exact (langNormalizationResidueFrobenius_displacement
      k A G hc hA R Ω a κ Q F d hd z).symm.trans
    (hQ.trans (hQ'.symm.trans (langNormalizationResidueFrobenius_displacement
      k A G hc hA R Ω a κ Q' F e he z)))

/-- The affine first-quotient specialization of the original pointed-source
comparison retains its existing endpoint and the same residue maps. -/
theorem normalizationLangValues_eq_of_firstMk_eq [IsSepClosure k κ]
    (Q' : Ideal NormB) [Q'.IsMaximal]
    (d : normalizationDecompositionGroup R F Ω Q)
    (e : normalizationDecompositionGroup R F Ω Q')
    (hd : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (he : (e.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (heq : arithmeticFirstMk
        (arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R) genericSource).toMonoidHom.ker
        (affineFieldSourceHom R F Ω d.val) =
      arithmeticFirstMk
        (arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R) genericSource).toMonoidHom.ker
        (affineFieldSourceHom R F Ω e.val)) :
    AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q)) a) =
      AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q')) a) :=
  normalizationLangValues_eq_of_pointed_firstMk_eq k A G hc hA R Ω a κ Q F
    (Spec.algebraMap k R) a (Spec.algebraMap R F) yΩ
    (affineFieldSource_comp R F Ω) rfl Q' d e hd he heq

/-- Equality of the decomposition images in the original `π₁(U)` first
quotient supplies both matching Frobenius lifts and equality of the original
Lang values on the chosen normalization chart. The chart may meet boundary
points outside `U`. -/
theorem normalizationLangValues_eq_of_pointed_decompositionImage_eq
    [IsDomain R] [IsIntegrallyClosed R] [IsSepClosure k κ]
    {U : Scheme.{u}} [IsIntegral U] (u : U ⟶ Spec (.of k))
    (aU : SchemeHomOver u baseProjection) (jU : Spec (.of F) ⟶ U)
    (yU : SchemeHomOver (Spec.algebraMap k Ω) u)
    (hyU : Spec.algebraMap F Ω ≫ jU = yU.val)
    (hgeneric : jU ≫ aU.val = Spec.algebraMap R F ≫ a.val)
    (Q' : Ideal NormB) [Q'.IsMaximal]
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k R κ Ω Q).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ u yU.val
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp
        (pointedFieldSourceHom jU yU.val hyU)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) :
    AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q)) a) =
      AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q')) a) := by
  obtain ⟨d, e, hd, he, heq⟩ := exists_matching_pointed_firstDecomposition_lifts
    k R F κ Ω Q Q' u jU yU.val hyU yU.property
    (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) hFrob hD
  exact normalizationLangValues_eq_of_pointed_firstMk_eq k A G hc hA R Ω a κ Q F
    u aU jU yU hyU hgeneric Q' d e hd he heq

/-- Equal original decomposition images give equal actual Lang values once
the selected constant Frobenius is permitted by the first prime. The
matching lifts and both arithmetic labels are supplied by the common native
decomposition theorem. -/
theorem normalizationLangValues_eq_of_decompositionImage_eq
    [IsDomain R] [IsIntegrallyClosed R] [IsSepClosure k κ]
    (Q' : Ideal NormB) [Q'.IsMaximal]
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k R κ Ω Q).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R) genericSource
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom R F Ω)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) :
    AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q)) a) =
      AlgPoints.ofPoint (L := G) (hc := hc)
        (NeronModelInfra.schemeHomOverComp
          (Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q')) a) := by
  obtain ⟨d, e, hd, he, heq⟩ := exists_matching_firstDecomposition_lifts
    k R F κ Ω Q Q' (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) hFrob hD
  exact normalizationLangValues_eq_of_firstMk_eq k A G hc hA R Ω a κ Q F Q' d e hd he heq

end AnabelianGeometry.FiniteField
