/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.SpanOverBase
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineUnimodularPoints
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineFiniteType
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Localization.AsSubring
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality
import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveLineRatFuncCoordinate
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.FunctionFields.FieldReparametrization
public import Nyll.AlgebraicCurves.Models.Charts.ChartAlgebra
public import Nyll.AlgebraicCurves.Models.Construction.Smoothness

/-! # A normalized cover of the projective line

The two coordinates restrict to inverse units on their common open.
The Stacks span supplies the scheme and its cover. The two finite
coordinate maps to the affine line give a finite map to the projective
line. Properness then identifies each place with its centre.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IntermediateField IsDedekindDomain
open Topology TopCat

universe u

namespace AlgebraicCurve

namespace CurveModel

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L)

section Charts

theorem singleton_subset_pair : ({t} : Set L) ⊆ {t, t⁻¹} :=
  Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

theorem singleton_inv_subset_pair : ({t⁻¹} : Set L) ⊆ {t, t⁻¹} :=
  Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The inclusion from the finite chart ring to the overlap ring. -/
abbrev incl₀ : chartRing K ({t} : Set L) →ₐ[K] chartRing K ({t, t⁻¹} : Set L) :=
  chartIncl K (singleton_subset_pair t)

/-- The inclusion from the infinite chart ring to the overlap ring. -/
abbrev inclInf : chartRing K ({t⁻¹} : Set L) →ₐ[K] chartRing K ({t, t⁻¹} : Set L) :=
  chartIncl K (singleton_inv_subset_pair t)

/-- The coordinate as an element of the finite chart ring. -/
def tChart : chartRing K ({t} : Set L) := ⟨t, subset_chartRing K {t} (Set.mem_singleton t)⟩

/-- The inverse parameter on the second chart. -/
abbrev tInvChart : chartRing K {t⁻¹} := tChart K t⁻¹

@[simp] theorem coe_tChart : (tChart K t : L) = t := rfl

@[simp] theorem coe_tInvChart : (tInvChart K t : L) = t⁻¹ := rfl

/-- The two affine charts restrict to the same principal open, even if the
generators of the overlap are listed in different orders. -/
private theorem principalRestriction {S : Set L} (hS : S = insert t⁻¹ ({t} : Set L))
    (h : ({t} : Set L) ⊆ S) (ht : t ≠ 0) :
    let := (chartIncl K h).toRingHom.toAlgebra
    IsLocalization.Away (tChart K t) (chartRing K S) := by
  intro alg
  refine IsLocalization.Away.mk (tChart K t) ?_ ?_ ?_
  · have inv : t⁻¹ ∈ S := hS.symm ▸ Set.mem_insert _ _
    exact IsUnit.of_mul_eq_one ⟨t⁻¹, subset_chartRing K S inv⟩
      (Subtype.ext (mul_inv_cancel₀ ht))
  · intro z
    have mem : (z : L) ∈ chartRing K (insert t⁻¹ ({t} : Set L)) := by
      rw [← hS]
      exact z.property
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_chartRing (Set.mem_singleton t) ht mem
    refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact mul_comm (z : L) (t ^ n)
  · intro a b eq
    exact ⟨0, congrArg (tChart K t ^ 0 * ·) (chartIncl_injective K h eq)⟩

theorem isLocalization_away_incl₀ (ht : t ≠ 0) :
    let := (incl₀ K t).toRingHom.toAlgebra
    IsLocalization.Away (tChart K t) (chartRing K {t, t⁻¹}) :=
  principalRestriction K t (Set.pair_comm _ _) (singleton_subset_pair t) ht

theorem isLocalization_away_inclInf (ht : t ≠ 0) :
    let := (inclInf K t).toRingHom.toAlgebra
    IsLocalization.Away (tInvChart K t) (chartRing K {t, t⁻¹}) :=
  principalRestriction K t⁻¹ (by rw [inv_inv]) (singleton_inv_subset_pair t) (inv_ne_zero ht)

/-- The affine scheme of the finite chart ring. -/
abbrev X₀ : Scheme.{u} := Spec (CommRingCat.of (chartRing K ({t} : Set L)))

/-- The affine scheme of the infinite chart ring. -/
abbrev XInf : Scheme.{u} := Spec (CommRingCat.of (chartRing K ({t⁻¹} : Set L)))

/-- The affine scheme of the overlap ring. -/
abbrev XOverlap : Scheme.{u} := Spec (CommRingCat.of (chartRing K ({t, t⁻¹} : Set L)))

/-- The overlap morphism to the finite chart. -/
abbrev f₀ : XOverlap K t ⟶ X₀ K t := Spec.map (CommRingCat.ofHom (incl₀ K t).toRingHom)

/-- The overlap morphism to the infinite chart. -/
abbrev fInf : XOverlap K t ⟶ XInf K t := Spec.map (CommRingCat.ofHom (inclInf K t).toRingHom)

private theorem coordinateOpen {S : Set L} (h : ({t} : Set L) ⊆ S)
    (loc : let := (chartIncl K h).toRingHom.toAlgebra; IsLocalization.Away (tChart K t)
      (chartRing K S)) :
    let j := Spec.map (CommRingCat.ofHom (chartIncl K h).toRingHom)
    IsOpenImmersion j ∧ Set.range j.base = (PrimeSpectrum.basicOpen (tChart K t) :
      Set (PrimeSpectrum (chartRing K {t}))) := by
  let := (chartIncl K h).toRingHom.toAlgebra
  have : IsLocalization.Away (tChart K t) (chartRing K S) := loc
  exact ⟨IsOpenImmersion.of_isLocalization (tChart K t),
    PrimeSpectrum.localization_away_comap_range (chartRing K S) (tChart K t)⟩

variable [Fact (t ≠ 0)]

instance isOpenImmersion_f₀ : IsOpenImmersion (f₀ K t) :=
  (coordinateOpen K t (singleton_subset_pair t) (isLocalization_away_incl₀ K t Fact.out)).1

instance isOpenImmersion_fInf : IsOpenImmersion (fInf K t) :=
  (coordinateOpen K t⁻¹ (singleton_inv_subset_pair t) (isLocalization_away_inclInf K t Fact.out)).1

end Charts

section Glue

variable [Fact (t ≠ 0)]

/-- The normalized affine charts form a span over the base field. -/
def glued := SpanGlue.glued (f₀ K t) (fInf K t)

/-- Inclusion of the finite chart. -/
def ι₀ : X₀ K t ⟶ glued K t := SpanGlue.ι₁ (f₀ K t) (fInf K t)

/-- Inclusion of the chart at infinity. -/
def ιInf : XInf K t ⟶ glued K t := SpanGlue.ι₂ (f₀ K t) (fInf K t)

@[reassoc]
theorem glue_condition : f₀ K t ≫ ι₀ K t = fInf K t ≫ ιInf K t :=
  SpanGlue.glue_condition (f₀ K t) (fInf K t)

instance isOpenImmersion_ι₀ : IsOpenImmersion (ι₀ K t) :=
  SpanGlue.isOpenImmersion_ι₁ (f₀ K t) (fInf K t)

instance isOpenImmersion_ιInf : IsOpenImmersion (ιInf K t) :=
  SpanGlue.isOpenImmersion_ι₂ (f₀ K t) (fInf K t)

omit [Fact (t ≠ 0)] in
theorem f₀_toBase_eq_fInf_toBase :
    f₀ K t ≫ Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t} : Set L)))) =
      fInf K t ≫ Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t⁻¹} : Set L)))) := by
  unfold f₀ fInf
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

/-- The structure morphism obtained by gluing the chart structure morphisms. -/
def gluedToBase : glued K t ⟶ Spec (CommRingCat.of K) :=
  SpanGlue.desc (f₀ K t) (fInf K t)
    (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t} : Set L)))))
    (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t⁻¹} : Set L)))))
    (f₀_toBase_eq_fInf_toBase K t)
@[reassoc (attr := simp)]
theorem ι₀_gluedToBase : ι₀ K t ≫ gluedToBase K t =
    Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t} : Set L)))) :=
  SpanGlue.ι₁_desc (f₀ K t) (fInf K t) _ _ _
@[reassoc (attr := simp)]
theorem ιInf_gluedToBase : ιInf K t ≫ gluedToBase K t =
    Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t⁻¹} : Set L)))) :=
  SpanGlue.ι₂_desc (f₀ K t) (fInf K t) _ _ _

theorem smoothOfRelativeDimension_one_gluedToBase_of_charts
    (h₀ : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t} : Set L))))))
    (hInf : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t⁻¹} : Set L)))))) :
    SmoothOfRelativeDimension 1 (gluedToBase K t) := by
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 1)
    (SpanGlue.chartCover (f₀ K t) (fInf K t))
  rintro (_ | _)
  · change SmoothOfRelativeDimension 1 (ι₀ K t ≫ gluedToBase K t)
    rwa [ι₀_gluedToBase]
  · change SmoothOfRelativeDimension 1 (ιInf K t ≫ gluedToBase K t)
    rwa [ιInf_gluedToBase]

theorem mem_range_ι₀_or_mem_range_ιInf (x : glued K t) :
    x ∈ Set.range (ι₀ K t).base ∨ x ∈ Set.range (ιInf K t).base :=
  SpanGlue.ι_jointly_surjective (f₀ K t) (fInf K t) x

end Glue

section Qualities

variable [CharZero K] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L]

omit [CharZero K] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L] in
instance isIntegral_glued : IsIntegral (glued K t) := by
  let 𝒰 := SpanGlue.chartCover (f₀ K t) (fInf K t)
  have : ∀ i, IsReduced (𝒰.X i) := by
    rintro (_ | _)
    · exact inferInstanceAs (IsReduced (X₀ K t))
    · exact inferInstanceAs (IsReduced (XInf K t))
  have : IsReduced (glued K t) := IsReduced.of_openCover _ 𝒰
  have generic : IsGenericPoint ((f₀ K t ≫ ι₀ K t) (genericPoint (XOverlap K t))) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro z
    simp only [Set.mem_univ, iff_true]
    rcases mem_range_ι₀_or_mem_range_ιInf K t z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion (f₀ K t)]
      exact (genericPoint_specializes a).map (ι₀ K t).continuous
    · rw [glue_condition, Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion (fInf K t)]
      exact (genericPoint_specializes b).map (ιInf K t).continuous
  have : IrreducibleSpace (glued K t) := (irreducibleSpace_def _).mpr generic.isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem smoothOfRelativeDimension_one_gluedToBase (ht : Transcendental K t) :
    SmoothOfRelativeDimension 1 (gluedToBase K t) :=
  smoothOfRelativeDimension_one_gluedToBase_of_charts K t
    (smoothOfRelativeDimension_one_Spec_chartRing K t ht)
    (smoothOfRelativeDimension_one_Spec_chartRing K t⁻¹ fun h => ht (IsAlgebraic.inv_iff.mp h))

instance isFractionRing_overlap : IsFractionRing (chartRing K {t, t⁻¹}) L := by
  let B : Subalgebra (chartRing K {t}) L :=
    { (chartRing K {t, t⁻¹}).toSubring with algebraMap_mem' := fun a => (incl₀ K t a).property }
  exact inferInstanceAs (IsFractionRing B L)

instance algebra_overlap_functionField :
    Algebra (chartRing K ({t, t⁻¹} : Set L)) (XOverlap K t).functionField :=
  AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec
    (CommRingCat.of (chartRing K ({t, t⁻¹} : Set L)))

instance isFractionRing_overlap_functionField :
    IsFractionRing (chartRing K ({t, t⁻¹} : Set L)) (XOverlap K t).functionField :=
  functionField_isFractionRing_of_affine (CommRingCat.of (chartRing K ({t, t⁻¹} : Set L)))

/-- The fraction field identification for the overlap chart. -/
def overlapFunctionFieldAlgEquiv :
    L ≃ₐ[chartRing K ({t, t⁻¹} : Set L)] (XOverlap K t).functionField :=
  IsLocalization.algEquiv (nonZeroDivisors (chartRing K ({t, t⁻¹} : Set L))) L _

/-- The overlap chart morphism into the glued scheme. -/
def ιU : XOverlap K t ⟶ glued K t := f₀ K t ≫ ι₀ K t

omit [CharZero K] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L] in
theorem ιU_eq : ιU K t = f₀ K t ≫ ι₀ K t := rfl

omit [CharZero K] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L] in
theorem ιU_eq' : ιU K t = fInf K t ≫ ιInf K t := glue_condition K t

instance isOpenImmersion_ιU : IsOpenImmersion (ιU K t) :=
  inferInstanceAs (IsOpenImmersion (f₀ K t ≫ ι₀ K t))

omit [CharZero K] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L] in
theorem ιU_gluedToBase : ιU K t ≫ gluedToBase K t =
    Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t, t⁻¹} : Set L)))) := by
  rw [ιU_eq, Category.assoc, ι₀_gluedToBase]
  unfold f₀
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

omit [CharZero K] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L] in
theorem ιU_genericPoint :
    (ιU K t).base (genericPoint (XOverlap K t)) = genericPoint (glued K t) :=
  (ιU K t).map_genericPoint_of_denseRange (ιU K t).denseRange_of_isOpenImmersion

/-- Transport along the field isomorphism of the common open immersion. -/
def gluedFunctionFieldEquiv : L ≃+* (glued K t).functionField :=
  (overlapFunctionFieldAlgEquiv K t).toRingEquiv.trans
    (ιU K t).functionFieldRingEquivOfIsOpenImmersion.symm

omit [CharZero K] [FiniteDimensional K⟮t⁻¹⟯ L] in
theorem gluedFunctionFieldEquiv_algebraMap (a : K) :
    gluedFunctionFieldEquiv K t (algebraMap K L a) =
      baseToFunctionField (gluedToBase K t) a := by
  let j := ιU K t
  change j.functionFieldRingEquivOfIsOpenImmersion.symm
    (overlapFunctionFieldAlgEquiv K t (algebraMap K L a)) = _
  rw [RingEquiv.symm_apply_eq, Scheme.Hom.functionFieldRingEquivOfIsOpenImmersion_apply,
    Scheme.Hom.functionFieldMap_baseToFunctionField, ιU_gluedToBase,
    baseToFunctionField_specMap_algebraMap,
    IsScalarTower.algebraMap_apply K (chartRing K {t, t⁻¹}) L, AlgEquiv.commutes]

end Qualities

instance isIntegral_adjoin_chartRing (S : Set L) :
    Algebra.IsIntegral (Algebra.adjoin K S) (chartRing K S) :=
  IsIntegralClosure.isIntegral_algebra (Algebra.adjoin K S) (A := chartRing K S) L

section FiniteType

variable [CharZero K] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L]

instance locallyOfFiniteType_gluedToBase : LocallyOfFiniteType (gluedToBase K t) := by
  let : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (SpanGlue.chartCover (f₀ K t) (fInf K t))
  rintro (_ | _)
  · change LocallyOfFiniteType (ι₀ K t ≫ gluedToBase K t)
    rw [ι₀_gluedToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  · change LocallyOfFiniteType (ιInf K t ≫ gluedToBase K t)
    rw [ιInf_gluedToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

instance jacobsonSpace_glued : JacobsonSpace (glued K t) :=
  LocallyOfFiniteType.jacobsonSpace (gluedToBase K t)

end FiniteType

section Overlap

variable [Fact (t ≠ 0)]

theorem range_fInf : Set.range (fInf K t).base =
    (PrimeSpectrum.basicOpen (tInvChart K t) : Set (PrimeSpectrum (chartRing K {t⁻¹}))) :=
  (coordinateOpen K t⁻¹ (singleton_inv_subset_pair t) (isLocalization_away_inclInf K t Fact.out)).2

theorem range_f₀ : Set.range (f₀ K t).base =
    (PrimeSpectrum.basicOpen (tChart K t) : Set (PrimeSpectrum (chartRing K {t}))) :=
  (coordinateOpen K t (singleton_subset_pair t) (isLocalization_away_incl₀ K t Fact.out)).2

theorem ιInf_mem_range_ι₀_iff (xi : XInf K t) :
    (ιInf K t).base xi ∈ Set.range (ι₀ K t).base ↔ tInvChart K t ∉ xi.asIdeal := by
  refine (SpanGlue.exists_eq_iff_mem_range₂ (f₀ K t) (fInf K t) xi).trans ?_
  change xi ∈ Set.range (fInf K t).base ↔ _
  rw [range_fInf]
  rfl

theorem ι₀_mem_range_ιInf_iff (x₀ : X₀ K t) :
    (ι₀ K t).base x₀ ∈ Set.range (ιInf K t).base ↔ tChart K t ∉ x₀.asIdeal := by
  refine (SpanGlue.exists_eq_iff_mem_range₁ (f₀ K t) (fInf K t) x₀).trans ?_
  change x₀ ∈ Set.range (f₀ K t).base ↔ _
  rw [range_f₀]
  rfl

end Overlap

section StalkRange

variable [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L]

variable (A : Subalgebra K L) (i : A →ₐ[K] chartRing K ({t, t⁻¹} : Set L))
  (hi : ∀ a : A, (i a : L) = a)
  (ιA : Spec (CommRingCat.of A) ⟶ glued K t) [IsOpenImmersion ιA]
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom i.toRingHom))]
  (comm : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ ιA = ιU K t)

include hi comm in
theorem range_ffEquiv_symm_comp_algebraMap_stalk (p : Spec (CommRingCat.of A)) :
    (((gluedFunctionFieldEquiv K t).symm : (glued K t).functionField ≃+* L).toRingHom.comp
        (algebraMap ((glued K t).presheaf.stalk (ιA.base p)) (glued K t).functionField)).range =
      {y : L | ∃ a b : A, b ∉ p.asIdeal ∧ y = (a : L) * ((b : A) : L)⁻¹} := by
  let Y := Spec (CommRingCat.of A)
  let R := Y.presheaf.stalk p
  let : Algebra A Y.functionField :=
    AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (CommRingCat.of A)
  have : IsFractionRing A Y.functionField :=
    functionField_isFractionRing_of_affine (CommRingCat.of A)
  let j := Spec.map (CommRingCat.ofHom i.toRingHom)
  let E := overlapFunctionFieldAlgEquiv K t
  let e : Y.functionField ≃ₐ[A] L := by
    refine AlgEquiv.ofCommutes
      (e := j.functionFieldRingEquivOfIsOpenImmersion.trans E.symm.toRingEquiv) ?_
    intro a
    change E.symm (j.denseFieldMap j.denseRange_of_isOpenImmersion
      (algebraMap A Y.functionField a)) = _
    rw [Scheme.Hom.affineSpecMap_functionFieldMap_algebraMap i.toRingHom,
      AlgEquiv.commutes]
    exact hi a
  have : IsFractionRing A L := IsFractionRing.of_algEquiv e
  have : p.asIdeal.IsPrime := (show PrimeSpectrum A from p).isPrime
  let : Algebra A R := StructureSheaf.stalkAlgebra A p
  have : IsLocalization p.asIdeal.primeCompl R := StructureSheaf.IsLocalization.to_stalk A p
  let fractions := Localization.mapToFractionRing L p.asIdeal.primeCompl R
    p.asIdeal.primeCompl_le_nonZeroDivisors
  have localMap : e.toRingHom.comp (algebraMap R Y.functionField) = fractions.toRingHom := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext a
    change e (algebraMap R Y.functionField (algebraMap A R a)) = fractions (algebraMap A R a)
    have nat : algebraMap R Y.functionField (algebraMap A R a) =
        algebraMap A Y.functionField a := ConcreteCategory.congr_hom
      (StructureSheaf.toStalk_stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ p))) a
    rw [nat, e.commutes, fractions.commutes]
  have comp := (EtaleFundamentalGroups.functionFieldMap_comp_of_dense ιA
    ιA.denseRange_of_isOpenImmersion j j.denseRange_of_isOpenImmersion).trans
      (Scheme.Hom.functionFieldMap_congr _ _ comm _ (ιU K t).denseRange_of_isOpenImmersion)
  have square (r : (glued K t).presheaf.stalk (ιA.base p)) :
      (gluedFunctionFieldEquiv K t).symm
        (algebraMap ((glued K t).presheaf.stalk (ιA.base p)) (glued K t).functionField r) =
      fractions (ιA.stalkMap p r) := by
    refine Eq.trans ?_ (RingHom.congr_fun localMap (ιA.stalkMap p r))
    change E.symm ((ιU K t).denseFieldMap (ιU K t).denseRange_of_isOpenImmersion
      (algebraMap ((glued K t).presheaf.stalk (ιA.base p)) (glued K t).functionField r)) =
      e (algebraMap R Y.functionField (ιA.stalkMap p r))
    rw [← comp, RingHom.comp_apply]
    exact congrArg (fun y => E.symm (j.denseFieldMap j.denseRange_of_isOpenImmersion y))
      (ιA.functionFieldMap_algebraMap_stalk ιA.denseRange_of_isOpenImmersion p r)
  ext y
  refine Iff.trans ?_ ((Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField
    L p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors R y).trans ?_)
  swap
  · constructor
    · rintro ⟨a, b, hb, e⟩
      exact ⟨a, b, hb, e⟩
    · rintro ⟨a, b, hb, e⟩
      exact ⟨a, b, hb, e⟩
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, (square r).symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (ιA.stalkMap p)).2 r
    exact ⟨s, square s⟩

end StalkRange

theorem transcendental_inv (ht : Transcendental K t) : Transcendental K t⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.mp h)

section Compact

variable [Fact (t ≠ 0)]

instance compactSpace_glued : CompactSpace (glued K t) := by
  let 𝒰 := SpanGlue.chartCover (f₀ K t) (fInf K t)
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite Bool)
  have : ∀ i, IsAffine (𝒰.X i) := by
    rintro (_ | _)
    · exact inferInstanceAs (IsAffine (X₀ K t))
    · exact inferInstanceAs (IsAffine (XInf K t))
  exact Scheme.OpenCover.compactSpace 𝒰

instance quasiCompact_gluedToBase : QuasiCompact (gluedToBase K t) :=
  quasiCompact_of_compactSpace _

end Compact

section Noetherian

variable [CharZero K] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L]

instance isLocallyNoetherian_glued : IsLocallyNoetherian (glued K t) :=
  LocallyOfFiniteType.isLocallyNoetherian (gluedToBase K t)

instance quasiSeparated_gluedToBase : QuasiSeparated (gluedToBase K t) :=
  QuasiSeparated.of_quasiSeparatedSpace _

end Noetherian

section FiniteProjection

open Polynomial

private abbrev projectionChart :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap K _) (tChart K t)))

private theorem projectionChart_finite
    [Module.Finite (Algebra.adjoin K ({t} : Set L)) (chartRing K ({t} : Set L))] :
    IsFinite (projectionChart K t) := by
  let A := Algebra.adjoin K ({t} : Set L)
  let B := chartRing K ({t} : Set L)
  have e : eval₂RingHom (algebraMap K B) (tChart K t) =
      (algebraMap A B).comp (aevalAdjoin K t).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
      apply Subtype.ext
      change algebraMap K L r = Polynomial.aeval t (Polynomial.C r)
      rw [aeval_C]
    · rw [coe_eval₂RingHom, eval₂_X, RingHom.comp_apply]
      apply Subtype.ext
      change t = Polynomial.aeval (R := K) t X
      rw [aeval_X]
  unfold projectionChart
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, e]
  exact (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A B)).comp
    (RingHom.Finite.of_surjective _ (aevalAdjoin_surjective K t))

private theorem projectionChart_comp :
    projectionChart K t ≫ projectiveLineAffineStructureMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({t} : Set L)))) := by
  unfold projectionChart projectiveLineAffineStructureMorphism
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun a => Spec.map (CommRingCat.ofHom a))
  exact RingHom.ext fun r => by rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]

variable [Fact (t ≠ 0)]

/-- The two integral coordinate extensions give a finite map to the Stacks projective line. -/
theorem proper_of_finite_charts
    [Module.Finite (Algebra.adjoin K ({t} : Set L)) (chartRing K ({t} : Set L))]
    [Module.Finite (Algebra.adjoin K ({t⁻¹} : Set L)) (chartRing K ({t⁻¹} : Set L))] :
    IsProper (gluedToBase K t) := by
  let x := projectiveLineXChart K
  let y := projectiveLineYChart K
  let a := projectionChart K t
  let b := projectionChart K t⁻¹
  have agree : f₀ K t ≫ a ≫ x = fInf K t ≫ b ≫ y := by
    change Spec.map (CommRingCat.ofHom (incl₀ K t).toRingHom) ≫
      projectiveLineXPoint (algebraMap K _) (tChart K t) =
      Spec.map (CommRingCat.ofHom (inclInf K t).toRingHom) ≫
        projectiveLineYPoint (algebraMap K _) (tInvChart K t)
    rw [Spec_map_comp_projectiveLineXPoint, Spec_map_comp_projectiveLineYPoint]
    have e : (incl₀ K t).toRingHom.comp (algebraMap K _) =
        (inclInf K t).toRingHom.comp (algebraMap K _) :=
      RingHom.ext fun r => ((incl₀ K t).commutes r).trans ((inclInf K t).commutes r).symm
    rw [e]
    apply projectiveLineXPoint_eq_projectiveLineYPoint
    exact Subtype.ext (mul_inv_cancel₀ (Fact.out : t ≠ 0))
  let π : glued K t ⟶ projectiveLine K := SpanGlue.desc (f₀ K t) (fInf K t) (a ≫ x) (b ≫ y) agree
  have hx : ι₀ K t ≫ π = a ≫ x := SpanGlue.ι₁_desc (f₀ K t) (fInf K t) _ _ _
  have hy : ιInf K t ≫ π = b ≫ y := SpanGlue.ι₂_desc (f₀ K t) (fInf K t) _ _ _
  have sx : IsPullback a (ι₀ K t) x π := by
    apply IsOpenImmersion.isPullback _ _ _ _ hx
    apply TopologicalSpace.Opens.ext
    change π ⁻¹' Set.range x = Set.range (ι₀ K t)
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      rcases mem_range_ι₀_or_mem_range_ιInf K t z with h | ⟨w, rfl⟩
      · exact h
      obtain ⟨u, hu⟩ := hz
      change x u = (ιInf K t ≫ π) w at hu
      rw [hy, Scheme.Hom.comp_apply] at hu
      obtain ⟨v, _, hv⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff K _ _).mp hu
      have h := (mem_range_projectiveLineOverlapYInclusion_iff K (b w)).mp ⟨v, hv⟩
      apply (ιInf_mem_range_ι₀_iff K t w).mpr
      change eval₂RingHom (algebraMap K _) (tInvChart K t) X ∉ w.asIdeal at h
      rwa [coe_eval₂RingHom, eval₂_X] at h
    · rintro _ ⟨w, rfl⟩
      exact ⟨a w, congrArg (fun f => f w) hx.symm⟩
  have sy : IsPullback b (ιInf K t) y π := by
    apply IsOpenImmersion.isPullback _ _ _ _ hy
    apply TopologicalSpace.Opens.ext
    change π ⁻¹' Set.range y = Set.range (ιInf K t)
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      rcases mem_range_ι₀_or_mem_range_ιInf K t z with ⟨w, rfl⟩ | h
      · obtain ⟨u, hu⟩ := hz
        change y u = (ι₀ K t ≫ π) w at hu
        rw [hx, Scheme.Hom.comp_apply] at hu
        obtain ⟨v, hv, _⟩ :=
          (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff K _ _).mp hu.symm
        have h := (mem_range_projectiveLinePuncturedChart_iff K (a w)).mp ⟨v, hv⟩
        apply (ι₀_mem_range_ιInf_iff K t w).mpr
        change eval₂RingHom (algebraMap K _) (tChart K t) X ∉ w.asIdeal at h
        rwa [coe_eval₂RingHom, eval₂_X] at h
      · exact h
    · rintro _ ⟨w, rfl⟩
      exact ⟨b w, congrArg (fun f => f w) hy.symm⟩
  have : IsFinite a := projectionChart_finite K t
  have : IsFinite b := projectionChart_finite K t⁻¹
  have : IsFinite π := by
    have hFiniteAffine : HasAffineProperty (@IsFinite : MorphismProperty Scheme.{u})
        (affineAnd RingHom.Finite) :=
      (HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
        RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan).mpr
        fun _ ↦ by simp only [isFinite_iff]
    have : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
      @HasAffineProperty.instIsZariskiLocalAtTarget @IsFinite _ hFiniteAffine
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite)
      (projectiveLineGluingData K).openCover
    rintro ⟨i⟩
    cases i
    · change IsFinite (pullback.snd π x)
      rw [← sx.flip.isoPullback_inv_snd]
      infer_instance
    · change IsFinite (pullback.snd π y)
      rw [← sy.flip.isoPullback_inv_snd]
      infer_instance
  let p := (projectiveLineStructureMorphism K).val
  have : IsProper p := projectiveLine_isProper K
  have base : gluedToBase K t = π ≫ p := by
    apply SpanGlue.hom_ext (f₀ K t) (fInf K t)
    · change ι₀ K t ≫ gluedToBase K t = ι₀ K t ≫ π ≫ p
      rw [ι₀_gluedToBase, ← Category.assoc, hx, Category.assoc]
      exact ((congrArg (a ≫ ·) (projectiveLineXChart_comp_structureMorphism K)).trans
        (projectionChart_comp K t)).symm
    · change ιInf K t ≫ gluedToBase K t = ιInf K t ≫ π ≫ p
      rw [ιInf_gluedToBase, ← Category.assoc, hy, Category.assoc]
      exact ((congrArg (b ≫ ·) (projectiveLineYChart_comp_structureMorphism K)).trans
        (projectionChart_comp K t⁻¹)).symm
  rw [base]
  infer_instance

instance isProper_gluedToBase [CharZero K] [FiniteDimensional K⟮t⟯ L]
    [FiniteDimensional K⟮t⁻¹⟯ L] : IsProper (gluedToBase K t) :=
  proper_of_finite_charts K t

end FiniteProjection

section Packaging

variable [CharZero K] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L]

/-- Place coordinates on the curve obtained by gluing the two normal charts. -/
def ofGenerator (ht : Transcendental K t) : CurveModel K L := by
  have := smoothOfRelativeDimension_one_gluedToBase K t ht
  let : Algebra K (glued K t).functionField :=
    (baseToFunctionField (gluedToBase K t)).toAlgebra
  let e : L ≃ₐ[K] (glued K t).functionField :=
    AlgEquiv.ofCommutes (e := gluedFunctionFieldEquiv K t)
      (gluedFunctionFieldEquiv_algebraMap K t)
  exact (ofSmoothProperCurve (gluedToBase K t)).reparametrizeField e.symm

/-- Recover a height-one prime from a closed point in an affine chart. -/
def primeInChart (ht : Transcendental K t) {A : Type u} [CommRing A]
    [IsDedekindDomain A] (j : Spec (CommRingCat.of A) ⟶ glued K t) [IsOpenImmersion j]
    (p : PrimeSpectrum A) (hx : j p ∈ closedPoints (glued K t)) : HeightOneSpectrum A := by
  refine ⟨p.asIdeal, p.isPrime, fun bot => ?_⟩
  apply (ofGenerator K t ht).closed_ne_generic ⟨j p, hx⟩
  have eq : (p : Spec (CommRingCat.of A)) = genericPoint (Spec (CommRingCat.of A)) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext bot
  exact (congrArg j eq).trans (genericPoint_eq_of_isOpenImmersion j)

/-- Height-one prime determined by a closed point of the finite chart. -/
def primeOfι₀ (ht : Transcendental K t) (p : X₀ K t)
    (hx : (ι₀ K t).base p ∈ closedPoints (glued K t)) : HeightOneSpectrum (chartRing K {t}) :=
  primeInChart K t ht (ι₀ K t) p hx

/-- Height-one prime determined by a closed point on the chart at infinity. -/
def primeOfιInf (ht : Transcendental K t) (p : XInf K t)
    (hx : (ιInf K t).base p ∈ closedPoints (glued K t)) : HeightOneSpectrum (chartRing K {t⁻¹}) :=
  primeInChart K t ht (ιInf K t) p hx

@[simp] theorem primeOfι₀_asIdeal (ht : Transcendental K t) (p : X₀ K t) (hx) :
    (primeOfι₀ K t ht p hx).asIdeal = p.asIdeal := rfl

@[simp] theorem primeOfιInf_asIdeal (ht : Transcendental K t) (p : XInf K t) (hx) :
    (primeOfιInf K t ht p hx).asIdeal = p.asIdeal := rfl

/-- The place corresponding to a closed point on the glued curve. -/
abbrev gluedPlaceOfPoint (ht : Transcendental K t) : closedPoints (glued K t) → Place K L :=
  (ofGenerator K t ht).placeOfPoint

/-- A centre in either affine chart gives its original height-one valuation:
both valuation rings consist of fractions with denominator away from the point. -/
private theorem placeOnChart (ht : Transcendental K t)
    (A : Subalgebra K L) [IsDedekindDomain A] [IsFractionRing A L]
    (i : A →ₐ[K] chartRing K {t, t⁻¹}) (hi : ∀ a : A, (i a : L) = a)
    (j : Spec (CommRingCat.of A) ⟶ glued K t) [IsOpenImmersion j]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom i.toRingHom))]
    (comm : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ j = ιU K t)
    (p : Spec (CommRingCat.of A)) (v : HeightOneSpectrum A) (hv : v.asIdeal = p.asIdeal)
    (x : closedPoints (glued K t)) (hx : j.base p = x.val) :
    gluedPlaceOfPoint K t ht x = Place.ofHeightOneSpectrum v := by
  have image : ((gluedFunctionFieldEquiv K t).symm.toRingHom.comp
      (algebraMap ((glued K t).presheaf.stalk x.val) (glued K t).functionField)).range =
        (gluedPlaceOfPoint K t ht x).toValuationSubring.toSubring :=
    (ofGenerator K t ht).range_stalk_eq x
  apply Place.ext
  rw [Place.ofHeightOneSpectrum_toValuationSubring,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  apply SetLike.ext'
  change ((gluedPlaceOfPoint K t ht x).toValuationSubring.toSubring : Set L) =
    (v.valuationSubringAtPrime L).toSubring
  rw [← image, ← hx, HeightOneSpectrum.valuationSubringAtPrime_toSubring]
  erw [range_ffEquiv_symm_comp_algebraMap_stalk K t A i hi j comm p]
  ext y
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, b, show b ∉ v.asIdeal by rwa [hv], rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, b, by rw [← hv]; exact hb, rfl⟩

theorem gluedPlaceOfPoint_ι₀ (ht : Transcendental K t) (x₀ : X₀ K t)
    (hx : (ι₀ K t).base x₀ ∈ closedPoints (glued K t)) :
    gluedPlaceOfPoint K t ht ⟨(ι₀ K t).base x₀, hx⟩ =
      Place.ofHeightOneSpectrum (K := K) (primeOfι₀ K t ht x₀ hx) :=
  placeOnChart K t ht (chartRing K {t}) (incl₀ K t) (fun _ => rfl)
    (ι₀ K t) rfl x₀ (primeOfι₀ K t ht x₀ hx) rfl _ rfl

theorem gluedPlaceOfPoint_ιInf (ht : Transcendental K t) (x : closedPoints (glued K t))
    (xi : XInf K t)
    (hxi : (ιInf K t).base xi = x.val) :
    gluedPlaceOfPoint K t ht x =
      Place.ofHeightOneSpectrum (K := K)
        (primeOfιInf K t ht xi (by rw [hxi]; exact x.property)) :=
  placeOnChart K t ht (chartRing K {t⁻¹}) (inclInf K t) (fun _ => rfl)
    (ιInf K t) (glue_condition K t).symm xi
    (primeOfιInf K t ht xi (by rw [hxi]; exact x.property)) rfl x hxi

end Packaging

/-- A finite extension of the rational function field inherits a finite
coordinate by transport of the equality K(X) = K⟮X⟯. -/
theorem nonempty_body (K L : Type u) [Field K] [CharZero K] [Field L]
    [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    [FiniteDimensional (RatFunc K) L] : Nonempty (CurveModel K L) := by
  let z := algebraMap (RatFunc K) L RatFunc.X
  have hz : Transcendental K z :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) L).injective).mpr
      RatFunc.transcendental_X
  have : FiniteDimensional K⟮z⟯ L := by
    apply finiteDimensional_adjoin_algebraMap (L := K) (F' := L) (RatFunc.X : RatFunc K)
    rw [RatFunc.adjoin_X]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  have : FiniteDimensional K⟮z⁻¹⟯ L :=
    finiteDimensional_adjoin_of_transcendental z (transcendental_inv K z hz)
  have : Fact (z ≠ 0) := ⟨fun eq => hz (eq ▸ isAlgebraic_zero)⟩
  exact ⟨ofGenerator K z hz⟩

end CurveModel

end AlgebraicCurve

end
