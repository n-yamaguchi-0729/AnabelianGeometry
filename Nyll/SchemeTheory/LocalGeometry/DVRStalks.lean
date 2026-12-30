/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.PuncturedDVR
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import StacksFrontier.RingTheory.Smooth.Normal
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import StacksFrontier.RingTheory.Smooth.RegularRing
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import Nyll.SchemeTheory.LocalGeometry.SmoothRegularStalks
import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.CommonAffineOpenOfDimensionOnePoints
public import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.MemSubMemNonunits
import StacksFrontier.RingTheory.DiscreteValuationRing.BaseChangeClosure

/-!
# Stalks and affine neighborhoods over a discrete valuation ring

Codimension-one points, smooth special-fibre stalks, specialization localizations,
and simultaneous affine neighborhoods of finitely many DVR points.
-/

@[expose] public section

namespace SchemeTheory.DVRStalks.CodimensionOne

universe u

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace IsLocalRing

/-- A specialization chain ending in a point of local dimension at most one
can have only one strict step. -/
private theorem no_middle {X : Scheme.{u}} {x y z : X}
    (hx : ringKrullDim (X.presheaf.stalk x) ≤ 1) (zy : z ⤳ y) (yx : y ⤳ x)
    (ne : z ≠ y) : y = x := by
  obtain ⟨q, rfl⟩ : y ∈ Set.range (X.fromSpecStalk x).base := by
    rw [Scheme.range_fromSpecStalk]
    exact yx
  obtain ⟨p, rfl⟩ : z ∈ Set.range (X.fromSpecStalk x).base := by
    rw [Scheme.range_fromSpecStalk]
    exact zy.trans yx
  have pq : p ⤳ q := (X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.mp zy
  have le : p.asIdeal ≤ q.asIdeal :=
    (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr ((PrimeSpectrum.le_iff_specializes _ _).mpr pq)
  have dim : Ring.KrullDimLE 1 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr hx
  rcases Ring.krullDimLE_one_iff.mp dim q.asIdeal q.isPrime with minimal | maximal
  · have eq : p = q := PrimeSpectrum.ext
      (le_antisymm le (minimal.2 ⟨p.isPrime, bot_le⟩ le))
    exact (ne (congrArg (X.fromSpecStalk x).base eq)).elim
  · have eq : q = closedPoint (X.presheaf.stalk x) :=
      PrimeSpectrum.ext (eq_maximalIdeal maximal)
    rw [eq, Scheme.fromSpecStalk_closedPoint]

theorem _root_.AlgebraicGeometry.mem_of_ringKrullDim_stalk_le_one_of_isDiscreteValuationRing
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Flat t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
      x.val ∈ V)
    (x : T) (hx : ringKrullDim (T.presheaf.stalk x) ≤ 1) : x ∈ V := by
  by_cases closed : t x = closedPoint R
  · let F : Set T := t ⁻¹' {closedPoint R}
    have hf : IsClosed F := (isClosed_singleton_closedPoint R).preimage t.continuous
    have : QuasiSober F := hf.isClosedEmbedding_subtypeVal.quasiSober
    let v : F := ⟨x, closed⟩
    let C : irreducibleComponents F :=
      ⟨irreducibleComponent v, irreducibleComponent_mem_irreducibleComponents v⟩
    let y := (genericPoints.ofComponent C).val
    have gen : IsGenericPoint y C.val := genericPoints.isGenericPoint_ofComponent C
    let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    have specializes : (η : Spec (.of R)) ⤳ t.base y.val :=
      (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
    obtain ⟨z, hz, image⟩ := Flat.generalizingMap t specializes
    have ne : z ≠ y.val := by
      intro eq
      have equality : η = closedPoint R := image.symm.trans ((congrArg t.base eq).trans y.property)
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
      have mem : π ∈ η.asIdeal := by
        rw [equality]
        exact (mem_maximalIdeal _).mpr hπ.not_isUnit
      exact hπ.ne_zero mem
    have eq := no_middle hx hz
      ((gen.specializes mem_irreducibleComponent).map continuous_subtypeVal) ne
    obtain ⟨w, hw, inside⟩ := hVs C.val C.property
    exact eq ▸ ((gen.specializes hw).map continuous_subtypeVal).mem_open V.isOpen inside
  · exact hVη x closed

end SchemeTheory.DVRStalks.CodimensionOne

namespace AlgebraicGeometry

universe u

open CategoryTheory IsLocalRing

/-- Flat local maps of stalks are faithfully flat and hence injective. -/
theorem injective_flat_stalk {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] (p : X) :
    Function.Injective (f.stalkMap p).hom := by
  let A := S.presheaf.stalk (f p)
  let B := X.presheaf.stalk p
  let : Algebra A B := (f.stalkMap p).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap p).hom)
  have : Module.Flat A B := Flat.stalkMap f p
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A B

private theorem prime_fibre {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (p : X) :
    (Ideal.map (f.stalkMap p).hom (maximalIdeal (S.presheaf.stalk (f p)))).IsPrime := by
  have hs : Smooth (f.fiberToSpecResidueField (f p)) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField (f p))) inferInstance
  have : IsDomain ((f.fiber (f p)).presheaf.stalk (f.asFiber p)) :=
    (by
      exact (@Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field
        (S.residueField (f p)) _ _ (f.fiberToSpecResidueField (f p)) hs (f.asFiber p)).1)
  let e := quotientStalkEquivFiberStalk f p
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (e.injective.isDomain e.toRingHom)

/-- At the closed point the structure homomorphism factors through the base
stalk by a bijective germ. -/
private theorem closedPointStalkFactor {R : Type u} [CommRing R] [IsLocalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) (p : Y) (hp : f p = closedPoint R)
    [Algebra R (Y.presheaf.stalk p)]
    (halg : Y.fromSpecStalk p ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk p)))) :
    ∃ i : R →+* (Spec (.of R)).presheaf.stalk (f p), Function.Bijective i ∧
      algebraMap R (Y.presheaf.stalk p) = (f.stalkMap p).hom.comp i := by
  let S := Spec (CommRingCat.of R)
  let germ (x : S) : CommRingCat.of R ⟶ S.presheaf.stalk x :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ S.presheaf.germ ⊤ x trivial
  have iso : IsIso (germ (f p)) := by
    change f p = closedPoint R at hp
    rw [hp]
    unfold germ
    rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
    infer_instance
  have bij := ConcreteCategory.bijective_of_isIso (germ (f p))
  have factor : algebraMap R (Y.presheaf.stalk p) =
      (f.stalkMap p).hom.comp (germ (f p)).hom := by
    have eq : CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk p)) =
        germ (f p) ≫ f.stalkMap p := by
      apply Spec.map_injective
      rw [← halg, Spec.map_comp, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq]
    exact congrArg CommRingCat.Hom.hom eq
  exact ⟨(germ (f p)).hom, bij, factor⟩

/-- A flat chart over a local ring embeds the base into every special-fibre stalk. -/
theorem Flat.injective_stalk_of_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Flat f] (p : Y) (hp : f p = closedPoint R)
    [Algebra R (Y.presheaf.stalk p)]
    (halg : Y.fromSpecStalk p ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk p)))) :
    Function.Injective (algebraMap R (Y.presheaf.stalk p)) := by
  obtain ⟨i, bij, factor⟩ := closedPointStalkFactor f p hp halg
  rw [factor]
  exact (injective_flat_stalk f p).comp bij.injective

theorem Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (p : Y) (hp : f.base p = IsLocalRing.closedPoint R)
    [Algebra R (Y.presheaf.stalk p)]
    (halg : Y.fromSpecStalk p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk
      p)))) :
    algebraMap R (Y.presheaf.stalk p) ϖ ≠ 0 ∧
      (Ideal.span {algebraMap R (Y.presheaf.stalk p) ϖ}).IsPrime := by
  constructor
  · have nonzero : ϖ ≠ 0 := by
      intro zero
      apply IsDiscreteValuationRing.not_a_field R
      rw [hϖ, zero, Ideal.span_singleton_eq_bot]
    intro zero
    apply nonzero
    apply Flat.injective_stalk_of_closedPoint f p hp halg
    exact zero.trans (map_zero _).symm
  · obtain ⟨i, bij, factor⟩ := closedPointStalkFactor f p hp halg
    have prime := prime_fibre f p
    rw [← map_maximalIdeal_of_surjective i bij.surjective, hϖ, Ideal.map_map, Ideal.map_span,
      Set.image_singleton, ← factor] at prime
    exact prime

end AlgebraicGeometry

namespace SchemeTheory.DVRStalks.BirationalFractionFields

open CategoryTheory AlgebraicGeometry

universe u

private theorem regular_denominators {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Nontrivial B] [Algebra A B] (D : Submonoid A)
    [IsLocalization D B] : D ≤ nonZeroDivisors A := by
  intro d hd
  exact mem_nonZeroDivisors_of_ne_zero fun eq =>
    (IsLocalization.map_units B (⟨d, hd⟩ : D)).ne_zero
      ((congrArg (algebraMap A B) eq).trans (map_zero _))

namespace Localizations

theorem isFractionRing_of_localization_iso
    {R S R' S' : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [CommRing R'] [CommRing S'] [Nontrivial S'] [Algebra R R'] (M : Submonoid R) [IsLocalization M
      R']
    (φ : R →+* S) (β : S →+* S') (hβ : Function.Injective β) (e : R' ≃+* S')
    (he : ∀ r, e (algebraMap R R' r) = β (φ r)) :
    let : Algebra R (FractionRing S) := ((algebraMap S (FractionRing S)).comp φ).toAlgebra
    IsFractionRing R (FractionRing S) := by
  intro algebra
  have : Nontrivial R' := e.symm.injective.nontrivial
  have regular := regular_denominators (B := R') M
  have inj : Function.Injective φ := by
    intro x y h
    apply IsLocalization.injective R' regular
    apply e.injective
    rw [he, he, h]
  have : FaithfulSMul R (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective R (FractionRing S)).mpr
      ((IsFractionRing.injective S (FractionRing S)).comp inj)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := S) z
  let pair : Bool → S := fun i => if i then x else y
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun i => e.symm (β (pair i)))
  choose r hr using hd
  have scale (i) : φ (r i) = φ d.val * pair i := by
    apply hβ
    have eq : algebraMap R R' (r i) = algebraMap R R' d.val * e.symm (β (pair i)) := by
      rw [← Algebra.smul_def]
      exact hr i
    rw [map_mul, ← he, ← he, eq, map_mul, RingEquiv.apply_symm_apply]
  have nz : algebraMap S (FractionRing S) (φ d.val) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr
      ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero (regular d.property)))
  refine ⟨r true, r false, ?_⟩
  change _ = algebraMap S (FractionRing S) (φ (r true)) /
    algebraMap S (FractionRing S) (φ (r false))
  rw [scale, scale, map_mul, map_mul, mul_div_mul_left _ _ nz]
  rfl

end Localizations

private lemma stalkIsoOfOpen {U W V : Scheme.{u}} (v : U ⟶ W) (i : V ⟶ U)
    [hi : IsOpenImmersion i]
    [h : IsOpenImmersion (i ≫ v)] (y : V) : IsIso (v.stalkMap (i y)) := by
  have : IsIso (v.stalkMap (i y) ≫ i.stalkMap y) := by
    rw [← Scheme.Hom.stalkMap_comp i v y]
    exact (IsOpenImmersion.iff_isIso_stalkMap.mp h).2 y
  have : IsIso (i.stalkMap y) := (IsOpenImmersion.iff_isIso_stalkMap.mp
    hi).2 y
  exact IsIso.of_isIso_comp_right _ (i.stalkMap y)

theorem _root_.AlgebraicGeometry.isFractionRing_stalk_fractionRing_stalk_of_isOpenImmersion_restrict
    {U W : Scheme.{u}} (v : U ⟶ W) (u : U)
    [IsDomain (U.presheaf.stalk u)] [IsDomain (W.presheaf.stalk (v.base u))]
    (U' : U.Opens) [IsOpenImmersion (U'.ι ≫ v)] (hU' : ∃ x : U, x ∈ U' ∧ x ⤳ u) :
    let : Algebra (W.presheaf.stalk (v.base u)) (FractionRing (U.presheaf.stalk u)) :=
      ((algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))).comp (v.stalkMap
        u).hom).toAlgebra
    IsFractionRing (W.presheaf.stalk (v.base u)) (FractionRing (U.presheaf.stalk u)) := by
  intro algebra
  obtain ⟨x, mem, h⟩ := hU'
  let y : U' := ⟨x, mem⟩
  have iso : IsIso (v.stalkMap x) := stalkIsoOfOpen v U'.ι y
  have hv := h.map v.continuous
  let : Algebra (U.presheaf.stalk u) (U.presheaf.stalk x) :=
    (U.presheaf.stalkSpecializes h).hom.toAlgebra
  let : Algebra (W.presheaf.stalk (v u)) (W.presheaf.stalk (v x)) :=
    (W.presheaf.stalkSpecializes hv).hom.toAlgebra
  have source := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes (X := U) h
  have target := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes (X := W) hv
  let A := U.presheaf.stalk u
  let B := W.presheaf.stalk (v u)
  let P := ((IsLocalRing.maximalIdeal (U.presheaf.stalk x)).under A).primeCompl
  let Q := ((IsLocalRing.maximalIdeal (W.presheaf.stalk (v x))).under B).primeCompl
  have : IsLocalization P (U.presheaf.stalk x) := source
  have : IsLocalization Q (W.presheaf.stalk (v x)) := target
  refine Localizations.isFractionRing_of_localization_iso Q (v.stalkMap u).hom
    (U.presheaf.stalkSpecializes h).hom
    (IsLocalization.injective (U.presheaf.stalk x)
      (regular_denominators (B := U.presheaf.stalk x) P))
    (asIso (v.stalkMap x)).commRingCatIsoToRingEquiv ?_
  exact fun r => congrArg (fun g => g.hom r) (Scheme.Hom.stalkSpecializes_stalkMap v x u h)

end SchemeTheory.DVRStalks.BirationalFractionFields

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

theorem exists_isAffineOpen_forall_mem_of_isDiscreteValuationRing_stalk
    {R : Type u} [CommRing R] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [IsSeparated f]
    (S : Finset X) (hS : ∀ x ∈ S, IsDiscreteValuationRing (X.presheaf.stalk x)) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have dvr (x : S) : IsDiscreteValuationRing (X.presheaf.stalk x.val) := hS x.val x.property
  obtain ⟨U, affine, covers⟩ :=
    exists_isAffineOpen_containing_of_stalk_krullDimLE_one X (Subtype.val : S → X)
      (fun x => by
        have := dvr x
        infer_instance)
      (fun x => by
        have := dvr x
        infer_instance)
  exact ⟨U, affine, fun x hx => covers ⟨x, hx⟩⟩

end AlgebraicGeometry

namespace NeronModelInfra

universe u v

open AlgebraicGeometry CategoryTheory

theorem isLocalizationAway_of_irreducible {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K :=
  IsDiscreteValuationRing.isLocalization_away_of_ne_zero_of_not_isUnit R K hϖ.ne_zero hϖ.not_isUnit

section

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

instance isOpenImmersion_specGenericFibreInclusion :
    IsOpenImmersion (specGenericFibreInclusion R K) := by
  rw [specGenericFibreInclusion_eq]
  exact Scheme.isOpenImmersion_SpecMap_fractionField_of_dvr R K

theorem range_specGenericFibreInclusion_eq_basicOpen {ϖ : R} (hϖ : Irreducible ϖ) :
    Set.range (specGenericFibreInclusion R K).base =
      (PrimeSpectrum.basicOpen ϖ : Set (PrimeSpectrum R)) := by
  rw [← Scheme.puncturedSpectrumOpen_eq_basicOpen_of_uniformizer R hϖ,
    specGenericFibreInclusion_eq]
  exact Scheme.range_SpecMap_fractionField_of_dvr R K

theorem mono_specGenericFibreInclusion_of_dvr : Mono (specGenericFibreInclusion R K) :=
  inferInstance

theorem flat_specGenericFibreInclusion_of_dvr : Flat (specGenericFibreInclusion R K) :=
  inferInstance

theorem not_isIso_specGenericFibreInclusion_of_dvr :
    ¬ IsIso (specGenericFibreInclusion R K) := by
  rw [specGenericFibreInclusion_eq]
  intro iso
  have hit : IsLocalRing.closedPoint R ∈ Set.range (Spec.map (CommRingCat.ofHom
    (algebraMap R K))) :=
    (Spec.map (CommRingCat.ofHom (algebraMap R K))).surjective _
  rw [Scheme.range_SpecMap_fractionField_of_dvr] at hit
  exact (Scheme.mem_puncturedSpectrumOpen_iff R _).mp hit rfl

end

instance isLocalizationAway_uniformizer_zp (p : ℕ) [Fact p.Prime] :
    IsLocalization.Away (p : ℤ_[p]) ℚ_[p] :=
  isLocalizationAway_of_irreducible _ (PadicInt.irreducible_p (p := p))

theorem not_isIso_specGenericFibreInclusion_zp (p : ℕ) [Fact p.Prime] :
    ¬ IsIso (specGenericFibreInclusion ℤ_[p] ℚ_[p]) :=
  not_isIso_specGenericFibreInclusion_of_dvr _ _

theorem isLocalizationAway_uniformizer_three : IsLocalization.Away (3 : ℤ_[3]) ℚ_[3] :=
  inferInstanceAs (IsLocalization.Away ((3 : ℕ) : ℤ_[3]) ℚ_[3])

theorem not_isIso_specGenericFibreInclusion_three :
    ¬ IsIso (specGenericFibreInclusion ℤ_[3] ℚ_[3]) :=
  not_isIso_specGenericFibreInclusion_of_dvr _ _

end NeronModelInfra

namespace AlgebraicGeometry

open CategoryTheory

universe u

theorem Smooth.isRegularLocalRing_stalk_of_isDiscreteValuationRing
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] (x : T) :
    IsRegularLocalRing (T.presheaf.stalk x) :=
  Smooth.isRegularLocalRing_stalk_over_spec t x

end AlgebraicGeometry
