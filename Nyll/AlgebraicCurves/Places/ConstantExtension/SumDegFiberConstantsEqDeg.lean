/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ForgetConstantsRestrictEq
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.Places.Residue.ResidueFieldEqCompositum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Tower
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameMultiplicativeGroup.CoverFieldTheory
import StacksFrontier.FieldTheory.PerfectCoreSeparable
import StacksFrontier.NumberTheory.BombieriStepanov.ConstantExtension
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantReindex
import Nyll.AlgebraicCurves.Places.Orders.PrescribedOrders
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Degrees of a fiber after extending constants

For a finite extension, apply the fundamental identity to degrees and
cancel the degree of the constant field. In general, choose one finite
layer distinguishing the places and accounting for all the coefficients
of the residue generators' minimal polynomials. These properties persist
on every larger layer, so the two finite choices can be combined.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none

open AlgebraicCurve IntermediateField Polynomial
open AlgebraicCurves.Places.Proofs.PlaceExistsForgetConstants
open AlgebraicCurves.Places.Proofs.PlaceResidueFieldCompositum.AlgebraicCurve.Place

namespace ProofAuxWs12
namespace ConstFieldDeg

section Generic

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

theorem finiteType_of_adjoin_range_eq_top [FiniteDimensional K K']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) :
    Algebra.FiniteType F F' := by
  let M := IntermediateField.adjoin F (Set.range (algebraMap K' F'))
  have : FiniteDimensional F M :=
    AlgebraicGeometry.TameMultiplicativeGroup.finiteDimensional_adjoin_range
      (E := F) (IsScalarTower.toAlgHom K K' F')
  have onto : Function.Surjective M.val := by
    intro x
    have mem : x ∈ M := by
      unfold M
      rw [IntermediateField.adjoin_eq_top_of_algebra F _ hgen]
      exact IntermediateField.mem_top
    exact ⟨⟨x, mem⟩, rfl⟩
  exact Algebra.FiniteType.of_surjective M.val onto

theorem isSeparable_algebraMap [Algebra.IsSeparable K K'] (k : K') :
    IsSeparable K (algebraMap K' F' k) := by
  let i := IsScalarTower.toAlgHom K K' F'
  exact IsSeparable.map i i.injective (Algebra.IsSeparable.isSeparable K k)

theorem isSeparable_of_adjoin_range_eq_top [Algebra.IsSeparable K K']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) :
    Algebra.IsSeparable F F' := by
  exact _root_.isSeparable_of_adjoin_range_of_isSeparable (K := K) hgen

theorem simpleRank {k L : Type*} [Field k] [Field L] [Algebra k L]
    (x : L) (h : IsIntegral k x) (gen : k⟮x⟯ = ⊤) :
    Module.finrank k L = (minpoly k x).natDegree := by
  have eq := IntermediateField.adjoin.finrank h
  rwa [gen, IntermediateField.finrank_top'] at eq

theorem finrank_eq_finrank [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) :
    Module.finrank F F' = Module.finrank K K' := by
  obtain ⟨a, gen⟩ := Field.exists_primitive_element K K'
  let b := algebraMap K' F' a
  have ia : IsIntegral K a := IsIntegral.of_finite K a
  have ib : IsIntegral K b := ia.map (IsScalarTower.toAlgHom K K' F')
  have top : F⟮b⟯ = ⊤ := by
    apply top_unique
    rw [← IntermediateField.adjoin_eq_top_of_algebra F _ hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, rfl⟩
    apply ResidueCompositumAux.algebraMap_mem_adjoin_of_mem_adjoin (K := K) (α := a)
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ia.isAlgebraic,
      gen, IntermediateField.top_toSubalgebra]
    exact Algebra.mem_top
  rw [simpleRank b ib.tower_top top, simpleRank a ia gen,
    S12CT.minpoly_eq_map_of_constants hconst ib, Polynomial.natDegree_map,
    show minpoly K b = minpoly K a from minpoly.algebraMap_eq (algebraMap K' F').injective a]

end Generic

section Key

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

theorem hasPrincipalDivisors_forget [FiniteDimensional K K'] [HasPrincipalDivisors K' F'] :
    HasPrincipalDivisors K F' := by
  exact FunctionField.hasPrincipalDivisors_of_extendedConstants K K' F'

theorem sum_deg_fiberConstants_eq [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    [Algebra.IsIntegral F F'] [HasPrincipalDivisors K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) (v : Place K F) :
    ∑ W ∈ Place.fiberConstants K' F' v, (W.deg : ℤ) = v.deg := by
  have : Algebra.FiniteType F F' := finiteType_of_adjoin_range_eq_top (K := K) hgen
  have : FiniteDimensional F F' := Algebra.IsIntegral.finite
  have : Algebra.IsSeparable F F' := isSeparable_of_adjoin_range_eq_top (K := K) hgen
  have : HasPrincipalDivisors K F' := hasPrincipalDivisors_forget (K := K) (K' := K')
  have : SumRamificationInertia K F F' := ⟨fun u => u.sum_ramificationIndex_mul_inertiaDeg⟩
  let e := Place.constantFieldEquiv K K' (F' := F')
  have nz : (Module.finrank K K' : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := K')).ne'
  apply mul_left_cancel₀ nz
  rw [Finset.mul_sum, ← finrank_eq_finrank (K := K) hgen hconst,
    ← FundamentalIdentity.sum_ramificationIndex_mul_deg (F' := F') v]
  symm
  refine Finset.sum_equiv e ?_ ?_
  · intro w
    rw [Place.mem_fiber, Place.mem_fiberConstants]
    rfl
  · intro w _
    have unram : w.ramificationIndex F = 1 :=
      Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension hgen hconst (e w)
    rw [unram, Nat.cast_one, one_mul, finrank_eq_finrank (K := K) hgen hconst]
    exact_mod_cast Place.deg_forgetConstants (K := K) (e w)

end Key

end ProofAuxWs12.ConstFieldDeg

namespace ProofAuxWs12
namespace Descent
open AlgebraicCurve

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

variable (F F') in
/-- The intermediate constant extension inside the ambient field. -/
def FK (K₁ : IntermediateField K K') : IntermediateField F F' :=
  IntermediateField.adjoin F (algebraMap K' F' '' (K₁ : Set K'))

variable (K₁ : IntermediateField K K')

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem algebraMap_mem_FK (k : K₁) : algebraMap K' F' (k : K') ∈ FK F F' K₁ :=
  IntermediateField.subset_adjoin F _ ⟨k.val, k.property, rfl⟩

variable (F F') in
/-- The inclusion of the intermediate constants. -/
def toFK : K₁ →+* FK F F' K₁ :=
  (algebraMap K₁ F').codRestrict (FK F F' K₁).toSubring (algebraMap_mem_FK K₁)

noncomputable scoped instance algKFK : Algebra K₁ (FK F F' K₁) := (toFK F F' K₁).toAlgebra

scoped instance towerKFKF' : IsScalarTower K (FK F F' K₁) F' :=
  S12CT.instIsScalarTowerIntermediateFieldBase (FK F F' K₁)

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem algebraMap_FK_apply (k : K₁) : ((algebraMap K₁ (FK F F' K₁) k : FK F F' K₁) : F') =
  algebraMap K' F' (k : K') := rfl

scoped instance towerKK1FK : IsScalarTower K K₁ (FK F F' K₁) :=
  IsScalarTower.of_algebraMap_eq fun k =>
    Subtype.ext (IsScalarTower.algebraMap_apply K K' F' k)

omit [Algebra K F'] [IsScalarTower K K' F'] in
theorem algebraMap_K1_F' (k : K₁) : algebraMap K₁ F' k = algebraMap K' F' (k : K') := rfl

scoped instance towerK1FKF' : IsScalarTower K₁ (FK F F' K₁) F' :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem FK_mono {K₁ K₂ : IntermediateField K K'} (h : K₁ ≤ K₂) : FK F F' K₁ ≤ FK F F' K₂ :=
  IntermediateField.adjoin.mono F _ _ (Set.image_mono h)

theorem isAlgebraic_of_mem_image [Algebra.IsAlgebraic K K'] {x : F'}
    (hx : x ∈ algebraMap K' F' '' (K₁ : Set K')) : IsAlgebraic F x := by
  obtain ⟨a, _, rfl⟩ := hx
  exact (ResidueCompositumAux.isIntegral_algebraMap_of_isIntegral (F := F) (F' := F')
    (Algebra.IsIntegral.isIntegral (R := K) a)).isAlgebraic

theorem FK_toSubalgebra [Algebra.IsAlgebraic K K'] :
    (FK F F' K₁).toSubalgebra = Algebra.adjoin F (algebraMap K' F' '' (K₁ : Set K')) :=
  IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun _ hx => isAlgebraic_of_mem_image K₁ hx)

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
private theorem constantsRange :
    Set.range (algebraMap K₁ F') = algebraMap K' F' '' (K₁ : Set K') := by
  change Set.range (fun a : K₁ => algebraMap K' F' (a : K')) = _
  rw [Set.range_comp', Subtype.range_coe]

theorem adjoin_range_FK_eq_top [Algebra.IsAlgebraic K K'] :
    Algebra.adjoin F (Set.range (algebraMap K₁ (FK F F' K₁))) = ⊤ := by
  let M := FK F F' K₁
  apply Subalgebra.map_injective (f := M.val) Subtype.val_injective
  rw [← Algebra.adjoin_image, Algebra.map_top, IntermediateField.range_val,
    FK_toSubalgebra, ← constantsRange K₁]
  exact congrArg (Algebra.adjoin F) (Set.range_comp M.val (algebraMap K₁ M)).symm

scoped instance isIntegral_FK_top [Algebra.IsIntegral F F'] : Algebra.IsIntegral (FK F F' K₁) F' :=
  Algebra.IsIntegral.tower_top (R := F)

scoped instance isIntegral_FK_bot [Algebra.IsIntegral F F'] : Algebra.IsIntegral F (FK F F' K₁) :=
  Algebra.IsIntegral.of_injective (FK F F' K₁).val Subtype.val_injective

variable (F F') in
/-- Restriction of places to an intermediate constant extension. -/
noncomputable def res [Algebra.IsIntegral F F'] (W : Place K' F') : Place K₁ (FK F F' K₁) :=
  Place.restrict (FK F F' K₁) (W.forgetConstants (K := K₁))

section Fibres

variable [Algebra.IsIntegral F F']

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem res_toValuationSubring (W : Place K' F') :
    (res F F' K₁ W).toValuationSubring
      = W.toValuationSubring.comap (algebraMap (FK F F' K₁) F') := rfl

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem mem_res_iff (W : Place K' F') (x : FK F F' K₁) :
    x ∈ (res F F' K₁ W).toValuationSubring ↔ (x : F') ∈ W.toValuationSubring := Iff.rfl

theorem restrictConstants_res (W : Place K' F') :
    (res F F' K₁ W).restrictConstants F (K := K) = W.restrictConstants F (K := K) := by
  exact Place.ext rfl

variable (F F') in
/-- Places lying above a fixed base place. -/
noncomputable def fiberSet (v : Place K F) : Set (Place K₁ (FK F F' K₁)) :=
  (Place.restrictConstants F (K := K)) ⁻¹' {v}

theorem mem_fiberSet {v : Place K F} {U : Place K₁ (FK F F' K₁)} :
    U ∈ fiberSet F F' K₁ v ↔ U.restrictConstants F (K := K) = v := Iff.rfl

theorem mapsTo_res [HasPrincipalDivisors K' F'] (v : Place K F) :
    Set.MapsTo (res F F' K₁) ↑(Place.fiberConstants K' F' v) (fiberSet F F' K₁ v) := by
  exact fun W hW => (restrictConstants_res K₁ W).trans (Place.mem_fiberConstants.mp hW)

theorem surjOn_res [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [HasPrincipalDivisors K'
  F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) (v : Place K F) :
    Set.SurjOn (res F F' K₁) ↑(Place.fiberConstants K' F' v) (fiberSet F F' K₁ v) := by
  intro U hU
  obtain ⟨W, eq⟩ := Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
    hgen hconst (M := FK F F' K₁) (U.forgetConstants (K := K))
  have h : res F F' K₁ W = U := by
    have e := congrArg Place.toValuationSubring eq
    exact Place.ext e
  subst U
  exact ⟨W, Place.mem_fiberConstants.mpr ((restrictConstants_res K₁ W).symm.trans hU), rfl⟩

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] in
theorem exists_fd_mem_FK [Algebra.IsAlgebraic K K']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) (f : F') :
    ∃ K₀ : IntermediateField K K', FiniteDimensional K K₀ ∧ f ∈ FK F F' K₀ := by
  have mem : f ∈ Algebra.adjoin F (Set.range (algebraMap K' F')) :=
    hgen.symm ▸ (show f ∈ (⊤ : Subalgebra F F') from Algebra.mem_top)
  obtain ⟨S, hs⟩ := ResidueCompositumAux.finiteConstantSupport mem
  let C := IntermediateField.adjoin K (S : Set K')
  have : FiniteDimensional K C := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral (R := K) x)
  have incl : Algebra.adjoin F (algebraMap K' F' '' (S : Set K')) ≤ (FK F F' C).toSubalgebra :=
    Algebra.adjoin_le (Set.Subset.trans (Set.image_mono (IntermediateField.subset_adjoin K _))
      (IntermediateField.subset_adjoin F _))
  exact ⟨C, inferInstance, incl hs⟩

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem exists_fd_separating [Algebra.IsAlgebraic K K']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    {W W' : Place K' F'} (h : W ≠ W') :
    ∃ K₀ : IntermediateField K K', FiniteDimensional K K₀ ∧
      ∀ K₂ : IntermediateField K K', K₀ ≤ K₂ → res F F' K₂ W ≠ res F F' K₂ W' := by
  obtain ⟨a, ha, no⟩ :=
    AlgebraicCurves.Places.Proofs.PlaceExistsAllOrd.AlgebraicCurve.Place.exists_mem_and_not_mem h
  obtain ⟨C, fd, inside⟩ := exists_fd_mem_FK (K := K) hgen a
  refine ⟨C, fd, fun D le eq => no ?_⟩
  let x : FK F F' D := ⟨a, FK_mono le inside⟩
  have mem : x ∈ (res F F' D W).toValuationSubring := ha
  rw [eq] at mem
  exact mem

private theorem commonLayer {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (S : Finset ι) (P : ι → IntermediateField k L → Prop)
    (h : ∀ i, ∃ C : IntermediateField k L, FiniteDimensional k C ∧ ∀ D, C ≤ D → P i D) :
    ∃ C : IntermediateField k L, FiniteDimensional k C ∧ ∀ D, C ≤ D → ∀ i ∈ S, P i D := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, fun _ _ i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i S _ ih =>
    obtain ⟨C, hc, first⟩ := h i
    obtain ⟨B, hb, rest⟩ := ih
    have : FiniteDimensional k C := hc
    have : FiniteDimensional k B := hb
    refine ⟨C ⊔ B, IntermediateField.finiteDimensional_sup C B, ?_⟩
    intro D le j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact first D (le_sup_left.trans le)
    · exact rest D (le_sup_right.trans le) j hj

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem exists_fd_injOn [Algebra.IsAlgebraic K K']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (S : Finset (Place K' F')) :
    ∃ K₁ : IntermediateField K K', FiniteDimensional K K₁ ∧
      ∀ K₂ : IntermediateField K K', K₁ ≤ K₂ → Set.InjOn (res F F' K₂) ↑S := by
  let P (p : Place K' F' × Place K' F') (D : IntermediateField K K') :=
    res F F' D p.1 = res F F' D p.2 → p.1 = p.2
  have each (p : Place K' F' × Place K' F') :
      ∃ C : IntermediateField K K', FiniteDimensional K C ∧ ∀ D, C ≤ D → P p D := by
    by_cases eq : p.1 = p.2
    · exact ⟨⊥, inferInstance, fun _ _ _ => eq⟩
    obtain ⟨C, fd, sep⟩ := exists_fd_separating (K := K) hgen eq
    exact ⟨C, fd, fun D le same => (sep D le same).elim⟩
  obtain ⟨C, fd, test⟩ := commonLayer (S ×ˢ S) P each
  exact ⟨C, fd, fun D le x hx y hy => test D le (x, y) (Finset.mk_mem_product hx hy)⟩

theorem exists_fd_bijOn_res [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K']
    [HasPrincipalDivisors K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) (v : Place K F) :
    ∃ K₁ : IntermediateField K K', FiniteDimensional K K₁ ∧
      ∀ K₂ : IntermediateField K K', K₁ ≤ K₂ →
        Set.BijOn (res F F' K₂) ↑(Place.fiberConstants K' F' v) (fiberSet F F' K₂ v) := by
  obtain ⟨C, fd, inj⟩ := exists_fd_injOn (K := K) hgen (Place.fiberConstants K' F' v)
  refine ⟨C, fd, fun D le => ?_⟩
  exact ⟨mapsTo_res D v, inj D le, surjOn_res D hgen hconst v⟩

end Fibres

section Degrees

variable [Algebra.IsIntegral F F']

/-- The residues of base functions generate the residue field over the constants. -/
def ResGenerated {L E : Type*} [Field L] [Field E] [Algebra L E] (F₀ : Type*) [Field F₀]
    [Algebra F₀ E] (W : Place L E) : Prop :=
  Algebra.adjoin L {x : W.ResidueField |
      ∃ (a : F₀) (h : algebraMap F₀ E a ∈ W.toValuationSubring),
        IsLocalRing.residue W.toValuationSubring ⟨algebraMap F₀ E a, h⟩ = x} = ⊤

omit [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F']
  [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] in
theorem exists_residue_generator (v₀ : Place K F) [FiniteDimensional K v₀.ResidueField]
    [Algebra.IsSeparable K v₀.ResidueField] :
    ∃ (b : F) (_ : b ∈ v₀.toValuationSubring),
      ∀ (v : Place K F), v = v₀ → ∀ (hb : b ∈ v.toValuationSubring),
        IsIntegral K (IsLocalRing.residue v.toValuationSubring ⟨b, hb⟩) ∧
        Algebra.adjoin K {IsLocalRing.residue v.toValuationSubring ⟨b, hb⟩} = ⊤ := by
  obtain ⟨a, gen⟩ := Field.exists_primitive_element K v₀.ResidueField
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective a
  have h := IsIntegral.of_finite K (IsLocalRing.residue _ b)
  have all := congrArg IntermediateField.toSubalgebra gen
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h.isAlgebraic,
    IntermediateField.top_toSubalgebra] at all
  refine ⟨b.val, b.property, ?_⟩
  rintro v rfl _
  exact ⟨h, all⟩

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] [Algebra.IsIntegral F F'] in
theorem deg_eq_natDegree_minpoly {L E : Type*} [Field L] [Field E] [Algebra L E] (W : Place L E)
    (β : W.ResidueField) (hβ : IsIntegral L β) (htop : Algebra.adjoin L {β} = ⊤) :
    W.deg = (minpoly L β).natDegree := by
  exact ConstFieldDeg.simpleRank β hβ (IntermediateField.adjoin_eq_top_of_algebra L _ htop)

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] [Algebra.IsIntegral F F'] in
theorem restrictResidueMap_residue' {L E : Type*} [Field L] [Field E] [Algebra K L] [Algebra L E]
    [Algebra K E] [IsScalarTower K L E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E] (W : Place L E)
    (a : ((W.forgetConstants (K := K)).restrict F).toValuationSubring) :
    (Place.restrictResidueMap F (W.forgetConstants (K := K)) (IsLocalRing.residue _ a) :
        W.ResidueField)
      = IsLocalRing.residue W.toValuationSubring
          ⟨algebraMap F E (a : F), ValuationSubring.mem_comap.mp a.property⟩ :=
  Place.restrictResidueMap_residue (W.forgetConstants (K := K)) a

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] [Algebra.IsIntegral F F'] in
theorem restrictResidueMap_algebraMap {L E : Type*} [Field L] [Field E] [Algebra K L] [Algebra L E]
    [Algebra K E] [IsScalarTower K L E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E] (W : Place L E) (k : K) :
    (Place.restrictResidueMap F (W.forgetConstants (K := K))
        (algebraMap K ((W.forgetConstants (K := K)).restrict F).ResidueField k) : W.ResidueField)
      = algebraMap L W.ResidueField (algebraMap K L k) := by
  let w := W.forgetConstants (K := K)
  have e := (IsScalarTower.algebraMap_apply K (w.restrict F).ResidueField w.ResidueField k).symm
  refine e.trans ?_
  exact congrArg (IsLocalRing.residue W.toValuationSubring)
    (show algebraMap K w.toValuationSubring k =
        algebraMap L W.toValuationSubring (algebraMap K L k) from
      Subtype.ext (IsScalarTower.algebraMap_apply K L E k))

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] [Algebra.IsIntegral F F'] in
theorem isIntegral_restrictResidueMap {L E : Type*} [Field L] [Field E] [Algebra K L] [Algebra L E]
    [Algebra K E] [IsScalarTower K L E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E] (W : Place L E)
    {y : ((W.forgetConstants (K := K)).restrict F).ResidueField} (hy : IsIntegral K y) :
    IsIntegral L (A := W.ResidueField) (Place.restrictResidueMap F (W.forgetConstants (K := K)) y)
      := by
  let : Algebra K W.ResidueField :=
    ((algebraMap L W.ResidueField).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L W.ResidueField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : (W.restrictConstants F (K := K)).ResidueField →ₐ[K] W.ResidueField :=
    { Place.restrictResidueMap F (W.forgetConstants (K := K)) with
      commutes' := restrictResidueMap_algebraMap (K := K) W }
  have hi := RingHom.IsIntegralElem.map hy i.toRingHom
  erw [AlgHom.comp_algebraMap i] at hi
  exact IsIntegral.tower_top (R := K) hi

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] [Algebra.IsIntegral F F'] in
theorem deg_eq_of_resGenerated {L E : Type*} [Field L] [Field E] [Algebra K L] [Algebra L E]
    [Algebra K E] [IsScalarTower K L E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E]
    (W : Place L E) (hRC : ResGenerated F W)
    {b : F} (hb : algebraMap F E b ∈ W.toValuationSubring)
    (hint : IsIntegral K (IsLocalRing.residue
      ((W.forgetConstants (K := K)).restrict F).toValuationSubring ⟨b, hb⟩))
    (hgen : Algebra.adjoin K (Set.singleton (IsLocalRing.residue
      ((W.forgetConstants (K := K)).restrict F).toValuationSubring ⟨b, hb⟩)) = ⊤) :
    IsIntegral L (IsLocalRing.residue W.toValuationSubring ⟨algebraMap F E b, hb⟩) ∧
    W.deg = (minpoly L (IsLocalRing.residue W.toValuationSubring ⟨algebraMap F E b,
      hb⟩)).natDegree := by
  let v := W.restrictConstants F (K := K)
  let x := IsLocalRing.residue v.toValuationSubring (⟨b, hb⟩ : v.toValuationSubring)
  let : Algebra K W.ResidueField :=
    ((algebraMap L W.ResidueField).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L W.ResidueField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : v.ResidueField →ₐ[K] W.ResidueField :=
    { Place.restrictResidueMap F (W.forgetConstants (K := K)) with
      commutes' := restrictResidueMap_algebraMap (K := K) W }
  have rel (a : F) (ha : algebraMap F E a ∈ W.toValuationSubring) :
      i (IsLocalRing.residue v.toValuationSubring ⟨a, ha⟩) =
        IsLocalRing.residue W.toValuationSubring ⟨algebraMap F E a, ha⟩ :=
    restrictResidueMap_residue' (K := K) (F := F) W ⟨a, ha⟩
  let B := Algebra.adjoin L ({i x} : Set W.ResidueField)
  have incl : Algebra.adjoin K {x} ≤ (B.restrictScalars K).comap i :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton L (i x)))
  change Algebra.adjoin K {x} = ⊤ at hgen
  rw [hgen] at incl
  have full : B = ⊤ := by
    apply top_unique
    unfold ResGenerated at hRC
    rw [← hRC]
    apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    have mem : i (IsLocalRing.residue v.toValuationSubring ⟨a, ha⟩) ∈ B := incl Algebra.mem_top
    rw [rel a ha] at mem
    exact mem
  have eq : i x = IsLocalRing.residue W.toValuationSubring ⟨algebraMap F E b, hb⟩ := rel b hb
  rw [← eq]
  have hi := RingHom.IsIntegralElem.map hint i.toRingHom
  erw [AlgHom.comp_algebraMap i] at hi
  have integral : IsIntegral L (i x) := IsIntegral.tower_top (R := K) hi
  exact ⟨integral, deg_eq_natDegree_minpoly W (i x) integral full⟩

private theorem minimalDegree {k L X Y : Type*} [Field k] [Field L] [Field X] [Field Y]
    [Algebra k X] [Algebra k L] [Algebra L Y] (i : X →+* Y)
    (hi : ∀ a, i (algebraMap k X a) = algebraMap L Y (algebraMap k L a))
    {x : X} {y : Y} (eq : i x = y) (hy : IsIntegral L y)
    (hp : minpoly L y ∈ Polynomial.lifts (algebraMap k L)) :
    (minpoly k x).natDegree = (minpoly L y).natDegree := by
  obtain ⟨P, hP, _, mon⟩ := Polynomial.lifts_and_degree_eq_and_monic hp (minpoly.monic hy)
  have irr : Irreducible P := by
    apply mon.isPrimitive.irreducible_of_irreducible_map_of_injective (algebraMap k L).injective
    rw [hP]
    exact minpoly.irreducible hy
  have root : Polynomial.aeval x P = 0 := by
    have comp : i.comp (algebraMap k X) = (algebraMap L Y).comp (algebraMap k L) := RingHom.ext hi
    apply i.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, comp, eq, ← Polynomial.eval₂_map,
      hP, ← Polynomial.aeval_def, minpoly.aeval]
  rw [← minpoly.eq_of_irreducible_of_monic irr root mon, ← hP, Polynomial.natDegree_map]

omit [Algebra K F'] [IsScalarTower K K' F'] [Algebra K F] [IsScalarTower K F F'] in
theorem natDegree_minpoly_res_eq (K₂ : IntermediateField K K') (W : Place K' F') {b : F}
    (hbW : algebraMap F F' b ∈ W.toValuationSubring)
    (hbU : algebraMap F (FK F F' K₂) b ∈ (res F F' K₂ W).toValuationSubring)
    (_hintU : IsIntegral K₂
      (IsLocalRing.residue (res F F' K₂ W).toValuationSubring ⟨algebraMap F (FK F F' K₂) b, hbU⟩))
    (hintW : IsIntegral K' (IsLocalRing.residue W.toValuationSubring ⟨algebraMap F F' b, hbW⟩))
    (hcoeff : ∀ n : ℕ,
      (minpoly K' (IsLocalRing.residue W.toValuationSubring ⟨algebraMap F F' b, hbW⟩)).coeff n ∈
        K₂) :
    (minpoly K₂ (IsLocalRing.residue (res F F' K₂ W).toValuationSubring
        ⟨algebraMap F (FK F F' K₂) b, hbU⟩)).natDegree
      = (minpoly K' (IsLocalRing.residue W.toValuationSubring ⟨algebraMap F F' b, hbW⟩)).natDegree
        := by
  let U := res F F' K₂ W
  let x : U.ResidueField := IsLocalRing.residue U.toValuationSubring
    ⟨algebraMap F (FK F F' K₂) b, hbU⟩
  let i : U.ResidueField →+* W.ResidueField :=
    Place.restrictResidueMap (FK F F' K₂) (W.forgetConstants (K := K₂))
  refine minimalDegree (k := K₂) i
    (restrictResidueMap_algebraMap (K := K₂) (F := FK F F' K₂) W) (x := x) ?_ hintW ?_
  · exact restrictResidueMap_residue' (K := K₂) (F := FK F F' K₂) W ⟨_, hbU⟩
  · rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hcoeff n⟩, rfl⟩

private theorem coefficientField {k L : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] (p : L[X]) :
    ∃ C : IntermediateField k L, FiniteDimensional k C ∧ ∀ n, p.coeff n ∈ C := by
  classical
  let S := p.support.image p.coeff
  refine ⟨IntermediateField.adjoin k (S : Set L), IntermediateField.finiteDimensional_adjoin
    (fun a _ => Algebra.IsIntegral.isIntegral (R := k) a), ?_⟩
  intro n
  by_cases mem : n ∈ p.support
  · exact IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem p.coeff mem)
  rw [Polynomial.notMem_support_iff.mp mem]
  exact zero_mem _

theorem exists_fd_deg_res_eq_one [Algebra.IsAlgebraic K K']
    [∀ v : Place K F, FiniteDimensional K v.ResidueField]
    [∀ v : Place K F, Algebra.IsSeparable K v.ResidueField]
    (hRCW : ∀ W : Place K' F', ResGenerated F W)
    (hRCU : ∀ (K₂ : IntermediateField K K') (U : Place K₂ (FK F F' K₂)), ResGenerated F U)
    (W : Place K' F') :
    ∃ K₁ : IntermediateField K K', FiniteDimensional K K₁ ∧
      ∀ K₂ : IntermediateField K K', K₁ ≤ K₂ → (res F F' K₂ W).deg = W.deg := by
  let v := W.restrictConstants F (K := K)
  obtain ⟨b, hb, primitive⟩ := exists_residue_generator v
  have h := primitive v rfl hb
  have up : algebraMap F F' b ∈ W.toValuationSubring := hb
  obtain ⟨iw, dw⟩ := deg_eq_of_resGenerated (K := K) W (hRCW W) up h.1 h.2
  let y := IsLocalRing.residue W.toValuationSubring (⟨_, up⟩ : W.toValuationSubring)
  obtain ⟨C, fd, coeff⟩ := coefficientField (k := K) (minpoly K' y)
  refine ⟨C, fd, fun D le => ?_⟩
  let U := res F F' D W
  have inU : algebraMap F (FK F F' D) b ∈ U.toValuationSubring := up
  have h' := primitive _ (restrictConstants_res D W) inU
  obtain ⟨iu, du⟩ := deg_eq_of_resGenerated (K := K) U (hRCU D U) inU h'.1 h'.2
  exact du.trans ((natDegree_minpoly_res_eq D W up inU iu iw (fun n => le (coeff n))).trans dw.symm)

theorem exists_fd_deg_res_eq [Algebra.IsAlgebraic K K'] [HasPrincipalDivisors K' F']
    [∀ v : Place K F, FiniteDimensional K v.ResidueField]
    [∀ v : Place K F, Algebra.IsSeparable K v.ResidueField]
    (hRCW : ∀ W : Place K' F', ResGenerated F W)
    (hRCU : ∀ (K₂ : IntermediateField K K') (U : Place K₂ (FK F F' K₂)), ResGenerated F U)
    (v : Place K F) :
    ∃ K₁ : IntermediateField K K', FiniteDimensional K K₁ ∧
      ∀ K₂ : IntermediateField K K', K₁ ≤ K₂ →
        ∀ W ∈ Place.fiberConstants K' F' v, (res F F' K₂ W).deg = W.deg := by
  exact commonLayer (Place.fiberConstants K' F' v)
    (fun W D => (res F F' D W).deg = W.deg)
    (exists_fd_deg_res_eq_one (K := K) hRCW hRCU)

end Degrees

section Bridge

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] in
theorem setOf_residue_eq_range {L E : Type*} [Field L] [Field E] [Algebra K L] [Algebra L E]
    [Algebra K E] [IsScalarTower K L E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E] (W : Place L E) :
    {x : W.ResidueField | ∃ (a : F) (h : algebraMap F E a ∈ W.toValuationSubring),
        IsLocalRing.residue W.toValuationSubring ⟨algebraMap F E a, h⟩ = x}
      = Set.range (Place.restrictResidueMap F (W.forgetConstants (K := K))) := by
  let v := W.restrictConstants F (K := K)
  let i : v.ResidueField →+* W.ResidueField :=
    Place.restrictResidueMap F (W.forgetConstants (K := K))
  have onto : Function.Surjective (IsLocalRing.residue v.toValuationSubring) :=
    IsLocalRing.residue_surjective
  change _ = Set.range i
  rw [← onto.range_comp i]
  ext x
  constructor
  · rintro ⟨b, h, e⟩
    exact ⟨⟨b, h⟩, (restrictResidueMap_residue' (K := K) (F := F) W ⟨b, h⟩).trans e⟩
  · rintro ⟨a, e⟩
    exact ⟨a.val, a.property, (restrictResidueMap_residue' (K := K) (F := F) W a).symm.trans e⟩

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] in
theorem resGenerated_of_adjoin_range_eq_top {L E : Type*} [Field L] [Field E] [Algebra K L]
    [Algebra L E] [Algebra K E] [IsScalarTower K L E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsIntegral F E] (W : Place L E)
    (h : Algebra.adjoin L (A := W.ResidueField)
        (Set.range (Place.restrictResidueMap F (W.forgetConstants (K := K)))) = ⊤) :
    ResGenerated F W := by
  exact (congrArg (Algebra.adjoin L) (setOf_residue_eq_range (K := K) (F := F) W)).trans h

omit [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F'] [Algebra K K'] [Algebra F F']
  [IsScalarTower K F F'] in
theorem resGenerated_of_intermediateField_adjoin_range_eq_top {L E : Type*} [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [Algebra F E]
    [IsScalarTower K F E] [Algebra.IsIntegral F E] (W : Place L E)
    [FiniteDimensional K ((W.forgetConstants (K := K)).restrict F).ResidueField]
    (h : IntermediateField.adjoin L (E := W.ResidueField)
        (Set.range (Place.restrictResidueMap F (W.forgetConstants (K := K)))) = ⊤) :
    ResGenerated F W := by
  refine resGenerated_of_adjoin_range_eq_top (K := K) W ?_
  have alg : ∀ x ∈ Set.range (Place.restrictResidueMap F (W.forgetConstants (K := K))),
      IsAlgebraic L (A := W.ResidueField) x := by
    rintro _ ⟨a, rfl⟩
    exact (isIntegral_restrictResidueMap (K := K) W (IsIntegral.of_finite K a)).isAlgebraic
  erw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (E := W.ResidueField) alg,
    h, IntermediateField.top_toSubalgebra]

end Bridge

end ProofAuxWs12.Descent

namespace ProofAuxWs12
namespace Descent
open AlgebraicCurve IntermediateField

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
variable (K₁ : IntermediateField K K')

theorem finiteDimensional_FK [Algebra.IsIntegral F F'] [FiniteDimensional K K₁] :
    FiniteDimensional F (FK F F' K₁) := by
  unfold FK
  rw [← constantsRange K₁]
  exact AlgebraicGeometry.TameMultiplicativeGroup.finiteDimensional_adjoin_range
    (E := F) (IsScalarTower.toAlgHom K K₁ F')

theorem isSeparable_FK [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K₁] :
    Algebra.IsSeparable F (FK F F' K₁) :=
  _root_.isSeparable_of_adjoin_range_of_isSeparable (K := K) (adjoin_range_FK_eq_top K₁)

theorem isCurveOver_FK [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [Algebra.IsIntegral F F'] [Algebra.IsAlgebraic K K'] [FiniteDimensional K K₁] :
    IsCurveOver K (FK F F' K₁) := by
  let M := FK F F' K₁
  have : FiniteDimensional F M := finiteDimensional_FK K₁
  obtain ⟨x, hx, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  exact isCurveOver_of_transcendental_of_perfectField
    ((transcendental_algebraMap_iff (algebraMap F M).injective).mpr hx)
    (finiteDimensional_adjoin_algebraMap x finite)

end ProofAuxWs12.Descent

namespace ProofAuxWs12
namespace Descent
open AlgebraicCurve IntermediateField

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

theorem degree_equivMapDomain_constantFieldEquiv_symm {M : Type*} [Field M] [Algebra K M]
    (K₁ : IntermediateField K K') [Algebra K₁ M] [IsScalarTower K K₁ M] [FiniteDimensional K K₁]
    (D : Divisor K₁ M) :
    Divisor.degree (D.equivMapDomain (Place.constantFieldEquiv K K₁ (F' := M)).symm)
      = (Module.finrank K K₁ : ℤ) * Divisor.degree D := by
  change Divisor.degree ((FunctionField.divisorConstantEquiv K K₁ M).symm D) = _
  rw [FunctionField.degree_divisorConstantEquiv K K₁ M, AddEquiv.apply_symm_apply]

variable (K₁ : IntermediateField K K')

theorem hasPrincipalDivisors_FK [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [Algebra.IsIntegral F F'] [Algebra.IsAlgebraic K K'] [FiniteDimensional K K₁] :
    HasPrincipalDivisors K₁ (FK F F' K₁) := by
  have : IsCurveOver K (FK F F' K₁) := isCurveOver_FK K₁
  exact FunctionField.hasPrincipalDivisors_extendedConstants K K₁ (FK F F' K₁)

theorem sum_deg_fiberConstants_FK [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [Algebra.IsIntegral F F'] [Algebra.IsAlgebraic K K'] [FiniteDimensional K K₁]
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) (v : Place K F) :
    haveI := hasPrincipalDivisors_FK (F := F) (F' := F') K₁
    ∑ U ∈ Place.fiberConstants K₁ (FK F F' K₁) v, (U.deg : ℤ) = v.deg := by
  have := hasPrincipalDivisors_FK (F := F) (F' := F') K₁
  have : Algebra.IsSeparable K K₁ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ConstFieldDeg.sum_deg_fiberConstants_eq (K := K) (F := F) (K' := K₁)
    (F' := FK F F' K₁) (adjoin_range_FK_eq_top (F := F) (F' := F') K₁) hconst v

theorem coe_fiberConstants_FK [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [Algebra.IsIntegral F F'] [Algebra.IsAlgebraic K K'] [FiniteDimensional K K₁] (v : Place K F) :
    haveI := hasPrincipalDivisors_FK (F := F) (F' := F') K₁
    (↑(Place.fiberConstants K₁ (FK F F' K₁) v) : Set (Place K₁ (FK F F' K₁))) = fiberSet F F' K₁ v
      := by
  have := hasPrincipalDivisors_FK (F := F) (F' := F') K₁
  exact Set.ext fun _ => Place.mem_fiberConstants

end ProofAuxWs12.Descent

namespace ProofAuxWs12
namespace Descent
open AlgebraicCurve IntermediateField

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

theorem sum_deg_fiberConstants_eq_deg [PerfectField K] [Algebra.IsAlgebraic K K']
  [Algebra.IsIntegral F F']
    [Algebra.EssFiniteType K F] [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (hRCW : ∀ W : Place K' F', ResGenerated F W)
    (hRCU : ∀ (K₂ : IntermediateField K K') (U : Place K₂ (FK F F' K₂)), ResGenerated F U)
    (v : Place K F) :
    ∑ W ∈ Place.fiberConstants K' F' v, (W.deg : ℤ) = v.deg := by
  have : ∀ u : Place K F, FiniteDimensional K u.ResidueField := IsCurveOver.finiteResidue
  have : ∀ u : Place K F, Algebra.IsSeparable K u.ResidueField := fun u =>
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨B, fb, bij⟩ := exists_fd_bijOn_res hgen hconst v
  obtain ⟨C, fc, degrees⟩ := exists_fd_deg_res_eq hRCW hRCU v
  have : FiniteDimensional K B := fb
  have : FiniteDimensional K C := fc
  let D := B ⊔ C
  have : FiniteDimensional K D := IntermediateField.finiteDimensional_sup B C
  have := hasPrincipalDivisors_FK (F := F) (F' := F') D
  have h := bij D le_sup_left
  rw [← coe_fiberConstants_FK D v] at h
  refine Eq.trans ?_ (sum_deg_fiberConstants_FK (F' := F') D hconst v)
  exact Finset.sum_nbij (res F F' D) (fun _ mem => h.mapsTo mem)
    (fun _ a _ b eq => h.injOn a b eq) (fun _ mem => h.surjOn mem)
    (fun w hw => congrArg Nat.cast (degrees D le_sup_right w hw).symm)

theorem resGenerated_top [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral
  F F']
    [IsCurveOver K F]
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) (W : Place K' F') : ResGenerated
      F W := by
  have : ∀ u : Place K F, FiniteDimensional K u.ResidueField := IsCurveOver.finiteResidue
  apply resGenerated_of_intermediateField_adjoin_range_eq_top (K := K)
  exact Place.residueField_eq_compositum_of_isConstantFieldExtension (K := K) hgen W

theorem resGenerated_FK [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral
  F F']
    [IsCurveOver K F]
    (K₂ : IntermediateField K K') (U : Place K₂ (FK F F' K₂)) : ResGenerated F U := by
  have : Algebra.IsSeparable K K₂ := Algebra.isSeparable_tower_bot_of_isSeparable K K₂ K'
  exact resGenerated_top (K := K) (F := F) (K' := K₂) (F' := FK F F' K₂)
    (adjoin_range_FK_eq_top K₂) U

end ProofAuxWs12.Descent

open AlgebraicCurve in
theorem _root_.AlgebraicCurve.Place.sum_deg_fiberConstants_eq_deg_of_isCurveOver
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [PerfectField K] [Algebra.IsAlgebraic K K'] [Algebra.IsIntegral F F']
    [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (v : AlgebraicCurve.Place K F) :
    ∑ W ∈ AlgebraicCurve.Place.fiberConstants K' F' v, (W.deg : ℤ) = v.deg := by
  have : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ProofAuxWs12.Descent.sum_deg_fiberConstants_eq_deg hgen hconst
    (ProofAuxWs12.Descent.resGenerated_top (K := K) hgen)
    (fun D => ProofAuxWs12.Descent.resGenerated_FK (K := K) (F := F) (F' := F') D) v

end AlgebraicCurves.Places.Proofs.Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver
end ProofImplementation

attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero
  AlgebraicCurve.Place.differentialCoeff_dCoord
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
