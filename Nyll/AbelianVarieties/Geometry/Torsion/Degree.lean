/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPoints
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeFlatFinite
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFinite
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndKernelEtale
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFormallyUnramifiedSchemeNsmulIsUnit
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AbelianVarieties.Isogenies.Degree.Multiplication
public import Nyll.AbelianVarieties.Isogenies.Degree.Polynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.MultiplicationBaseChange
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSmoothOfRelativeDimension
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFiniteFlatSchemeNsmul
import Nyll.SchemeTheory.Fibers.SchemeFibreEndo
import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasiFinite
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Nyll.SchemeTheory.BaseChange.SchemeHomOver

/-! # Multiplication degree and torsion

Use the degree of multiplication to compute the rank of its kernel, and
count rational points when that kernel is étale.
-/

@[expose] public section

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

/-- Positive degree gives finiteness of the kernel and hence of the endomorphism. -/
theorem isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) ∧
      (L.schemeKerStr n).finrank (IsLocalRing.closedPoint K) = n ^ (2 * g) ∧
      IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧
      Function.Surjective (L.schemeNsmul n) ∧
      ∀ x : A, (L.schemeNsmul n).finrank x = n ^ (2 * g) := by
  let β := L.nsmul f n idPoint
  have degree : L.endDegree β = n ^ (2 * g) :=
    endDegree_nsmul_idPoint_eq_pow K f L hc hA g n (Nat.pos_of_ne_zero hn)
  have ker : IsFinite (L.endKerStr β) := by
    by_contra h
    exact (pow_ne_zero (2 * g) hn) (degree.symm.trans (L.endDegree_of_not_isFinite β h))
  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  have finite : IsFinite β.val :=
    isFinite_of_isFinite_endKerStr K f L β (fun t x y => L.pointEval_nsmul_mul hc n t x y)
  have flat : Flat β.val := AbelianSchemePropertyBundle.flat_of_isFinite K hA β
  have rank (x : A) : β.val.finrank x = n ^ (2 * g) := by
    have := rank_at_point β x
    exact (L.endDegree_of_rank β (β.val.finrank x)).symm.trans degree
  have onto : Surjective β.val :=
    (Scheme.Hom.one_le_finrank_iff_surjective β.val).mp fun x =>
      (rank x).symm ▸ Nat.pos_of_ne_zero (pow_ne_zero (2 * g) hn)
  exact ⟨ker, (L.endDegree_of_isFinite β).symm.trans degree, finite, flat, onto.surj, rank⟩

/-- Over an algebraically closed field the sections of the étale kernel count its rank. -/
theorem natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f //
        L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x} = n ^ (2 * g) := by
  have : IsProper f := hA.proper
  let β := L.nsmul f n idPoint
  have : Etale (L.schemeNsmul n) :=
    L.etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension hc g n (isUnit_iff_ne_zero.mpr hn)
  have : Etale (L.schemeKerStr n) :=
    inferInstanceAs (Etale (pullback.snd (L.schemeNsmul n) (L.one (𝟙 _)).val))
  have : Etale (L.endKerStr β) := inferInstanceAs (Etale (L.schemeKerStr n))
  have ker := L.isFinite_endKerStr β
  have : IsFinite (L.schemeKerStr n) := ker
  have count := finite_points_card_of_equiv (L.torsionSubsetEquivSchemeKerPoints (𝟙 _) n).symm
  exact count.2.trans ((L.endDegree_of_isFinite β).symm.trans
    (endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero K f L hc hA g n hn))

/-- Base change of multiplication is the pullback square of the corresponding slice arrow. -/
theorem isPullback_baseChange_schemeNsmul
    {R R' : Type u} [CommRing R] [CommRing R']
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f)
    (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) (n : ℕ) :
    IsPullback ((L.baseChange ι).schemeNsmul n) (pullback.fst f ι)
      (pullback.fst f ι) (L.schemeNsmul n) := by
  let v : SchemeHomOver f f := ⟨L.schemeNsmul n, L.schemeNsmul_over n⟩
  have square := fibreRestrictAlong_cartesian ι f f v
  rw [fibreRestrictAlong_coe_eq_pullbackMap ι f f v
    ((Category.comp_id f).trans v.property.symm)
    ((Category.comp_id ι).trans (Category.id_comp ι).symm)] at square
  rw [(baseChange_schemeNsmul_comp_fst_and_eq_pullback_map ι L n).2.2]
  exact square

/-- Quasi-finiteness descends after extending the coefficient field. -/
private theorem descendQuasiFinite {K E : Type u} [Field K] [Field E] [Algebra K E]
    {A : Scheme.{u}} {f : A ⟶ Spec (.of K)} (L : RelativeGroupLaw K f) (n : ℕ)
    (finite : IsFinite ((L.baseChange (Spec.algebraMap K E)).schemeNsmul n)) :
    LocallyQuasiFinite (L.schemeNsmul n) := by
  have cover := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K E))).2
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat (Spec.algebraMap K E) := cover.1
  have : Surjective (Spec.algebraMap K E) := cover.2
  have : MorphismProperty.DescendsAlong
      (@LocallyQuasiFinite : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    Stacks.Descent.locallyQuasiFinite_descendsAlong_surjective_inf_flat_inf_quasiCompact
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @LocallyQuasiFinite) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (L.isPullback_baseChange_schemeNsmul (Spec.algebraMap K E) n)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

theorem locallyQuasiFinite_schemeNsmul_of_ne_zero
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (n : ℕ) (hn : n ≠ 0) :
    LocallyQuasiFinite (L.schemeNsmul n) := by
  let i := Spec.algebraMap K (AlgebraicClosure K)
  let G := L.baseChange i
  have model := hA.baseChange_of_field i
  have : Smooth (baseChangeStr i f) := model.smooth
  obtain ⟨g, hg⟩ := G.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  apply descendQuasiFinite (E := AlgebraicClosure K)
  exact (isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
    _ _ G (IsCommutative.baseChange i hc) model g n hn).2.2.1

theorem isFinite_schemeNsmul_of_ne_zero
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeNsmul n) := by
  have : IsProper f := hA.proper
  have : IsProper (L.schemeNsmul n ≫ f) := (L.schemeNsmul_over n).symm ▸ hA.proper
  have : IsProper (L.schemeNsmul n) := IsProper.of_comp _ f
  suffices LocallyQuasiFinite (L.schemeNsmul n) from
    IsFinite.of_isProper_of_locallyQuasiFinite _
  apply locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo f _ (L.schemeNsmul_over n)
  intro s
  exact (L.fibre_schemeNsmul_eq_schemeFibreEndo s n) ▸
    (L.fibre s).locallyQuasiFinite_schemeNsmul_of_ne_zero (L.fibre_mul_comm hc s)
      (abelianSchemePropertyBundle_fibreStr hA s) n hn

theorem isFinite_and_flat_schemeNsmul_of_ne_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) := by
  have : Smooth f := hA.smooth
  have finite := L.isFinite_schemeNsmul_of_ne_zero hc hA n hn
  refine ⟨finite, (L.flat_schemeNsmul_iff_fibre n).mpr fun s => ?_⟩
  have model := abelianSchemePropertyBundle_fibreStr hA s
  exact (L.fibre s).flat_schemeNsmul_of_isFinite_of_field model n
    ((L.fibre s).isFinite_schemeNsmul_of_ne_zero (L.fibre_mul_comm hc s) model n hn)

theorem isFinite_and_flat_schemeKerStr_of_ne_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) ∧ Flat (L.schemeKerStr n) := by
  obtain ⟨finite, flat⟩ := L.isFinite_and_flat_schemeNsmul_of_ne_zero hc hA n hn
  have sq := L.endKer_cartesian (L.nsmul f n idPoint)
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq finite,
    MorphismProperty.of_isPullback (P := @Flat) sq flat⟩

/-- Only finiteness, without the étale count, is needed in positive characteristic. -/
theorem finite_torsionBy_algPoints
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle R f)
    (Ω : Type u) [Field Ω] [Algebra R Ω] (n : ℕ) (hn : n ≠ 0) :
    Finite (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) (n : ℤ)) := by
  have : IsFinite (L.schemeNsmul n) := L.isFinite_schemeNsmul_of_ne_zero hc hA n hn
  have : IsFinite (L.schemeKerStr n) :=
    inferInstanceAs (IsFinite (pullback.snd (L.schemeNsmul n) (L.one (𝟙 _)).val))
  apply (AlgPoints.torsionByEquiv (L := L) (hc := hc) (T := Ω) n).finite_iff.mpr
  apply (L.torsionSubsetEquivSchemeKerPoints (Spec.algebraMap R Ω) n).finite_iff.mpr
  exact SchemeTheory.Affine.FiniteScheme.finite_fieldPoints Ω (L.schemeKerStr n)

end GoodReductionJacobian.RelativeGroupLaw
