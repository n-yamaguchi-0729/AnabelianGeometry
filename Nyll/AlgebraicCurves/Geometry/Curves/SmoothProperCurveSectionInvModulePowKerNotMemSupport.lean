/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.CategoryTheory.Iso
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSurjectiveUnitAppTopInvModulePowKer
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSectionPullbackInvModulePowKerNotMemSupport
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId

/-! # A section nonzero at a specified closed point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve

open NeronModelInfra CategoryTheory.MonoidalCategory

private theorem quotientPoint {R : Type u} [CommRing R] (x : PrimeSpectrum R)
    [x.asIdeal.IsMaximal] :
    let _ : Field (R ⧸ x.asIdeal) := Ideal.Quotient.field x.asIdeal
    (Scheme.TwoAffineOpenCover.specMap R (R ⧸ x.asIdeal)).base
      (IsLocalRing.closedPoint (R ⧸ x.asIdeal)) = x := by
  intro field
  have mem : x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk x.asIdeal)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (le_refl x.asIdeal)
  obtain ⟨p, hp⟩ := mem
  exact (congrArg (PrimeSpectrum.comap (Ideal.Quotient.mk x.asIdeal))
    (Subsingleton.elim _ p)).trans hp

theorem exists_section_invModule_pow_ker_notMem_support_of_isMaximal
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (m : ℕ) (hm : 2 * g ≤ m) (hm₁ : 1 ≤ m)
    (𝔪 : (Spec (CommRingCat.of R) : Scheme.{u})) (h𝔪 : 𝔪.asIdeal.IsMaximal) :
    ∃ s : 𝟙_ C.Modules ⟶ (ε.val.ker ^ m).invModule,
      ε.val.base 𝔪 ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  have : 𝔪.asIdeal.IsMaximal := h𝔪
  let K := R ⧸ 𝔪.asIdeal
  let _ : Field K := Ideal.Quotient.field 𝔪.asIdeal
  let q := Scheme.TwoAffineOpenCover.specMap R K
  let π := pullback.fst c q
  let z := (sectionBaseChange K ε).val
  let y := IsLocalRing.closedPoint K
  have square : z ≫ π = q ≫ ε.val := sectionBaseChange_coe_fst K ε
  have image : π.base (z.base y) = ε.val.base 𝔪 :=
    (Scheme.Hom.comp_apply z π y).symm.trans
      ((congrArg (fun f : Spec (.of K) ⟶ C => f.base y) square).trans
        ((Scheme.Hom.comp_apply q ε.val y).trans (congrArg ε.val.base (quotientPoint 𝔪))))
  obtain ⟨t, avoid⟩ :=
    exists_section_pullback_invModule_pow_ker_notMem_support_of_twoAffineOpenCover
      R c ε g hg m hm hm₁ 𝒱 K
  obtain ⟨s, lifted⟩ := Scheme.Modules.exists_pullbackSection_eq π _
    (surjective_unit_app_top_invModule_pow_ker R c ε g hg m (hm.trans (Nat.le_succ m))
      𝒱 K Ideal.Quotient.mk_surjective) t
  have nz := avoid z square (sectionBaseChange_coe_snd K ε)
  have inv := ((Scheme.Hom.isInvertible_ker_of_comp_eq_id
    (p := c) ε.val ε.property).pow m).isInvertible_invModule
  rw [← lifted, ← Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal π inv s,
    Scheme.IdealSheafData.support_comap] at nz
  exact ⟨s, fun hx => nz (show π.base (z.base y) ∈ (Scheme.Modules.zeroSchemeIdeal s).support
    from image.symm ▸ hx)⟩

end AlgebraicGeometry.SmoothProperCurve
