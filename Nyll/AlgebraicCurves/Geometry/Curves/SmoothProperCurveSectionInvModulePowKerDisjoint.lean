/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Curves.TwoAffineFibreRiemannRochGenus
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSectionInvModulePowKerNotMemSupport
public import Nyll.AlgebraicCurves.Geometry.Curves.IdealTwistFibreCohomology
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0SectionsOfBaseChangeEqSubsingletonH1Iff
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesIso
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SubsingletonHSuccZeroModules
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.EqSumSmulPullbackSectionSubsingletonHSucc
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertiblePullbackSectionEqZeroIffMemSupport
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection

/-! # Avoiding a marked section by testing generation on the closed fibre -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve


open NeronModelInfra CategoryTheory.MonoidalCategory
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal
open Scheme.Modules (unitHomEquivTop pullbackUnitHom pullbackLocalSection toOModulePresheaf)

private theorem eval_pull {X Y : Scheme.{u}} (f : Y ⟶ X) {L : X.Modules}
    (s : 𝟙_ X.Modules ⟶ L) :
    (unitHomEquivTop _).symm (pullbackUnitHom f s) =
      pullbackLocalSection f ((unitHomEquivTop L).symm s) :=
  ZeroSchemeBC.pullbackSection_app f s ⊤

private theorem eval_zero {X : Scheme.{u}} (M : X.Modules) : (unitHomEquivTop M).symm 0 = 0 := by
  change (Scheme.Modules.Hom.app (0 : 𝟙_ X.Modules ⟶ M) ⊤) (1 : Γ(X, ⊤)) = 0
  rw [Scheme.Modules.Hom.zero_app]; rfl

theorem exists_section_invModule_pow_ker_disjoint
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (s : 𝟙_ C.Modules ⟶ (ε.val.ker ^ m).invModule),
      ∀ x ∈ Set.range ε.val.base, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  let K := IsLocalRing.ResidueField R
  let ξ := Scheme.TwoAffineOpenCover.specMap R K
  let q := pullback.snd c ξ
  let f := pullback.fst c ξ
  let z : SchemeHomOver (𝟙 _) q := sectionBaseChange K ε
  obtain ⟨V⟩ := exists_twoAffineOpenCover_of_field K q
  obtain ⟨g, genus⟩ :=
    exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover K q V
  let m := 2 * g + 1
  let M := (ε.val.ker ^ m).invModule
  let N := (Scheme.Modules.pullback f).obj M
  let P := (z.val.ker ^ m).invModule
  have line : Scheme.Modules.IsInvertible M :=
    ((Scheme.Hom.isInvertible_ker_of_comp_eq_id
      (p := c) ε.val ε.property).pow m).isInvertible_invModule
  have line' : Scheme.Modules.IsInvertible P :=
    ((Scheme.Hom.isInvertible_ker_of_comp_eq_id
      (p := q) z.val z.property).pow m).isInvertible_invModule
  obtain ⟨e : N ≅ P⟩ := pullback_pole_iso c ε m ξ
  have vanishing : Subsingleton (V.sectionsOf q P).H1 :=
    (Scheme.TwoAffineOpenCover.finrank_H0_sectionsOf_baseChange_eq_and_subsingleton_H1_iff
      q V P line'.exists_trivialization K).2.mp
      (subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker
        K q z g genus m (by omega) V K).1
  obtain ⟨changeBundle⟩ :=
    (OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso q e V.toOrderedAffineCover).2.1 0
  have vanish (W : (pullback c ξ).OrderedAffineCover) :
      Subsingleton ((toOModulePresheaf q N).HSucc W 0) :=
    OModulePresheaf.subsingleton_HSucc_zero_ofModules_of_subsingleton q N
      (line.pullback f).exists_trivialization V.toOrderedAffineCover W
      (changeBundle.toEquiv.subsingleton_congr.mpr
        (((toOModulePresheaf q P).twoChartHSuccZeroEquiv V).toEquiv.subsingleton_congr.mpr
          vanishing))
  let x := IsLocalRing.closedPoint K
  obtain ⟨a, ha⟩ := exists_section_invModule_pow_ker_notMem_support_of_isMaximal
    K q z V g genus m (by omega) (by omega) x (IsLocalRing.maximalIdeal.isMaximal K)
  let t : 𝟙_ (pullback c ξ).Modules ⟶ N := a ≫ e.inv
  have nonzero : pullbackUnitHom z.val t ≠ 0 := by
    rw [Ne, (line.pullback f).pullbackSection_eq_zero_iff_mem_support]
    exact fun h => ha (by rw [← Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso a e.inv]; exact h)
  obtain ⟨n, v, b, span⟩ :=
    Scheme.Modules.exists_eq_sum_smul_pullbackSection_of_subsingleton_HSucc R c M line
      (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial c M line.exists_trivialization)
      K vanish (fun _ : Fin 1 => (unitHomEquivTop N).symm t)
  have closed : ξ.base x = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R K) (IsLocalRing.maximalIdeal K) = IsLocalRing.maximalIdeal R
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp (Field.toIsField K), ← RingHom.ker_eq_comap_bot]
    change RingHom.ker (IsLocalRing.residue R) = _
    rw [IsLocalRing.ker_residue]
  refine ⟨m, by omega, ?_⟩
  by_contra none
  apply nonzero
  apply (unitHomEquivTop _).symm.injective
  erw [eval_zero, eval_pull, span 0, Scheme.Modules.pullbackLocalSection_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  let s := unitHomEquivTop M (v j)
  have bad : ε.val.base (IsLocalRing.closedPoint R) ∈
    (Scheme.Modules.zeroSchemeIdeal s).support := by
    by_contra outside
    apply none
    refine ⟨s, ?_⟩
    rintro _ ⟨p, rfl⟩ inside
    exact outside (((IsLocalRing.specializes_closedPoint p).map
      ε.val.base.hom.continuous).mem_closed
      (Scheme.Modules.zeroSchemeIdeal s).support.isClosed inside)
  have killed : pullbackUnitHom z.val (pullbackUnitHom f s) = 0 := by
    rw [(line.pullback f).pullbackSection_eq_zero_iff_mem_support,
      ← Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal f line s,
      Scheme.IdealSheafData.support_comap]
    change (z.val ≫ f).base x ∈ (Scheme.Modules.zeroSchemeIdeal s).support
    have square : z.val ≫ f = ξ ≫ ε.val := sectionBaseChange_coe_fst K ε
    rw [square]
    change ε.val.base (ξ.base x) ∈ _
    rwa [closed]
  have h := congrArg ((unitHomEquivTop _).symm) killed
  erw [eval_zero, eval_pull, eval_pull, show (unitHomEquivTop M).symm s = v j from
    (unitHomEquivTop M).symm_apply_apply _] at h
  rw [Scheme.Modules.pullbackLocalSection_smul]
  erw [h]
  exact smul_zero (z.val.appTop (q.appTop ((Scheme.ΓSpecIso (.of K)).inv (b 0 j))))

end AlgebraicGeometry.SmoothProperCurve
