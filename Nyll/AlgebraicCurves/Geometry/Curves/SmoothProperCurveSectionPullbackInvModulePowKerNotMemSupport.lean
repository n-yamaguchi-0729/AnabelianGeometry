/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSurjectiveUnitAppTopInvModulePowKer
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealEpiUnitAppTensorInvModulePowShortExact
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertiblePullbackSectionEqZeroIffMemSupport
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SurjectiveAppSup
import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleIsoUnitInvertibleFree
import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesIso
import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff

/-! # Lifting a frame at a rational point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve


open NeronModelInfra CategoryTheory.MonoidalCategory AlgebraicGeometry.RelPicard


private theorem lift_frame {K : Type u} [Field K] {Y : Scheme.{u}}
    (z : Spec (.of K) ⟶ Y) [IsClosedImmersion z] {G : Y.Modules}
    (line : Scheme.Modules.IsInvertible G)
    (surj : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction z.ker.subschemeι).unit.app G).app ⊤).hom) :
    ∃ s : 𝟙_ Y.Modules ⟶ G, z.base (IsLocalRing.closedPoint K) ∉
      (Scheme.Modules.zeroSchemeIdeal s).support := by
  let i := z.imageι
  let p := inv z.toImage
  have eq : i = p ≫ z := by
    apply (cancel_epi z.toImage).mp
    rw [← Category.assoc, show z.toImage ≫ p = 𝟙 _ from IsIso.hom_inv_id _, Category.id_comp]
    exact z.toImage_imageι
  obtain ⟨e⟩ := Scheme.Modules.IsInvertible.nonempty_iso_unit_of_forall_invertible_free
    K (fun _ _ _ _ => inferInstance) _ (line.pullback z)
  let trivialization : (Scheme.Modules.pullback i).obj G ≅ 𝟙_ z.ker.subscheme.Modules :=
    (Scheme.Modules.pullbackCongr eq).app G ≪≫ ((Scheme.Modules.pullbackComp p z).app G).symm ≪≫
      (Scheme.Modules.pullback p).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso p
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_pullbackSection_eq i G surj trivialization.inv
  refine ⟨s, fun hx => ?_⟩
  have : IsReduced z.ker.subscheme := isReduced_of_isOpenImmersion p
  have zero : Scheme.Modules.pullbackUnitHom i s = 0 := by
    apply (line.pullback_zero_iff_image_in_support s i).mpr
    intro y
    rw [eq, Scheme.Hom.comp_apply, Subsingleton.elim (p y) (IsLocalRing.closedPoint K)]
    exact hx
  have h : 𝟙 (𝟙_ z.ker.subscheme.Modules) = 0 := by
    rw [← trivialization.inv_hom_id, ← hs, zero, zero_comp]
  have : Nontrivial Γ(z.ker.subscheme, ⊤) :=
    (z.ker.subscheme.presheaf.germ ⊤ (z.toImage
      (IsLocalRing.closedPoint K)) trivial).hom.domain_nontrivial
  have bad := congrArg (fun f : 𝟙_ z.ker.subscheme.Modules ⟶ 𝟙_ z.ker.subscheme.Modules =>
    f.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) h
  rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at bad
  exact one_ne_zero (show (1 : Γ(z.ker.subscheme, ⊤)) = 0 from bad)

private theorem gain_one_pole {K : Type u} [Field K] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of K)) [IsSeparated q] [SmoothOfRelativeDimension 1 q]
    (z : Spec (.of K) ⟶ Y) (hz : z ≫ q = 𝟙 _) (d : ℕ) (V : Y.TwoAffineOpenCover)
    (vanish : Subsingleton (V.sectionsOf q (𝟙_ Y.Modules ⊗ (z.ker ^ d).invModule)).H1) :
    ∃ s : 𝟙_ Y.Modules ⟶ (𝟙_ Y.Modules ⊗ (z.ker ^ (d + 1)).invModule),
      z.base (IsLocalRing.closedPoint K) ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  have : IsClosedImmersion (z ≫ q) := by rw [hz]; infer_instance
  have : IsClosedImmersion z := IsClosedImmersion.of_comp z q
  have I := Scheme.Hom.isInvertible_ker_of_comp_eq_id z hz
  have O := Scheme.Modules.IsInvertible.unit Y
  apply lift_frame z (O.tensor (I.pow (d + 1)).isInvertible_invModule)
  obtain ⟨-, f, w, exactSeq⟩ :=
    Scheme.IdealSheafData.IsInvertible.epi_unit_app_tensor_invModule_pow_and_exists_shortExact
      z.ker I (𝟙_ Y.Modules) O (d + 1) 1 d rfl
  let S := ShortComplex.mk f _ w
  have surj := Scheme.Modules.surjective_app_sup_of_shortExact_of_locallyTrivial S exactSeq
    (O.tensor (I.pow d).isInvertible_invModule).exists_trivialization
    V.U0 V.U1 V.isAffineOpen_U0 V.isAffineOpen_U1
  rw [V.sup_eq_top] at surj
  suffices lifts : Function.Surjective (S.g.app ⊤) by
    let G := 𝟙_ Y.Modules ⊗ (z.ker ^ (d + 1)).invModule
    have lifts' : Function.Surjective
        (((Scheme.Modules.pullbackPushforwardAdjunction (z.ker ^ 1).subschemeι).unit.app
          G).app ⊤).hom := lifts
    rw [pow_one] at lifts'
    exact lifts'
  apply surj
  intro δ
  let A := V.sectionsOf q (𝟙_ Y.Modules ⊗ (z.ker ^ d).invModule)
  have h : (Submodule.Quotient.mk (-δ) : A.H1) = 0 := Subsingleton.elim _ _
  obtain ⟨⟨a, b⟩, hab⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  refine ⟨a, b, ?_⟩
  change δ = A.r0 a - A.r1 b
  have hdiff : A.r1 b - A.r0 a = -δ := (A.cechDiff_apply (a, b)).symm.trans hab
  erw [← neg_sub, hdiff, neg_neg]

theorem exists_section_pullback_invModule_pow_ker_notMem_support_of_twoAffineOpenCover
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (m : ℕ) (hm : 2 * g ≤ m) (hm₁ : 1 ≤ m) (𝒱 : C.TwoAffineOpenCover)
    (K : Type u) [Field K] [Algebra R K] :
    ∃ s : 𝟙_ (pullback c (Scheme.TwoAffineOpenCover.specMap R K)).Modules ⟶
        (Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
          ((ε.val.ker ^ m).invModule),
      ∀ z : Spec (CommRingCat.of K) ⟶ pullback c (Scheme.TwoAffineOpenCover.specMap R K),
        z ≫ pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K) =
            Scheme.TwoAffineOpenCover.specMap R K ≫ ε.val →
        z ≫ pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K) = 𝟙 _ →
        z.base (IsLocalRing.closedPoint K) ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hm₁)
  | succ d =>
    let t := Scheme.TwoAffineOpenCover.specMap R K
    let q := pullback.snd c t
    let z := rigSection c t ε
    let V := 𝒱.pullback c K
    let F := (Scheme.Modules.pullback (pullback.fst c t)).obj (ε.val.ker ^ d).invModule
    let G := 𝟙_ (pullback c t).Modules ⊗ (z.ker ^ d).invModule
    obtain ⟨ed⟩ := pullback_pole_iso c ε d t
    let iso : F ≅ G := ed ≪≫ (λ_ _).symm
    have hF : Subsingleton (V.sectionsOf q F).H1 :=
      (subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker
        R c ε g hg d hm 𝒱 K).1
    obtain ⟨e⟩ := (OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso q iso
      V.toOrderedAffineCover).2.1 0
    let equiv := ((Scheme.Modules.toOModulePresheaf q F).twoChartHSuccZeroEquiv V).symm.trans
      (e.trans ((Scheme.Modules.toOModulePresheaf q G).twoChartHSuccZeroEquiv V))
    have hG : Subsingleton (V.sectionsOf q G).H1 := equiv.toEquiv.subsingleton_congr.mp hF
    obtain ⟨s, hs⟩ := gain_one_pole q z (pullback.lift_snd _ _ _) d V hG
    obtain ⟨em⟩ := pullback_pole_iso c ε (d + 1) t
    let out := (λ_ (sectionTwist c ε t (d + 1))) ≪≫ em.symm
    refine ⟨s ≫ out.hom, ?_⟩
    intro y first second
    have hz : z ≫ pullback.fst c t = t ≫ ε.val := pullback.lift_fst _ _ _
    have hz' : z ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
    have eq : y = z := pullback.hom_ext (first.trans hz.symm) (second.trans hz'.symm)
    erw [eq,
      Scheme.Modules.zeroSchemeIdeal_comp_eq_of_retraction s out.hom out.inv out.hom_inv_id]
    exact hs

end AlgebraicGeometry.SmoothProperCurve
