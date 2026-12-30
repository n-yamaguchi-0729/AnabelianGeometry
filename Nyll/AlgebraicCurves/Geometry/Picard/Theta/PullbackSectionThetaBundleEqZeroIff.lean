/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.LocallyFreePushforwardFibre
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeComposition
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoBaseChangeHomIsAffineHom
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Determinants.PullbackSectionDualDetEqZeroIffNotIso
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.IsIsoBaseChangeHomPushforward
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.LocallyFreePushforwardThickeningSectionTwistDetIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.FinrankSectionsPushforwardThickeningInjectiveUnitAppIff
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FinrankModulesPullbackEq
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.FiniteFamily
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # The zero locus of the determinant of restriction

Transport the restriction map as a morphism of sheaves. On a field the
result is an isomorphism precisely when the map on global sections has
zero kernel, since the two spaces have the same dimension.
-/

@[expose] public section

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open AlgebraicGeometry.SmoothProperCurve

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.Modules (pushforward pushforwardComp pullbackPushforwardAdjunction
  toOModulePresheaf toOModulePresheafHom)

private theorem isoOfSquare {D : Type*} [Category D] {A B C E : D}
    {f : A ⟶ B} {g : C ⟶ E} {i : A ⟶ C} {j : B ⟶ E} [IsIso i] [IsIso j]
    (eq : f ≫ j = i ≫ g) : IsIso f ↔ IsIso g := by
  rw [← isIso_comp_right_iff f j, eq, isIso_comp_left_iff]

/-- An affine thickening and its composite with the projection both satisfy
affine base change. Cancelling the inner comparison gives base change for
the extension by zero. -/
private theorem compareRestriction {Z Z' X X' T T' : Scheme.{u}}
    {i : Z ⟶ X} {i' : Z' ⟶ X'} {p : X ⟶ T} {p' : X' ⟶ T'}
    {a : Z' ⟶ Z} {b : X' ⟶ X} {s : T' ⟶ T}
    (upper : IsPullback a i' i b) (lower : IsPullback b p' p s)
    [IsAffineHom i] [IsAffineHom (i ≫ p)] {L : X.Modules} {N : X'.Modules}
    (line : Scheme.Modules.IsInvertible L) (bc : IsIso ((baseChangeNatTrans lower.w).app L))
    (e : (Scheme.Modules.pullback b).obj L ≅ N) :
    IsIso ((Scheme.Modules.pullback s).map ((pushforward p).map
      ((pullbackPushforwardAdjunction i).unit.app L))) ↔
    IsIso ((pushforward p').map ((pullbackPushforwardAdjunction i').unit.app N)) := by
  let F := (Scheme.Modules.pullback i).obj L
  let η := (pullbackPushforwardAdjunction i).unit.app L
  let η' := (pullbackPushforwardAdjunction i').unit
  have aff := Scheme.Modules.isIso_baseChangeHom_of_isAffineHom upper F
    (line.pullback i).exists_trivialization
  have outside := upper.paste_vert lower
  have comp := Scheme.Modules.isIso_baseChangeHom_of_isAffineHom outside F
    (line.pullback i).exists_trivialization
  have tail : IsIso ((baseChangeNatTrans lower.w).app ((pushforward i).obj F)) := by
    rw [Scheme.Modules.baseChangeHom_comp_vertical upper.w lower.w outside.w F,
      isIso_comp_left_iff, isIso_comp_right_iff] at comp
    exact comp
  have second := Scheme.Modules.unit_baseChangeHom upper.w L
  have pair := congrArg (fun x => (pushforward p').map x) second
  rw [Functor.map_comp, Functor.map_comp] at pair
  have nat := congrArg (fun x => (pushforward p').map x) (η'.naturality e.hom)
  rw [Functor.map_comp, Functor.map_comp] at nat
  have first := (baseChangeNatTrans lower.w).naturality η
  dsimp only [Functor.comp_map] at first
  have start : IsIso ((baseChangeNatTrans lower.w).app ((𝟭 X.Modules).obj L)) := bc
  have finish : IsIso ((baseChangeNatTrans lower.w).app
      ((Scheme.Modules.pullback i ⋙ pushforward i).obj L)) := tail
  refine (isoOfSquare first).trans ?_
  rw [← isIso_comp_right_iff ((pushforward p').map ((Scheme.Modules.pullback b).map η))
    ((pushforward p').map ((baseChangeNatTrans upper.w).app F)), pair, isIso_comp_right_iff]
  exact isoOfSquare nat.symm

private theorem overPoint {K : Type u} [Field K] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of K)) {A B : X.Modules} (f : A ⟶ B)
    (fin : Module.Finite K ((toOModulePresheaf x B).obj ⊤))
    (rank : Module.finrank K ((toOModulePresheaf x A).obj ⊤) =
      Module.finrank K ((toOModulePresheaf x B).obj ⊤)) :
    IsIso ((pushforward x).map f) ↔ Function.Injective (f.app ⊤) := by
  let g := (toOModulePresheafHom x f).app ⊤
  have test := (Scheme.Modules.point_tests ((pushforward x).map f) (W := ⊤) rfl).2
  rw [Scheme.Modules.pushforward_map_app] at test
  refine test.trans ?_
  change Function.Bijective g ↔ Function.Injective g
  refine ⟨Function.Bijective.injective, fun h => ⟨h, ?_⟩⟩
  have := Module.Finite.of_injective g h
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp h

private theorem fieldSections {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) (f : X ⟶ Y) [IsIso f]
    (eq : f ≫ q = p) {A : Y.Modules} {B : X.Modules}
    (i : (Scheme.Modules.pullback f).obj A ≅ B) (W : Y.TwoAffineOpenCover) :
    Nonempty ((W.sectionsOf q A).H0 ≃ₗ[K] (toOModulePresheaf p B).obj ⊤) := by
  subst p
  obtain ⟨cech, _⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_H0 W q A
  let transport := LinearEquiv.ofBijective ((toOModulePresheafHom (f ≫ q) i.hom).app ⊤)
    (ConcreteCategory.bijective_of_isIso (i.hom.app ⊤))
  exact ⟨cech.symm.trans ((OModulePresheaf.pullbackSectionsEquiv q f A ⊤).trans transport)⟩

theorem _root_.AlgebraicGeometry.RelPicard.exists_pullbackSection_thetaBundle_eq_zero_iff
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType t]
    (M : RigidifiedLineBundle c ε t) (r n d : ℕ) (hd : d + n = r)
    (hfib : ∀ (K : Type u) [Field K] (s : Spec (CommRingCat.of K) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
        r))).H1 ∧
        Module.finrank K (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
          r))).H0 = n) :
    ∃ θ : 𝟙_ T.Modules ⟶ thetaBundle c ε t M r n,
      ∀ (K : Type u) [Field K] (s : Spec (CommRingCat.of K) ⟶ T),
        Scheme.Modules.pullbackUnitHom s θ = 0 ↔
          ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
            Nontrivial (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
              d))).H0 := by
  let p := pullback.snd c t
  let L := M.L ⊗ sectionTwist c ε t r
  let I := sectionIdeal c ε t ^ n
  let ev := (pushforward p).map ((pullbackPushforwardAdjunction I.subschemeι).unit.app L)
  have line : Scheme.Modules.IsInvertible L :=
    M.isInvertible.tensor ((sectionIdeal_line c ε t).pow r).isInvertible_invModule
  obtain ⟨target, orient⟩ :=
    isLocallyFreeOfRank_pushforward_thickening_sectionTwist_and_nonempty_det_iso k c ε M r n
  have source := isLocallyFreeOfRank_pushforward_of_forall_fibre k c ε h𝔉 t L line n hfib
  obtain ⟨θ, test⟩ :=
    Scheme.Modules.exists_pullbackSection_dual_det_eq_zero_iff_not_isIso source target ev orient
  refine ⟨θ, fun K _ s => (test K s).trans ?_⟩
  let b : SchemeHomOver (s ≫ t) t := ⟨s, rfl⟩
  let q := pullback.snd c (s ≫ t)
  let σ := rigSection c (s ≫ t) ε
  let A := (M.pullbackAlong b).L
  let N (m : ℕ) := A ⊗ (σ.ker ^ m).invModule
  have family (m : ℕ) : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c b)).obj
      (M.L ⊗ sectionTwist c ε t m) ≅ N m) := by
    obtain ⟨i⟩ := nonempty_pullback_sectionTwist_iso k c ε b m
    exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ whiskerLeftIso _ i⟩
  have sq := isPullback_baseChangeSnd c b
  have thick : IsFinite (I.subschemeι ≫ p) :=
    (Scheme.Hom.isFinite_and_finrank_subschemeIota_ker_pow_of_comp_eq_id (p := p)
      (rigSection c t ε) (pullback.lift_snd _ _ _) n).1
  have bc := isIso_baseChangeHom_pushforward_of_forall_fibre k c ε h𝔉 b L line n hfib
  have changeBase := compareRestriction (isPullback_comapSubschemeMapOver I s rfl)
    sq line bc (family r).some
  have pull : I.comap (mapOnProdOver c s (g' := t) rfl) = σ.ker ^ n := by
    unfold I
    rw [Stacks.IdealSheaf.comap_pow]
    exact congrArg (· ^ n) (sectionIdeal_comap c ε b)
  rw [pull] at changeBase
  have compare (m : ℕ) (W : (pullback p s).TwoAffineOpenCover) :
      Nonempty ((W.sectionsOf (fibreAt c t s)
        (fibreModule c t s (M.L ⊗ sectionTwist c ε t m))).H0 ≃ₗ[K]
        (toOModulePresheaf q (N m)).obj ⊤) :=
    fieldSections q (fibreAt c t s) sq.isoPullback.hom sq.isoPullback_hom_snd
      ((Scheme.Modules.pullbackAlongFactorizationIso _ _ _ sq.isoPullback_hom_fst
        (M.L ⊗ sectionTwist c ε t m)).symm ≪≫ (family m).some) W
  have : IsAffineHom (pullback.fst c (s ≫ t)) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback c (s ≫ t)).flip inferInstance
  let W := (h𝔉 n).choose.twoAffineOpenCover.inverseImage
    (sq.isoPullback.inv ≫ pullback.fst c (s ≫ t))
  obtain ⟨i⟩ := compare r W
  obtain ⟨⟨finite, rank⟩, kernel⟩ :=
    finrank_sections_pushforward_thickening_and_injective_unit_app_iff q σ
      (pullback.lift_snd _ _ _) A (M.pullbackAlong b).isInvertible r n d hd
  have dim : Module.finrank K ((toOModulePresheaf q (N r)).obj ⊤) = n :=
    i.finrank_eq.symm.trans (hfib K s W).2
  have invertible := overPoint q
    ((pullbackPushforwardAdjunction (σ.ker ^ n).subschemeι).unit.app (N r))
    finite (dim.trans rank.symm)
  refine (not_congr (changeBase.trans (invertible.trans kernel))).trans
    (not_subsingleton_iff_nontrivial.trans ?_)
  constructor
  · intro h V
    exact (compare d V).some.toEquiv.nontrivial_congr.mpr h
  · intro h
    exact (compare d W).some.toEquiv.nontrivial_congr.mp (h W)

end AlgebraicGeometry.RelPicard
