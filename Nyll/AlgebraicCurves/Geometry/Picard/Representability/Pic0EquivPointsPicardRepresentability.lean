/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.BaseChange.Points
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.AbelJacobiPicardRepresentability
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.BaseChangePointsMulPoincareCompat
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.Pic0EquivPointsAbelJacobi
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.PicardRepresentabilityBaseChange
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
/-! # Geometric Picard points and the Abel–Jacobi map -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian AlgebraicCurve
open AlgebraicGeometry.Scheme.Modules.TwistComparison
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso.AlgebraicGeometry.BCKerGlue

namespace JacobianVarieties.Picard.Proofs.Pic0PointsAbelJacobi.AlgebraicGeometry.RelPicard.DictGlue

theorem essFiniteType_of_curveModel {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) : Algebra.EssFiniteType K L := by
  let _ := M.functionFieldAlgebra
  have finite : Algebra.EssFiniteType K M.C.functionField := essFiniteType_functionField M.toBase
  apply Algebra.EssFiniteType.of_surjective M.ffAlgEquiv.symm.toAlgHom
  exact M.ffAlgEquiv.symm.surjective

theorem isConnected_fibre_of_geometricallyConnected {R : Type u} [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) (hgc : GeometricallyConnected f) :
    ∀ s : Spec (CommRingCat.of R), _root_.IsConnected (f.base ⁻¹' {s}) := by
  have : GeometricallyConnected f := hgc
  exact f.isConnected_preimage_singleton

theorem nonempty_pullback_κ_inv_pointsSubBasepointModule_iso
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (K : Type u) [Field K] [Algebra R K]
    (xK : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (baseChange R c K)) :
    Nonempty ((Scheme.Modules.pullback (BaseChange.κ c K (𝟙 (Spec (CommRingCat.of K)))).inv).obj
        (pointsSubBasepointModule (a := baseChange R c K) (sectionBaseChange K ε) [xK]) ≅
      (RelEffCartierDiv.ofPoint c (xK.val ≫ pullback.fst c (specMap R K))
          ((Category.assoc _ _ _).trans ((congrArg (xK.val ≫ ·) pullback.condition).trans
            ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ specMap R K) xK.property).trans
                  (Category.id_comp _)))))).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c (specMap R K ≫ ε.val)
          ((Category.assoc _ _ _).trans
              ((congrArg (specMap R K ≫ ·) ε.property).trans
                (Category.comp_id _)))).idealModule) := by
  let t := specMap R K
  let a := baseChange R c K
  let u := (BaseChange.κ c K (𝟙 _)).inv
  have transport (y : SchemeHomOver (𝟙 _) a) (z : SchemeHomOver t c)
      (eq : y.val ≫ pullback.fst c t = z.val) :
      Correspond u (RelEffCartierDiv.ofPoint a y.val y.property).lineBundle
        (RelEffCartierDiv.ofPoint c z.val z.property).lineBundle ∧
      Correspond u (RelEffCartierDiv.ofPoint a y.val y.property).idealModule
        (RelEffCartierDiv.ofPoint c z.val z.property).idealModule := by
    let z₀ := SchemeHomOver.castBase (Category.id_comp t).symm z
    have square : graphOver c z₀.val z₀.property ≫ u = graphOver a y.val y.property := by
      unfold u
      rw [Iso.comp_inv_eq]
      apply pullback.hom_ext
      · rw [graphOver_fst, Category.assoc, BaseChange.κ_hom_fst, graphOver_fst_assoc]
        exact eq.symm
      · rw [graphOver_snd, Category.assoc, BaseChange.κ_hom_snd, graphOver_snd]
    exact both u (RelEffCartierDiv.ofPoint a y.val y.property).isInvertible_I
      (RelEffCartierDiv.ofPoint c z.val z.property).isInvertible_I (ker_comap_eq_ker u _ _ square)
  let project := RelativeGroupLaw.pullbackPoints t c (𝟙 _)
  let x := SchemeHomOver.castBase (Category.id_comp t) (project xK)
  let base : SchemeHomOver t c :=
    ⟨t ≫ ε.val, by rw [Category.assoc, ε.property, Category.comp_id]⟩
  obtain ⟨iso⟩ := Scheme.Modules.TwistComparison.pair u (transport xK x rfl).1
    (transport (sectionBaseChange K ε) base (sectionBaseChange_coe_fst K ε)).2
  rw [pointsSubBasepointModule_cons, pointsSubBasepointModule_nil]
  exact ⟨(Scheme.Modules.pullback u).mapIso (ρ_ _) ≪≫ iso⟩

end JacobianVarieties.Picard.Proofs.Pic0PointsAbelJacobi.AlgebraicGeometry.RelPicard.DictGlue

open JacobianVarieties.Picard.Proofs.Pic0PointsAbelJacobi.AlgebraicGeometry.RelPicard.DictGlue

namespace AlgebraicGeometry.RelPicard

theorem exists_pic0_equiv_points_of_representsRelSubPic_of_abelJacobi
    (R : Type u) [CommRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c)
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase) (hgc : GeometricallyConnected D.toBase)
    (aj : SchemeHomOver c D.toBase)
    (haj : ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
        (x : SchemeHomOver t c),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
              (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
          (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
            (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
              ((Category.assoc _ _ _).trans
                  ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule)) :
    AbelianSchemePropertyBundle R D.toBase ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (i : R →+* K)
        (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F] (M : CurveModel K F)
        (e : M.C ⟶ pullback c (Spec.map (CommRingCat.ofHom i))) [IsIso e],
        e ≫ pullback.snd c (Spec.map (CommRingCat.ofHom i)) = M.toBase →
        ∃ pts : Pic0 K F ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom i)) D.toBase,
          (∀ x y : Pic0 K F,
            pts (x + y) =
              (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul
                (Spec.map (CommRingCat.ofHom i)) (pts x) (pts y)) ∧
          ∀ (x s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
            s.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) =
              Spec.map (CommRingCat.ofHom i) ≫ ε.val →
            ∃ Dv : Divisor.degZero (K := K) (F := F),
              (Dv : Divisor K F) =
                Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
              (pts (Pic0.mk Dv)).val =
                x.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) ≫ aj.val := by
  have family : SmoothProperConnectedFamily D.toBase :=
    ⟨hsm, hpr, isConnected_fibre_of_geometricallyConnected D.toBase hgc⟩
  refine ⟨family.withLaw
    (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h), ?_⟩
  intro K _ _ i F _ _ _ M e _ he
  let _ := i.toAlgebra
  have finite := essFiniteType_of_curveModel M
  let t := specMap R K
  let a := baseChange R c K
  let origin := sectionBaseChange K ε
  let project := RelativeGroupLaw.pullbackPoints t c (𝟙 _)
  let forward : SchemeHomOver M.toBase a := ⟨e, he⟩
  let backward : SchemeHomOver a M.toBase := ⟨inv e, by
    rw [← he, IsIso.inv_hom_id_assoc]⟩
  let o := schemeHomOverComp origin backward
  have base : o.val ≫ e = origin.val := by
    change (origin.val ≫ inv e) ≫ e = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨rep, compatibility⟩ := exists_representsRelSubPic_baseChange R c ε D h K
  obtain ⟨toRelative, _, mul, bundle⟩ :=
    baseChange_points_mul_poincare_compat R c ε D h K rep compatibility
  obtain ⟨classes, add, evaluate, _⟩ :=
    exists_pic0_equiv_points_abelJacobi_of_curveModel K a origin (D.baseChange K) rep
      M (asIso e) he o base
  refine ⟨classes.trans toRelative, fun x y =>
    (congrArg toRelative (add x y)).trans (mul _ _), ?_⟩
  intro x s hs
  have unique : s = o := by
    have onCurve : schemeHomOverComp s forward = origin := by
      apply project.injective
      apply Subtype.ext
      change (s.val ≫ e) ≫ pullback.fst c t = origin.val ≫ pullback.fst c t
      exact (Category.assoc _ _ _).trans (hs.trans (sectionBaseChange_coe_fst K ε).symm)
    apply Subtype.ext
    apply (cancel_mono e).mp
    exact (congrArg Subtype.val onCurve).trans base.symm
  subst s
  let point (p : SchemeHomOver (𝟙 _) M.toBase) : Divisor K F :=
    Finsupp.single (M.pointEquivPlace p) 1
  have degree (p) : Divisor.degree (point p) = 1 := by
    simp only [point, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      one_mul, Nat.cast_one]
  let δ : Divisor.degZero (K := K) (F := F) :=
    ⟨point x - point o, by rw [Divisor.mem_degZero, map_sub, degree, degree, sub_self]⟩
  refine ⟨δ, rfl, ?_⟩
  let y := schemeHomOverComp x forward
  let z := SchemeHomOver.castBase (Category.id_comp t) (project y)
  let q := classes (Pic0.mk δ)
  have identify : toRelative q = schemeHomOverComp z aj := by
    apply h.ext_of_iso t
    obtain ⟨b⟩ := bundle q
    obtain ⟨single⟩ := evaluate [x] δ (by
      simp only [δ, point, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil, zero_add, Nat.cast_one, one_smul])
    obtain ⟨transport⟩ := nonempty_pullback_κ_inv_pointsSubBasepointModule_iso R c ε K y
    obtain ⟨target⟩ := haj K t z
    exact ⟨b ≪≫ (Scheme.Modules.pullback (BaseChange.κ c K (𝟙 _)).inv).mapIso single ≪≫
      transport ≪≫ target.symm⟩
  refine (congrArg Subtype.val identify).trans ?_
  change ((x.val ≫ e) ≫ pullback.fst c t) ≫ aj.val = _
  simp only [Category.assoc]
  rfl

end AlgebraicGeometry.RelPicard
