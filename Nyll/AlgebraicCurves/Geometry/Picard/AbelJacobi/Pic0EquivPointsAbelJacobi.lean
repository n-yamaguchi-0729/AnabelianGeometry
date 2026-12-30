/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Models.Divisors.DivisorClassMap
public import Nyll.AlgebraicCurves.Divisors.Principal.ListPrincipalSubSumSingleSubSmulSingle
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedPointDifferenceEquivalence
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.PicardRepresentabilityPoincarePullbackMulIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.PicardRepresentabilityPoincarePullbackOneIso
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceEulerCharSectionsOfTensorEq
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental

/-! # The degree kernel on a curve model

Read a represented line bundle on the model. Its Euler number determines
the degree, so exactness of the degree sequence gives a unique lift. Lists
of points give enough bundles to exhaust that kernel.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicCurve GoodReductionJacobian NeronModelInfra AlgebraicGeometry.SmoothProperCurve
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.RelPicard

private theorem degreeKernelEquiv {k F G : Type*} [Field k] [Field F] [Algebra k F]
    [HasPrincipalDivisors k F] [Group G] (f : G → Pic k F)
    (prod : ∀ x y, f (x * y) = f x + f y)
    (ker : ∀ x, f x = 0 → x = 1)
    (deg : ∀ x, H1Gm.degree k F (f x) = 0)
    (image : ∀ x, ∃ a, f a = H1Gm.ofPic0 k F x) :
    ∃ e : Pic0 k F ≃ G, (∀ x y, e (x + y) = e x * e y) ∧
      ∀ x, f (e x) = H1Gm.ofPic0 k F x := by
  have inj : Function.Injective f := by
    intro a b eq
    apply mul_inv_eq_one.mp
    apply ker
    have zero : f 1 = 0 := by
      exact add_left_cancel (show f 1 + f 1 = f 1 + 0 by rw [← prod, one_mul, add_zero])
    rw [prod, eq, ← prod, mul_inv_cancel, zero]
  choose g hg using image
  have mono : Function.Injective g := fun a b h => H1Gm.ofPic0_injective k F
    ((hg a).symm.trans ((congrArg f h).trans (hg b)))
  have onto : Function.Surjective g := by
    intro a
    obtain ⟨x, hx, _⟩ := H1Gm.uniqueLift k F (f a) (deg a)
    exact ⟨x, inj ((hg x).trans hx)⟩
  refine ⟨Equiv.ofBijective g ⟨mono, onto⟩, ?_, hg⟩
  intro x y
  apply inj
  change f (g (x + y)) = f (g x * g y)
  rw [prod, hg, hg, hg, map_add]

private theorem sectionAtClassZero {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (M : CurveModel k F) (V : M.C.TwoAffineOpenCover) (L : M.C.Modules)
    (eq : Module.finrank k (V.sectionsOf M.toBase L).H0 = ell (0 : Divisor k F)) :
    ∃ s : 𝟙_ M.C.Modules ⟶ L, s ≠ 0 := by
  obtain ⟨x, hx, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := k) (F := F)
  rw [ell_zero_eq_one_of_constantsAreBase
    (constantsAreBase_of_isAlgClosed_of_transcendental x hx)] at eq
  have : Nontrivial (V.sectionsOf M.toBase L).H0 :=
    Module.nontrivial_of_finrank_pos (by rw [eq]; exact Nat.zero_lt_one)
  obtain ⟨i, _⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_H0 V M.toBase L
  have : Nontrivial (𝟙_ M.C.Modules ⟶ L) :=
    ((Scheme.Modules.unitHomEquivTop L).symm.trans i.toEquiv).nontrivial
  exact exists_ne 0

local instance {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k)) :
    IsIso (toProdSpec c) :=
  ⟨⟨_, toProdSpec_fst c, fst_toProdSpec c⟩⟩

theorem exists_pic0_equiv_points_abelJacobi_of_curveModel
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    {F : Type v} [Field F] [Algebra k F] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (M : CurveModel k F) (e : M.C ≅ C) (he : e.hom ≫ c = M.toBase)
    (ε' : {p : Spec (CommRingCat.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) (hε' : ε'.val ≫ e.hom =
      ε.val) :
    let : GrpObj (Over.mk J.toBase) :=
      (show RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J
        from h).grpObj
    ∃ pts : Pic0 k F ≃ (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase),
      (∀ a b : Pic0 k F, pts (a + b) = pts a * pts b) ∧
      (∀ (l : List {p : Spec (CommRingCat.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _})
        (Dv : Divisor.degZero (K := k) (F := F)),
        (Dv : Divisor k F) = (l.map fun P => Finsupp.single (M.pointEquivPlace P) (1 : ℤ)).sum
            - (l.length : ℤ) • Finsupp.single (M.pointEquivPlace ε') 1 →
        Nonempty ((h.poincare.pullbackAlong
            ⟨(pts (Pic0.mk Dv)).left, Over.w (pts (Pic0.mk Dv))⟩).L ≅
          pointsSubBasepointModule (a := c) ε
            (l.map fun P => (⟨P.val ≫ e.hom, (Category.assoc _ _ _).trans
                ((congrArg (P.val ≫ ·) he).trans P.property)⟩ :
              SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)))) ∧
      ∀ (Dv : Divisor.degZero (K := k) (F := F)) (d : ℕ) (𝒱 : C.TwoAffineOpenCover),
        Nontrivial (𝒱.sectionsOf c
          ((Scheme.Modules.pullback
              (pullback.lift (𝟙 C) (c ≫ (pts (Pic0.mk Dv)).left)
                (((Category.id_comp c).trans (Category.comp_id c).symm).trans
                  ((congrArg (c ≫ ·) (Over.w (pts (Pic0.mk Dv)))).symm.trans
                    (Category.assoc c _ _).symm)))).obj h.poincare.L ⊗
            ((ε.val.ker) ^ d).invModule)).H0 ↔
          0 < ell ((Dv : Divisor k F) + Finsupp.single (M.pointEquivPlace ε') (d : ℤ))  := by
  intro representingGroup
  let S := Spec (CommRingCat.of k)
  let G := Over.mk (𝟙 S) ⟶ Over.mk J.toBase
  let z : M.C ⟶ pullback c (𝟙 S) := e.hom ≫ toProdSpec c
  have right : toProdSpec c ≫ pullback.snd c (𝟙 S) = c := pullback.lift_snd _ _ _
  have isoZ : IsIso z := inferInstanceAs (IsIso (e.hom ≫ toProdSpec c))
  let base (a : G) : SchemeHomOver (𝟙 S) J.toBase := ⟨a.left, Over.w a⟩
  let family (a : G) := h.poincare.pullbackAlong (base a)
  let read := Scheme.Modules.pullback z
  let L (a : G) := read.obj (family a).L
  have line (a : G) : Scheme.Modules.IsInvertible (L a) := (family a).isInvertible.pullback z
  let group : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J := h
  obtain ⟨cl, respects, tensor, unit, point, numbers⟩ := M.exists_divisorClassMap
  let f (a : G) := cl (L a)
  have product (a b : G) : f (a * b) = f a + f b := by
    obtain ⟨i⟩ := RepresentsRelSubPic.nonempty_poincare_pullbackAlong_mul_iso group a b
    exact (respects _ _ (line (a * b))
      ⟨read.mapIso i ≪≫ Scheme.Modules.pullbackTensorObjIso z _ _⟩).trans
      (tensor _ _ (line a) (line b))
  obtain ⟨V⟩ := exists_twoAffineOpenCover_of_field k M.toBase
  have euler (a : G) : V.eulerNumber M.toBase (L a) = V.eulerNumber M.toBase (𝟙_ _) := by
    have hz : z ≫ pullback.snd c (𝟙 S) = M.toBase :=
      (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) right).trans he)
    have zero : FibrewiseAlgEquivZero (family a) :=
      (algEquivZeroCut c ε).pullback_mem _ _ (base a) _ h.poincare_mem
    exact IsAlgEquivZero.eulerNumber_eq M.toBase V (line a) (zero.overField.pullback z hz)
  have degree (a : G) : H1Gm.degree k F (f a) = 0 := by
    obtain ⟨D, hd⟩ := H1Gm.mk_surjective (f a)
    rw [← hd, H1Gm.degree_mk]
    exact (numbers V _ (line a) D hd).2.2.2.symm.trans (sub_eq_zero.mpr (euler a))
  have kernel (a : G) (ha : f a = 0) : a = 1 := by
    have dz : QuotientAddGroup.mk (0 : Divisor k F) = cl (L a) :=
      by rw [QuotientAddGroup.mk_zero]; exact ha.symm
    obtain ⟨s, ne⟩ := sectionAtClassZero M V _ (numbers V _ (line a) 0 dz).2.2.1
    obtain ⟨j⟩ := trivial_of_eulerNumber_eq M.toBase V (line a) (euler a) s ne
    let u := asIso z
    let i := Scheme.Modules.isoPullbackInvOfIso u (N := (family a).L) (Iso.refl (L a)) ≪≫
      (Scheme.Modules.pullback u.inv).mapIso j ≪≫ Scheme.Modules.pullbackTensorUnitObjIso u.inv
    obtain ⟨one⟩ := RepresentsRelSubPic.nonempty_poincare_pullbackAlong_one_iso group (Over.mk
      (𝟙 S))
    exact Over.OverMorphism.ext (congrArg Subtype.val
      (h.ext_of_iso (𝟙 S) (base a) (base 1) ⟨i ≪≫ one.symm⟩))
  let Pt := {p : S ⟶ M.C // p ≫ M.toBase = 𝟙 S}
  let send (p : Pt) : SchemeHomOver (𝟙 S) c :=
    ⟨p.val ≫ e.hom, by rw [Category.assoc, he, p.property]⟩
  let graph (p : SchemeHomOver (𝟙 S) c) := RelEffCartierDiv.ofPoint c p.val p.property
  let single (p : Pt) : Divisor k F := Finsupp.single (M.pointEquivPlace p) 1
  have invert (p : Pt) := Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := M.toBase) p.val p.property
  have evaluate (p : Pt) (q : SchemeHomOver (𝟙 S) c) (comm : p.val ≫ e.hom = q.val) :
      cl (read.obj (graph q).lineBundle) = H1Gm.mk (single p) ∧
      cl (read.obj (graph q).idealModule) = H1Gm.mk (-single p) := by
    have sq : p.val ≫ z = graphOver c q.val q.property := by
      apply pullback.hom_ext
      · simp only [z, Category.assoc, graphOver_fst]
        erw [toProdSpec_fst c, Category.comp_id, comm]
      · simp only [z, Category.assoc, right, he, p.property, graphOver_snd]
    obtain ⟨⟨i⟩, ⟨j⟩⟩ := Scheme.Hom.nonempty_pullback_ker_pow_invModule_iso_of_isIso
      z _ p.val sq (graph q).isInvertible_I (invert p) 1
    have pair := point p 1
    simp only [pow_one, one_smul] at i j pair
    have inv := (graph q).isInvertible_I
    exact ⟨(respects _ _ (inv.isInvertible_invModule.pullback z) ⟨i⟩).trans pair.1,
      (respects _ _ (inv.isInvertible_module.pullback z) ⟨j⟩).trans pair.2⟩
  let bundle (l : List Pt) := pointsSubBasepointModule ε (l.map send)
  let div (l : List Pt) := (l.map single).sum - (l.length : ℤ) • single ε'
  have pairClass (A B : (pullback c (𝟙 S)).Modules) (ha : Scheme.Modules.IsInvertible A)
      (hb : Scheme.Modules.IsInvertible B) :
      cl (read.obj (A ⊗ B)) = cl (read.obj A) + cl (read.obj B) :=
    (respects _ _ ((ha.tensor hb).pullback z) ⟨Scheme.Modules.pullbackTensorObjIso z A B⟩).trans
      (tensor _ _ (ha.pullback z) (hb.pullback z))
  have lists (l : List Pt) : Scheme.Modules.IsInvertible (bundle l) ∧
      cl (read.obj (bundle l)) = H1Gm.mk (div l) := by
    induction l with
    | nil =>
      have inv := Scheme.Modules.IsInvertible.unit (pullback c (𝟙 S))
      refine ⟨inv, (respects _ _
        (inv.pullback z) ⟨Scheme.Modules.pullbackTensorUnitObjIso z⟩).trans ?_⟩
      simpa only [div, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_smul,
        sub_zero, H1Gm.mk, QuotientAddGroup.mk_zero] using unit
    | cons p l ih =>
      have a := (graph (send p)).isInvertible_I.isInvertible_invModule
      have b := (graph ε).isInvertible_I.isInvertible_module
      refine ⟨(a.tensor b).tensor ih.1, (pairClass _ _ (a.tensor b) ih.1).trans ?_⟩
      rw [pairClass _ _ a b, (evaluate p (send p) rfl).1, (evaluate ε' ε hε').2, ih.2]
      unfold H1Gm.mk
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
      apply congrArg QuotientAddGroup.mk
      simp only [div, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
        add_smul, one_smul]
      abel
  have realize (l : List Pt) : ∃ a : G, f a = H1Gm.mk (div l) ∧
      Nonempty ((family a).L ≅ bundle l) := by
    obtain ⟨inv, formula⟩ := lists l
    let N : RigidifiedLineBundle c ε (𝟙 S) :=
      ⟨bundle l, inv, Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k _
        (inv.pullback (rigSection c (𝟙 S) ε))⟩
    have algebraic := RigidifiedLineBundle.fibrewiseAlgEquivZero_of_iso_pointsSubBasepointModule
      N (l.map send) (Iso.refl _)
    let p := h.classify (𝟙 S) N algebraic
    let a : G := Over.homMk p.val p.property
    have spec : Nonempty ((family a).L ≅ bundle l) := h.classify_spec (𝟙 S) N algebraic
    exact ⟨a, (respects _ _ (line a) ⟨read.mapIso spec.some⟩).trans formula, spec⟩
  have image (x : Pic0 k F) : ∃ a, f a = H1Gm.ofPic0 k F x := by
    obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
    obtain ⟨l, principal⟩ := exists_list_isPrincipal_sub_sum_single_sub_smul_single
      (M.pointEquivPlace ε') D.val (Divisor.mem_degZero.mp D.property)
    obtain ⟨a, eq, _⟩ := realize (l.map M.pointEquivPlace.symm)
    refine ⟨a, eq.trans ?_⟩
    rw [H1Gm.ofPic0_mk]
    symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply Divisor.mem_principal.mpr
    simpa only [div, single, List.map_map, Function.comp_def, Equiv.apply_symm_apply,
      List.length_map] using principal
  obtain ⟨pts, add, value⟩ := degreeKernelEquiv f product kernel degree image
  refine ⟨pts, add, ?_, ?_⟩
  · intro l D hd
    obtain ⟨a, ha, iso⟩ := realize l
    have eq : Pic0.mk D = pts.symm a := by
      apply H1Gm.ofPic0_injective k F
      rw [← value (pts.symm a), pts.apply_symm_apply, ha, H1Gm.ofPic0_mk, hd]
    rw [eq, pts.apply_symm_apply]
    exact iso
  intro D n W
  let a := pts (Pic0.mk D)
  let i : C ⟶ pullback c J.toBase := pullback.lift (𝟙 C) (c ≫ a.left)
    (by rw [Category.id_comp, Category.assoc, show a.left ≫ J.toBase = 𝟙 S from Over.w a,
      Category.comp_id])
  have square : e.hom ≫ i = z ≫ baseChangeSnd c (base a) := by
    apply pullback.hom_ext
    · simp only [i, z, Category.assoc, baseChangeSnd_over_curve, pullback.lift_fst,
        Category.comp_id]
      erw [toProdSpec_fst c, Category.comp_id]
    · rw [Category.assoc, Category.assoc, baseChangeSnd_over_test, ← Category.assoc z,
        show z ≫ pullback.snd c (𝟙 S) = M.toBase by unfold z; rw [Category.assoc, right, he]]
      unfold i
      rw [pullback.lift_snd, ← Category.assoc, he, show (base a).val = a.left from rfl]
  have closed : IsClosedImmersion ε.val := by
    have : IsClosedImmersion (ε.val ≫ c) := by rw [ε.property]; infer_instance
    exact .of_comp _ c
  obtain ⟨j⟩ := (Scheme.Hom.nonempty_pullback_ker_pow_invModule_iso_of_isIso e.hom
    ε.val ε'.val hε' (Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := c) _ ε.property)
    (invert ε') n).1
  let B := (ε'.val.ker ^ n).invModule
  let comparison := Scheme.Modules.pullbackTensorObjIso e.hom
      ((Scheme.Modules.pullback i).obj h.poincare.L) (ε.val.ker ^ n).invModule ≪≫
    tensorIso (Stacks.Cech.pullbackSquareIso _ i z e.hom square h.poincare.L) j
  obtain ⟨U, _, _, ⟨transport⟩, _⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso M.toBase c e he W _ _
      comparison.symm
  have invB := ((invert ε').pow n).isInvertible_invModule
  have eq : QuotientAddGroup.mk (D.val + Finsupp.single (M.pointEquivPlace ε') (n : ℤ)) =
      cl (L a ⊗ B) := by
    rw [tensor _ _ (line a) invB, (point ε' n).1, Finsupp.smul_single, Nat.smul_one_eq_cast,
      QuotientAddGroup.mk_add]
    exact congrArg (· + _) (value (Pic0.mk D)).symm
  obtain ⟨finite, _, rank, _⟩ := numbers U _ ((line a).tensor invB) _ eq
  rw [← rank, Module.finrank_pos_iff]
  exact transport.toEquiv.nontrivial_congr.symm

/-- The same Picard point represents a divisor class for every choice of twist and cover. -/
theorem
  exists_pic0_equiv_points_nontrivial_H0_pullback_iff_ell_pos
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    {F : Type u} [Field F] [Algebra k F] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (M : CurveModel k F) (e : M.C ≅ C) (he : e.hom ≫ c = M.toBase)
    (ε' : {p : Spec (CommRingCat.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) (hε' : ε'.val ≫ e.hom =
      ε.val) :
    let := (show RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J from
      h).grpObj
    ∃ pts : Pic0 k F ≃ (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase),
      (∀ a b : Pic0 k F, pts (a + b) = pts a * pts b) ∧
      ∀ (Dv : Divisor.degZero (K := k) (F := F)) (d : ℕ) (𝒱 : C.TwoAffineOpenCover),
        Nontrivial (𝒱.sectionsOf c
          ((Scheme.Modules.pullback
              (pullback.lift (𝟙 C) (c ≫ (pts (Pic0.mk Dv)).left)
                (((Category.id_comp c).trans (Category.comp_id c).symm).trans
                  ((congrArg (c ≫ ·) (Over.w (pts (Pic0.mk Dv)))).symm.trans
                    (Category.assoc c _ _).symm)))).obj h.poincare.L ⊗
            ((ε.val.ker) ^ d).invModule)).H0 ↔
          0 < ell ((Dv : Divisor k F) + Finsupp.single (M.pointEquivPlace ε') (d : ℤ)) := by
  intro pointGroup
  obtain ⟨pts, mul, _, sections⟩ :=
    exists_pic0_equiv_points_abelJacobi_of_curveModel
      k c ε J h M e he ε' hε'
  exact ⟨pts, mul, sections⟩

end AlgebraicGeometry.RelPicard
