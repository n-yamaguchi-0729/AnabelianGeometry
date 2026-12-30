/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.PresheafModulePushforward
public import Nyll.JacobianVarieties.Picard.Poincare.PullbackPoint
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange

/-! # Base change for rigidified norms of the Poincaré bundle -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.RelPicard.NormChange
open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC

section Rigidify

variable {T P P' : Scheme.{u}} (σ : T ⟶ P) (q : P ⟶ T) (σ' : T ⟶ P') (q' : P' ⟶ T) (e : P' ⟶ P)
  (hσ : σ' ≫ e = σ) (hq : e ≫ q = q')

/-- Pullback commutes with rigidification for the given square. -/
noncomputable def pullbackRigidifyIso (L : P.Modules) :
    (Scheme.Modules.pullback e).obj (Scheme.Modules.rigidify σ q L) ≅
      Scheme.Modules.rigidify σ' q' ((Scheme.Modules.pullback e).obj L) := by
  let fibre := (Scheme.Modules.pullbackComp σ' e).app L ≪≫
    (Scheme.Modules.pullbackCongr hσ).app L
  let B := Scheme.Modules.tensorDual ((Scheme.Modules.pullback σ).obj L)
  let reindex := (Scheme.Modules.pullbackComp e q).app B ≪≫
    (Scheme.Modules.pullbackCongr hq).app B
  exact Scheme.Modules.pullbackTensorObjIso e L ((Scheme.Modules.pullback q).obj B) ≪≫
    whiskerLeftIso _ (reindex ≪≫ (Scheme.Modules.rigidifyingFactor q').mapIso fibre.op)

end Rigidify

section BC

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
  (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (K : Type u) [CommRing K] [Algebra R K]

/-- Transport a bundle isomorphism to the new base. -/
noncomputable def ofR_mapIso {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {M M' : RigidifiedLineBundle c ε (t ≫ specMap R K)} (e : M.L ≅ M'.L) :
    (BaseChange.ofR c ε K M).L ≅ (BaseChange.ofR c ε K M').L :=
  (Scheme.Modules.pullback (BaseChange.κ c K t).hom).mapIso e

/-- Compare the two orders of base change and pullback along a test morphism. -/
noncomputable def ofR_pullbackAlong_iso {T T'' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {t'' : T'' ⟶ Spec (CommRingCat.of K)} (ψ : SchemeHomOver t'' t) (M : RigidifiedLineBundle c ε
      (t ≫ specMap R K)) :
    ((BaseChange.ofR c ε K M).pullbackAlong ψ).L ≅ (BaseChange.ofR c ε K (M.pullbackAlong
      (BaseChange.overR K ψ))).L :=
  Stacks.Cech.pullbackSquareIso _ _ _ _ (BaseChange.baseChangeSnd_κ_hom c K ψ) M.L

variable (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (h' : RepresentsRelSubPic (baseChange R c K) (sectionBaseChange K ε)
    (algEquivZeroCut (baseChange R c K) (sectionBaseChange K ε)) (D.baseChange K))
  (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε K
    (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R K), pullback.condition⟩)).L))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))

/-- Project a point of the base change to the original parameter scheme. -/
noncomputable def fstPoint (b : SchemeHomOver t (D.baseChange K).toBase) :
    SchemeHomOver (t ≫ specMap R K) D.toBase :=
  ⟨b.val ≫ pullback.fst D.toBase (specMap R K), by
    exact (Category.assoc _ _ _).trans ((congrArg (b.val ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ specMap R K) b.property)))⟩

theorem fstPoint_coe (b : SchemeHomOver t (D.baseChange K).toBase) :
    (fstPoint c K D t b).val = b.val ≫ pullback.fst D.toBase (specMap R K) := rfl

/-- Identify the Poincaré bundle at the projected point after base change. -/
noncomputable def poincareOfRIso (b : SchemeHomOver t (D.baseChange K).toBase) :
    (h'.poincare.pullbackAlong b).L ≅ (BaseChange.ofR c ε K (h.poincare.pullbackAlong (fstPoint c K
      D t b))).L := by
  let pr : SchemeHomOver ((D.baseChange K).toBase ≫ specMap R K) D.toBase :=
    ⟨pullback.fst D.toBase (specMap R K), pullback.condition⟩
  exact (Scheme.Modules.pullback (baseChangeSnd (baseChange R c K) b)).mapIso hP.some ≪≫
    ofR_pullbackAlong_iso c ε K b (h.poincare.pullbackAlong pr) ≪≫
    (Scheme.Modules.pullback (BaseChange.κ c K t).hom).mapIso
      (h.poincare.pullbackAlongPullbackAlongIso pr (BaseChange.overR K b))

theorem projectAction (φ : SchemeHomOver D.toBase D.toBase)
    (φ' : SchemeHomOver (D.baseChange K).toBase (D.baseChange K).toBase)
    (w : φ'.val ≫ pullback.fst D.toBase (specMap R K) = pullback.fst D.toBase (specMap R K) ≫ φ.val)
    (b : SchemeHomOver t (D.baseChange K).toBase) :
    fstPoint c K D t (postComp φ' b) = postComp φ (fstPoint c K D t b) :=
  Subtype.ext ((Category.assoc _ _ _).trans
    ((congrArg (b.val ≫ ·) w).trans (Category.assoc _ _ _).symm))

/-- Compare the two curve maps by testing their projections to the original curve
and the parameter scheme. The source may have a separate base presentation. -/
theorem projectCurve {Y Z : Scheme.{u}} {y : Y ⟶ Spec (.of R)} {z : Z ⟶ Spec (.of K)}
    (j : Z ⟶ Y) (i : pullback z t ⟶ pullback y (t ≫ specMap R K))
    (hi : i ≫ pullback.fst y (t ≫ specMap R K) = pullback.fst z t ≫ j)
    (ht : i ≫ pullback.snd y (t ≫ specMap R K) = pullback.snd z t)
    (p : Y ⟶ C) (hp : p ≫ c = y) (q : Z ⟶ pullback c (specMap R K))
    (hq : q ≫ baseChange R c K = z) (w : q ≫ pullback.fst c (specMap R K) = j ≫ p) :
    i ≫ curveChange p hp (t ≫ specMap R K) = curveChange q hq t ≫ (BaseChange.κ c K t).hom := by
  have left := cartesian c y (t ≫ specMap R K) p hp
  have right := cartesian (baseChange R c K) z t q hq
  change i ≫ mapT c y _ p hp = mapT (baseChange R c K) z t q hq ≫ _
  apply pullback.hom_ext
  · have lhs := (Category.assoc i (mapT c y (t ≫ specMap R K) p hp)
      (pullback.fst c _)).trans (congrArg (i ≫ ·) left.w.symm)
    have rhs := (Category.assoc (mapT (baseChange R c K) z t q hq) (BaseChange.κ c K t).hom
      (pullback.fst c _)).trans (congrArg (mapT _ _ _ q hq ≫ ·) (BaseChange.κ_hom_fst c K t))
    rw [lhs, rhs, ← Category.assoc, hi, ← Category.assoc, ← right.w, Category.assoc,
      Category.assoc, w]
  · rw [Category.assoc, mapT_snd, ht, Category.assoc, BaseChange.κ_hom_snd, mapT_snd]

include hP in
theorem transportNorm {Y Z : Scheme.{u}} {j : Z ⟶ Y}
    {p : Y ⟶ pullback c (t ≫ specMap R K)} {q : Z ⟶ pullback (baseChange R c K) t}
    {d : ℕ} (deg : Degree p d) (sq : IsPullback j q p (BaseChange.κ c K t).hom)
    {L : Y.Modules} (inv : Scheme.Modules.IsInvertible L) {N : Z.Modules}
    (line : (Scheme.Modules.pullback j).obj L ≅ N)
    (b : SchemeHomOver t (D.baseChange K).toBase)
    {a : SchemeHomOver (t ≫ specMap R K) D.toBase} (eq : fstPoint c K D t b = a)
    (model : Nonempty ((h.poincare.pullbackAlong a).L ≅
      Scheme.Modules.rigidify (rigSection c (t ≫ specMap R K) ε) (pullback.snd c (t ≫ specMap R K))
        (Scheme.Modules.normModule p d L))) :
    Nonempty ((h'.poincare.pullbackAlong b).L ≅
      Scheme.Modules.rigidify (rigSection (baseChange R c K) t (sectionBaseChange K ε))
        (pullback.snd (baseChange R c K) t) (Scheme.Modules.normModule q d N)) := by
  subst a
  obtain ⟨comparison⟩ := deg.specialize sq inv line
  exact ⟨poincareOfRIso c ε K D h h' hP t b ≪≫
    (Scheme.Modules.pullback (BaseChange.κ c K t).hom).mapIso model.some ≪≫
    pullbackRigidifyIso _ _ _ _ _ (BaseChange.rigSection_κ_hom c ε K t)
      (BaseChange.κ_hom_snd c K t) _ ≪≫ Scheme.Modules.rigidifyMapIso _ _ comparison⟩

end BC

end JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC in
theorem nonempty_poincare_pullbackAlong_iso_rigidify_normModule_baseChange_of_forall
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (ε : SchemeHomOver
      (𝟙 (Spec (CommRingCat.of R))) c)
    (K : Type u) [CommRing K] [Algebra R K]
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic (baseChange R c K) (sectionBaseChange K ε)
      (algEquivZeroCut (baseChange R c K) (sectionBaseChange K ε)) (D.baseChange K))
    (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε K
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R K), pullback.condition⟩)).L))
    {C' : Scheme.{u}} {c' : C' ⟶ Spec (CommRingCat.of R)} (πα πβ : SchemeHomOver c' c)
    [IsFinite πα.val] [Flat πα.val] [LocallyOfFinitePresentation πα.val] (d : ℕ) (hd : ∀ x : C,
      πα.val.finrank x = d)
    (φ : SchemeHomOver D.toBase D.toBase)
    (hφ : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
      Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a φ)).L ≅
        Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
          (Scheme.Modules.normModule (curveChange πα.val πα.property t) d
            ((Scheme.Modules.pullback (curveChange πβ.val πβ.property t)).obj
              (h.poincare.pullbackAlong
              a).L))))
    (φK : SchemeHomOver (D.baseChange K).toBase (D.baseChange K).toBase)
    (hφK : φK.val ≫ pullback.fst D.toBase (specMap R K) =
      pullback.fst D.toBase (specMap R K) ≫ φ.val)
    (παK πβK : pullback c' (specMap R K) ⟶ pullback c (specMap R K))
    (hαK₁ : παK ≫ pullback.fst c (specMap R K) = pullback.fst c' (specMap R K) ≫ πα.val)
    (hαK₂ : παK ≫ pullback.snd c (specMap R K) = pullback.snd c' (specMap R K))
    (hβK₁ : πβK ≫ pullback.fst c (specMap R K) = pullback.fst c' (specMap R K) ≫ πβ.val)
    (hβK₂ : πβK ≫ pullback.snd c (specMap R K) = pullback.snd c' (specMap R K)) :
    ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of K)) (a : SchemeHomOver t (D.baseChange
      K).toBase),
      Nonempty ((h'.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a φK)).L ≅
        Scheme.Modules.rigidify (rigSection (baseChange R c K) t (sectionBaseChange K ε))
          (pullback.snd (baseChange R c K) t)
          (Scheme.Modules.normModule
            (curveChange (c := baseChange R c K) (c' := pullback.snd c' (specMap R K)) παK hαK₂ t) d
            ((Scheme.Modules.pullback
                (curveChange (c := baseChange R c K) (c' := pullback.snd c' (specMap R K)) πβK hβK₂
                  t)).obj
              (h'.poincare.pullbackAlong a).L))) := by
  intro S t b
  have deg : Degree πα.val d := ⟨inferInstance, inferInstance, inferInstance, hd⟩
  have square := projectCurve c K t (pullback.fst c' (specMap R K)) (BaseChange.κ c' K t).hom
    (BaseChange.κ_hom_fst c' K t) (BaseChange.κ_hom_snd c' K t)
  let M := h.poincare.pullbackAlong (fstPoint c K D t b)
  exact transportNorm c ε K D h h' hP t
    (deg.change (cartesian c c' (t ≫ specMap R K) πα.val πα.property))
    (IsPullback.of_horiz_isIso ⟨square πα.val πα.property παK hαK₂ hαK₁⟩)
    (M.isInvertible.pullback (curveChange πβ.val πβ.property (t ≫ specMap R K)))
    (Stacks.Cech.pullbackSquareIso _ _ _ _ (square πβ.val πβ.property πβK hβK₂ hβK₁) M.L ≪≫
      (Scheme.Modules.pullback (curveChange πβK hβK₂ t)).mapIso
        (poincareOfRIso c ε K D h h' hP t b).symm)
    (postComp φK b) (projectAction c K D t φ φK hφK b)
    (hφ _ (fstPoint c K D t b))

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
  PresheafOfModules.PullbackMonoidal.pullback_monoidal
  PresheafOfModules.PullbackMonoidal.isIso_δ
  PresheafOfModules.pushforward_laxMonoidal
  PresheafOfModules.PullbackMonoidal.isIso_η
  PresheafOfModules.free_monoidal
  PresheafOfModules.restrictScalars_laxMonoidal
  PresheafOfModules.PullbackMonoidal.isIso_δ_gS
  PresheafOfModules.pullback_oplaxMonoidal
open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
attribute [-instance]
  PresheafOfModules.pullback_monoidal'
  TwoChartCech.Sections.M0_moduleA
  TwoChartCech.Sections.M1_module
  TwoChartCech.Cover.A01_algebra
  TwoChartCech.Cover.A0_algebra
  TwoChartCech.Cover.A1_commRing
  TwoChartCech.Cover.A1_algebra
  TwoChartCech.Sections.M01_module
  TwoChartCech.Sections.M0_addCommGroup
  TwoChartCech.Sections.M0_tower
  TwoChartCech.Sections.M01_addCommGroup
  TwoChartCech.Cover.A0_commRing
  TwoChartCech.Sections.M1_tower
  TwoChartCech.Sections.M01_moduleA
  TwoChartCech.Sections.M0_module
  TwoChartCech.Sections.M1_moduleA
  TwoChartCech.Sections.M1_addCommGroup
  TwoChartCech.Cover.A01_commRing
  TwoChartCech.Sections.M01_tower
  CoherentBaseChange.TwoTermComplex.C0_module
  CoherentBaseChange.TwoTermComplex.C0_addCommGroup
  CoherentBaseChange.TwoTermComplex.C1_module
  CoherentBaseChange.TwoTermComplex.C1_addCommGroup
  CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance]
  CoherentBaseChange.TwoTermComplex.C1_finite
  CoherentBaseChange.TwoTermComplex.C0_finite
  CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp]
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec
  GoodReductionJacobian.relativeGroupLawOfGrpObj_inv
  GoodReductionJacobian.relativeGroupLawOfGrpObj_mul
  GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe
  GoodReductionJacobian.relativeGroupLawOfGrpObj_one
  GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left
  PresheafOfModules.freeεIso_hom_app
  PresheafOfModules.freeμIso_hom_app
  AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition
  AlgebraicGeometry.RelPicard.rigSection_snd
  AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L
  AlgebraicGeometry.RelPicard.rigSection_snd_assoc
  PresheafOfModules.pushforwardCongr_inv_app_app_apply
  PresheafOfModules.pushforwardNatTrans_app_app_apply
  PresheafOfModules.pushforwardCongr_hom_app_app_apply
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0
  TwoChartCech.Sections.mk.injEq
  TwoChartCech.Cover.mk.injEq
  TwoChartCech.GrothendieckComplex.mk.injEq
  TwoChartCech.Sections.mk.sizeOf_spec
  TwoChartCech.Cover.mk.sizeOf_spec
  TwoChartCech.Cover.lineBundle_r0_apply
  TwoChartCech.GrothendieckComplex.mk.sizeOf_spec
  TwoChartCech.Cover.lineBundle_r1_apply
  CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec
  CoherentBaseChange.TwoTermComplex.mk.injEq
  TwoChartCech.Mumford.dK_apply
  TwoChartCech.Mumford.ι0_apply
  TwoChartCech.Mumford.ι1_apply
  TwoChartCech.KerCoprod.dK_apply
  TwoChartCech.KerCoprod.ι1_apply
  TwoChartCech.KerCoprod.ι0_apply
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right
  AlgebraicGeometry.Scheme.Modules.map_unitSection
  AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply
attribute [-simp]
  AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left
  AlgebraicGeometry.Scheme.Modules.tensorPow_zero
  AlgebraicGeometry.Scheme.Modules.tensorPow_succ
