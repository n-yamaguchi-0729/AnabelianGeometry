/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.ModulusAbelZeroClass
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso

/-! # Algebraic triviality of two arbitrary points on the same test scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra Opposite
open AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.GeneralizedJacobian

variable {R : Type u} [CommRing R] {C D : Scheme.{u}}
  (c : C ⟶ Spec (CommRingCat.of R)) (i : D ⟶ C) [IsClosedImmersion i]
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

/-- Any two actual points on the same field fibre have algebraically trivial difference. -/
theorem twoPointDifference_algEquivZero
    (k : Type u) [Field k] (t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t c) :
    IsAlgEquivZero (pullback.snd c t)
      ((RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c y.val y.property).idealModule) := by
  let a := pullback.snd c t
  let P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a :=
    ⟨graphOver c x.val x.property, graphOver_snd c x.val x.property⟩
  let Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a :=
    ⟨graphOver c y.val y.property, graphOver_snd c y.val y.property⟩
  let f := pullback.fst a (𝟙 (Spec (CommRingCat.of k)))
  have hpP : graphOver a P.val P.property ≫ f = graphOver c x.val x.property :=
    graphOver_fst _ _ _
  have hpQ : graphOver a Q.val Q.property ≫ f = graphOver c y.val y.property :=
    graphOver_fst _ _ _
  have hP : (graphOver c x.val x.property).ker.IsInvertible :=
    RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint c x.val x.property)
  have hQ : (graphOver c y.val y.property).ker.IsInvertible :=
    RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint c y.val y.property)
  have hP' : (graphOver a P.val P.property).ker.IsInvertible :=
    RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint a P.val P.property)
  have hQ' : (graphOver a Q.val Q.property).ker.IsInvertible :=
    RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint a Q.val Q.property)
  obtain ⟨eP⟩ := (Scheme.Hom.nonempty_pullback_ker_pow_invModule_iso_of_isIso
    f (graphOver c x.val x.property) (graphOver a P.val P.property) hpP hP hP' 1).1
  obtain ⟨eQ⟩ := (Scheme.Hom.nonempty_pullback_ker_pow_invModule_iso_of_isIso
    f (graphOver c y.val y.property) (graphOver a Q.val Q.property) hpQ hQ hQ' 1).2
  have eP' : (Scheme.Modules.pullback f).obj (graphOver c x.val x.property).ker.invModule ≅
      (graphOver a P.val P.property).ker.invModule :=
    (Scheme.Modules.pullback f).mapIso
        (eqToIso (congrArg Scheme.IdealSheafData.invModule (pow_one _).symm)) ≪≫ eP ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.invModule (pow_one _))
  have eQ' : (Scheme.Modules.pullback f).obj (graphOver c y.val y.property).ker.module ≅
      (graphOver a Q.val Q.property).ker.module :=
    (Scheme.Modules.pullback f).mapIso
        (eqToIso (congrArg Scheme.IdealSheafData.module (pow_one _).symm)) ≪≫ eQ ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.module (pow_one _))
  exact IsAlgEquivZero.of_iso_pointSubBasepoint P Q
    (Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫ tensorIso eP' eQ')

/-- Actual rigidifications on two field-valued point bundles preserve algebraic triviality. -/
theorem rigidifiedTwoPointDifference_algEquivZero
    (k : Type u) [Field k] (t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t c) {E : Scheme.{u}} (j : E ⟶ pullback c t)
    (M N : RigidifiedLineBundle j)
    (eM : M.L ≅ (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle)
    (eN : N.L ≅ (RelEffCartierDiv.ofPoint c y.val y.property).lineBundle) :
    IsAlgEquivZero (pullback.snd c t) (M.tensor N.dual).L := by
  let E := RelEffCartierDiv.ofPoint c y.val y.property
  have hE : E.I.IsInvertible := RelEffCartierDiv.isInvertible_I E
  have hInv : Nonempty (E.lineBundle ⊗ E.idealModule ≅ 𝟙_ (pullback c t).Modules) :=
    Scheme.IdealSheafData.IsInvertible.nonempty_invModule_tensor_module_iso hE
  obtain ⟨eDual⟩ := MonoidalCategory.nonempty_iso_of_tensor_iso_tensorUnit
    eN ⟨N.evaluation⟩ hInv
  exact (twoPointDifference_algEquivZero c k t x y).of_iso (eM ⊗ᵢ eDual).symm

/-- The actual quotient of any two Abel point classes is a modulus Picard-zero class. -/
theorem modulusAbelPointClass_div_mem_zero
    {T : Over (Spec (CommRingCat.of R))}
    (P Q : T ⟶ Over.mk ((modulusComplement i).ι ≫ c)) :
    modulusAbelPointClass c i P / modulusAbelPointClass c i Q ∈
      modulusPicardZeroSubgroup c i T := by
  let x : SchemeHomOver T.hom ((modulusComplement i).ι ≫ c) := ⟨P.left, Over.w P⟩
  let y : SchemeHomOver T.hom ((modulusComplement i).ι ≫ c) := ⟨Q.left, Over.w Q⟩
  change RigidifiedLineBundle.classOf (modulusAbelBundleAt c i x) /
    RigidifiedLineBundle.classOf (modulusAbelBundleAt c i y) ∈ _
  rw [div_eq_mul_inv, ← RigidifiedLineBundle.classOf_dual]
  change RigidifiedLineBundle.classOf
    ((modulusAbelBundleAt c i x).tensor (modulusAbelBundleAt c i y).dual) ∈
      (modulusPicardZeroSubfunctor c i).obj (op T)
  intro k _ _ s
  let t := T.hom
  let ψ : SchemeHomOver (s ≫ t) t := ⟨s, rfl⟩
  let xk := postComp x ψ
  let yk := postComp y ψ
  let Mk := modulusAbelBundleAt c i xk
  let Nk := modulusAbelBundleAt c i yk
  let xc : SchemeHomOver (s ≫ t) c :=
    ⟨xk.val ≫ (modulusComplement i).ι, (Category.assoc _ _ _).trans xk.property⟩
  let yc : SchemeHomOver (s ≫ t) c :=
    ⟨yk.val ≫ (modulusComplement i).ι, (Category.assoc _ _ _).trans yk.property⟩
  have eM : Mk.L ≅ (RelEffCartierDiv.ofPoint c xc.val xc.property).lineBundle :=
    modulusAbelBundlePullbackIso c i xk
  have eN : Nk.L ≅ (RelEffCartierDiv.ofPoint c yc.val yc.property).lineBundle :=
    modulusAbelBundlePullbackIso c i yk
  have hfield : IsAlgEquivZero (pullback.snd c (s ≫ t)) (Mk.tensor Nk.dual).L :=
    rigidifiedTwoPointDifference_algEquivZero c k (s ≫ t) xc yc
      (modulusBaseChange c i (s ≫ t)) Mk Nk eM eN
  let M := modulusAbelBundleAt c i x
  let N := modulusAbelBundleAt c i y
  let f := baseChangeSnd c ψ
  have eM' : (Scheme.Modules.pullback f).obj M.L ≅ Mk.L :=
    modulusAbelBundleAtPullbackIso c i x ψ
  have eN' : (Scheme.Modules.pullback f).obj N.L ≅ Nk.L :=
    modulusAbelBundleAtPullbackIso c i y ψ
  have heval : (Scheme.Modules.pullback f).obj N.L ⊗
      (Scheme.Modules.pullback f).obj N.dual.L ≅ 𝟙_ (pullback c (s ≫ t)).Modules :=
    (Scheme.Modules.pullbackTensorObjIso f N.L N.dual.L).symm ≪≫
      (Scheme.Modules.pullback f).mapIso N.evaluation ≪≫ Scheme.Modules.pullbackUnitIso f
  obtain ⟨eDual⟩ := MonoidalCategory.nonempty_iso_of_tensor_iso_tensorUnit
    eN' ⟨heval⟩ ⟨Nk.evaluation⟩
  have epull : (Scheme.Modules.pullback f).obj (M.tensor N.dual).L ≅
      (Mk.tensor Nk.dual).L :=
    Scheme.Modules.pullbackTensorObjIso f M.L N.dual.L ≪≫ (eM' ⊗ᵢ eDual)
  let κ := pullbackLeftPullbackSndIso c t s
  have hκ : κ.hom ≫ f = pullback.fst (pullback.snd c t) s := by
    apply pullback.hom_ext
    · simp only [f, baseChangeSnd, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, pullbackLeftPullbackSndIso_hom_fst, Category.comp_id]
    · rw [Category.assoc, baseChangeSnd_snd, ← Category.assoc,
        pullbackLeftPullbackSndIso_hom_snd, pullback.condition]
  have hκsnd : κ.hom ≫ pullback.snd c (s ≫ t) = fibreAt c t s :=
    pullbackLeftPullbackSndIso_hom_snd c t s
  have efibre : (Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj
      (M.tensor N.dual).L ≅
        (Scheme.Modules.pullback κ.hom).obj (Mk.tensor Nk.dual).L :=
    (Scheme.Modules.pullbackCongr hκ.symm).app (M.tensor N.dual).L ≪≫
      ((Scheme.Modules.pullbackComp κ.hom f).app (M.tensor N.dual).L).symm ≪≫
      (Scheme.Modules.pullback κ.hom).mapIso epull
  exact (hfield.pullback κ.hom hκsnd).of_iso efibre.symm

end AlgebraicGeometry.GeneralizedJacobian
