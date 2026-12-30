/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.RelativeSectionCartierFibre

/-! # Restriction of a twisted family along a rational point -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory

theorem exists_iso_fibre_pullback_fibreModule_tensor_sectionTwist_iso
    {k : Type u} [Field k] {C T : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) (t : T ⟶ Spec (CommRingCat.of k))
    (x : Spec (CommRingCat.of k) ⟶ T) (hx : x ≫ t = 𝟙 _) :
    ∃ φ : C ≅ pullback (pullback.snd c t) x,
      φ.hom ≫ fibreAt c t x = c ∧
      φ.hom ≫ pullback.fst (pullback.snd c t) x =
        pullback.lift (𝟙 C) (c ≫ x) (by rw [Category.id_comp, Category.assoc, hx,
          Category.comp_id]) ∧
      ∀ (F : (pullback c t).Modules) (d : ℕ),
        Nonempty ((Scheme.Modules.pullback φ.hom).obj (fibreModule c t x (F ⊗ sectionTwist c ε t
          d)) ≅
          (Scheme.Modules.pullback
              (pullback.lift (𝟙 C) (c ≫ x) (by rw [Category.id_comp, Category.assoc, hx,
                Category.comp_id]))).obj F ⊗
            ((ε.val.ker) ^ d).invModule) := by
  let i : C ⟶ pullback c t := pullback.lift (𝟙 C) (c ≫ x)
    (by rw [Category.id_comp, Category.assoc, hx, Category.comp_id])
  have retraction : i ≫ pullback.fst c t = 𝟙 _ := pullback.lift_fst _ _ _
  have square : IsPullback i c (pullback.snd c t) x := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback c t)
    rw [retraction, hx]
    exact IsPullback.id_horiz c
  have markSquare : IsPullback (rigSection c t ε) t (pullback.fst c t) ε.val :=
    RelEffCartierDiv.markedSectionOnFibre_isPullback c ε.val ε.property t
  have : IsClosedImmersion (ε.val ≫ c) := by rw [ε.property]; infer_instance
  have : IsClosedImmersion ε.val := IsClosedImmersion.of_comp _ c
  have ideal : (sectionIdeal c ε t).comap i = ε.val.ker := by
    have eq : ε.val.ker.comap (pullback.fst c t) = sectionIdeal c ε t := by
      rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
        ← Scheme.Hom.ker_comp_of_isIso markSquare.isoPullback.hom, markSquare.isoPullback_hom_fst]
      rfl
    rw [← eq, ← Scheme.IdealSheafData.comap_comp, retraction, Scheme.IdealSheafData.comap_id]
  refine ⟨square.isoPullback, square.isoPullback_hom_snd, square.isoPullback_hom_fst, ?_⟩
  intro F d
  have line := Scheme.Hom.isInvertible_ker_of_comp_eq_id ε.val ε.property
  apply (sectionPowerComparison c ε t i line ideal d).2.map
  intro pole
  let M := F ⊗ sectionTwist c ε t d
  exact (Scheme.Modules.pullbackComp _ _).app M ≪≫
    (Scheme.Modules.pullbackCongr square.isoPullback_hom_fst).app M ≪≫
    Scheme.Modules.pullbackTensorObjIso i F _ ≪≫
    whiskerLeftIso ((Scheme.Modules.pullback i).obj F) pole

end AlgebraicGeometry.RelPicard
