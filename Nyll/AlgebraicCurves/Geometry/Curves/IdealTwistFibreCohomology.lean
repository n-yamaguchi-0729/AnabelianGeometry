/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicallyTrivialTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # The section divisor on the actual fibre -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve


open NeronModelInfra CategoryTheory.MonoidalCategory AlgebraicGeometry.RelPicard

theorem pullback_pole_iso {R : Type u} [CommRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 _) c) (m : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst c t)).obj (ε.val.ker ^ m).invModule ≅
      sectionTwist c ε t m) := by
  let z := rigSection c t ε
  have sec : z ≫ pullback.snd c t = 𝟙 T := pullback.lift_snd _ _ _
  have square : IsPullback z t (pullback.fst c t) ε.val := by
    have outside : IsPullback t (z ≫ pullback.snd c t) (ε.val ≫ c) t := by
      rw [sec, ε.property]
      exact IsPullback.id_vert t
    have fst : z ≫ pullback.fst c t = t ≫ ε.val := pullback.lift_fst _ _ _
    exact (IsPullback.of_bot outside fst.symm
      (IsPullback.of_hasPullback c t)).flip
  have : IsClosedImmersion (ε.val ≫ c) := by rw [ε.property]; infer_instance
  have : IsClosedImmersion ε.val := IsClosedImmersion.of_comp ε.val c
  have eq : (ε.val.ker ^ m).comap (pullback.fst c t) = z.ker ^ m := by
    rw [Stacks.IdealSheaf.comap_pow, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← Scheme.Hom.ker_comp_of_isIso square.isoPullback.hom, square.isoPullback_hom_fst]
  have inv := (Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := c) ε.val ε.property).pow m
  have inv' := (Scheme.Hom.isInvertible_ker_of_comp_eq_id z sec).pow m
  change Nonempty (_ ≅ (z.ker ^ m).invModule)
  rw [← eq] at inv' ⊢
  exact Scheme.IdealSheafData.IsInvertible.nonempty_pullback_invModule_iso _ inv inv'

theorem subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
        (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (m : ℕ) (hm : 2 * g ≤ m + 1) (𝒱 : C.TwoAffineOpenCover)
    (K : Type u) [Field K] [Algebra R K] :
    Subsingleton ((𝒱.pullback c K).sectionsOf (pullback.snd c (Scheme.TwoAffineOpenCover.specMap
        R K))
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
          ((ε.val.ker ^ m).invModule))).H1 ∧
      Module.finrank K ((𝒱.pullback c K).sectionsOf (pullback.snd c
          (Scheme.TwoAffineOpenCover.specMap R K))
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
          ((ε.val.ker ^ m).invModule))).H0 = m + 1 - g := by
  let t := Scheme.TwoAffineOpenCover.specMap R K
  let q := pullback.snd c t
  let N := (Scheme.Modules.pullback (pullback.fst c t)).obj (ε.val.ker ^ m).invModule
  let L := RigidifiedLineBundle.unit (c := c) (ε := ε) t
  let P := L.L ⊗ sectionTwist c ε t m
  obtain ⟨twist⟩ := pullback_pole_iso c ε m t
  let e : N ≅ (Scheme.Modules.pullback (𝟙 _)).obj P :=
    twist ≪≫ (λ_ (sectionTwist c ε t m)).symm ≪≫ ((Scheme.Modules.pullbackId _).app P).symm
  obtain ⟨W, ⟨a⟩, ⟨b⟩⟩ :=
    exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback c t P (𝟙 _)
      q (𝟙 _) (IsPullback.id_horiz q) N e (𝒱.pullback c K)
  obtain ⟨vanish, rank⟩ :=
    subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero
      R c ε g hg L (fibrewiseAlgEquivZero_unit t) m hm K (𝟙 _) W
  exact ⟨b.toEquiv.subsingleton_congr.mpr vanish, a.finrank_eq.trans rank⟩

end AlgebraicGeometry.SmoothProperCurve
