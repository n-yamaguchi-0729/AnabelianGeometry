/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineRootFrameOverlap
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootScaling

/-! # Root-of-unity scalings commute with the affine Kummer chart maps -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory JacobianVarieties.Kummer Polynomial

namespace EtaleFundamentalGroups.Kummer

variable {R : Type u} [CommRing R] (n : ℕ)

theorem kummerRootCoefficientMap_comp_scale
    {S : Type v} [CommRing S] (f : R →+* S) (a : R) (ζ : rootsOfUnity n R) :
    (kummerRootCoefficientMap n f a).comp (kummerRootScale n a ζ).toRingHom =
      (kummerRootScale n (f a) (restrictRootsOfUnity f n ζ)).toRingHom.comp
        (kummerRootCoefficientMap n f a) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    change kummerRootCoefficientMap n f a (kummerRootScale n a ζ (AdjoinRoot.of _ r)) =
      kummerRootScale n (f a) (restrictRootsOfUnity f n ζ)
        (kummerRootCoefficientMap n f a (AdjoinRoot.of _ r))
    simp only [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, kummerRootCoefficientMap_algebraMap]
  · change kummerRootCoefficientMap n f a (kummerRootScale n a ζ (AdjoinRoot.root _)) =
      kummerRootScale n (f a) (restrictRootsOfUnity f n ζ)
        (kummerRootCoefficientMap n f a (AdjoinRoot.root _))
    rw [kummerRootScale_root, map_mul, kummerRootCoefficientMap_algebraMap,
      kummerRootCoefficientMap_root, kummerRootScale_root]
    rfl

theorem kummerChangeFrameHom_comp_scale (a b : R) (w : Rˣ)
    (h : b = (w : R) ^ n * a) (ζ : rootsOfUnity n R) :
    (kummerRootScale n a ζ).comp (kummerChangeFrameHom n a b w h) =
      (kummerChangeFrameHom n a b w h).comp (kummerRootScale n b ζ) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, kummerChangeFrameHom_root, map_mul, AlgHom.commutes,
    kummerRootScale_root]
  exact mul_left_comm _ _ _

/-- The literal scaling morphism of one affine Kummer chart. -/
def kummerAffineScaleMap (a : R) (ζ : rootsOfUnity n R) :
    Spec (.of (AdjoinRoot (Polynomial.X ^ n - C a))) ⟶
      Spec (.of (AdjoinRoot (Polynomial.X ^ n - C a))) :=
  Spec.map (CommRingCat.ofHom (kummerRootScale n a ζ).toRingHom)

@[reassoc]
theorem kummerAffineScaleMap_projection (a : R) (ζ : rootsOfUnity n R) :
    kummerAffineScaleMap n a ζ ≫ kummerAffineRootProjection n a =
      kummerAffineRootProjection n a := by
  change Spec.map (CommRingCat.ofHom (kummerRootScale n a ζ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot (Polynomial.X ^ n - C a)))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : R →+* AdjoinRoot (Polynomial.X ^ n - C a) =>
    Spec.map (CommRingCat.ofHom f)) (RingHom.ext (kummerRootScale n a ζ).commutes)

theorem kummerAffineScaleMap_restriction
    {S : Type u} [CommRing S] (f : R →+* S) (a : R) (ζ : rootsOfUnity n R) :
    kummerAffineScaleMap n (f a) (restrictRootsOfUnity f n ζ) ≫
        kummerAffineRootRestriction n f a =
      kummerAffineRootRestriction n f a ≫ kummerAffineScaleMap n a ζ := by
  change Spec.map (CommRingCat.ofHom (kummerRootScale n (f a)
      (restrictRootsOfUnity f n ζ)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n f a)) =
    Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n f a)) ≫
      Spec.map (CommRingCat.ofHom (kummerRootScale n a ζ).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg
    (fun g : AdjoinRoot (Polynomial.X ^ n - C a) →+* AdjoinRoot (Polynomial.X ^ n - C (f a)) =>
      Spec.map (CommRingCat.ofHom g)) (kummerRootCoefficientMap_comp_scale n f a ζ).symm

theorem kummerAffineScaleMap_frameChange (a b : R) (w : Rˣ)
    (h : b = (w : R) ^ n * a) (ζ : rootsOfUnity n R) :
    kummerAffineScaleMap n a ζ ≫ (kummerAffineRootOverlapTransition n a b w h).hom =
      (kummerAffineRootOverlapTransition n a b w h).hom ≫ kummerAffineScaleMap n b ζ := by
  change Spec.map (CommRingCat.ofHom (kummerRootScale n a ζ).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (kummerChangeFrameHom n a b w h).toRingHom) =
    Spec.map (CommRingCat.ofHom (kummerChangeFrameHom n a b w h).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (kummerRootScale n b ζ).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : AdjoinRoot (Polynomial.X ^ n - C b) →ₐ[R]
      AdjoinRoot (Polynomial.X ^ n - C a) => Spec.map (CommRingCat.ofHom f.toRingHom))
    (kummerChangeFrameHom_comp_scale n a b w h ζ)

theorem kummerAffineScaleMap_one (a : R) : kummerAffineScaleMap n a 1 = 𝟙 _ := by
  rw [kummerAffineScaleMap, kummerRootScale_one]
  exact Spec.map_id _

theorem kummerAffineScaleMap_mul (a : R) (ζ η : rootsOfUnity n R) :
    kummerAffineScaleMap n a ζ ≫ kummerAffineScaleMap n a η =
      kummerAffineScaleMap n a (ζ * η) := by
  change Spec.map (CommRingCat.ofHom (kummerRootScale n a ζ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (kummerRootScale n a η).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, kummerAffineScaleMap, kummerRootScale_mul]
  rfl

end EtaleFundamentalGroups.Kummer
