/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerLocalDeckScaling
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootFiberTransitivity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldMonodromyLift
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup

/-! # Root coordinates on actual cartesian charts of a finite étale cover -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits JacobianVarieties.Kummer Polynomial
open scoped FintypeCatDiscrete

namespace EtaleFundamentalGroups.Kummer

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
variable (n : ℕ) (a : k)

/-- The actual algebra of one affine root equation. -/
abbrev AffineKummerRootAlgebra := AdjoinRoot (X ^ n - C a)

private def rootCoordinate (q : Spec (.of Ω) ⟶ Spec (.of (AffineKummerRootAlgebra n a))) : Ω :=
  (Spec.preimage q).hom (AdjoinRoot.root (X ^ n - C a))

private theorem rootCoordinate_coefficient
    (q : Spec (.of Ω) ⟶ Spec (.of (AffineKummerRootAlgebra n a)))
    (hq : q ≫ kummerAffineRootProjection n a = Spec.algebraMap k Ω) (r : k) :
    (Spec.preimage q).hom (algebraMap k (AffineKummerRootAlgebra n a) r) = algebraMap k Ω r := by
  have h := congrArg Spec.preimage hq
  rw [Spec.preimage_comp] at h
  change Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap k (AffineKummerRootAlgebra n a)))) ≫
    Spec.preimage q = Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) at h
  rw [Spec.preimage_map, Spec.preimage_map] at h
  exact ConcreteCategory.congr_hom h r

private theorem rootCoordinate_pow
    (q : Spec (.of Ω) ⟶ Spec (.of (AffineKummerRootAlgebra n a)))
    (hq : q ≫ kummerAffineRootProjection n a = Spec.algebraMap k Ω) :
    rootCoordinate n a q ^ n = algebraMap k Ω a := by
  have h := AdjoinRoot.eval₂_root (X ^ n - C a)
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  change AdjoinRoot.root (X ^ n - C a) ^ n = algebraMap k (AffineKummerRootAlgebra n a) a at h
  change (Spec.preimage q).hom (AdjoinRoot.root (X ^ n - C a)) ^ n = algebraMap k Ω a
  rw [← map_pow, h, rootCoordinate_coefficient n a q hq]

private theorem rootCoordinate_injective_over
    (q r : Spec (.of Ω) ⟶ Spec (.of (AffineKummerRootAlgebra n a)))
    (hq : q ≫ kummerAffineRootProjection n a = Spec.algebraMap k Ω)
    (hr : r ≫ kummerAffineRootProjection n a = Spec.algebraMap k Ω)
    (he : rootCoordinate n a q = rootCoordinate n a r) : q = r := by
  have hg : Spec.preimage q = Spec.preimage r := by
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro b
      change (Spec.preimage q).hom (AdjoinRoot.of _ b) =
        (Spec.preimage r).hom (AdjoinRoot.of _ b)
      rw [← AdjoinRoot.algebraMap_eq, rootCoordinate_coefficient n a q hq,
        rootCoordinate_coefficient n a r hr]
    · exact he
  exact (Spec.map_preimage q).symm.trans ((congrArg Spec.map hg).trans (Spec.map_preimage r))

private theorem rootCoordinate_scale
    (q : Spec (.of Ω) ⟶ Spec (.of (AffineKummerRootAlgebra n a)))
    (hq : q ≫ kummerAffineRootProjection n a = Spec.algebraMap k Ω)
    (ζ : rootsOfUnity n k) :
    rootCoordinate n a (q ≫ kummerAffineScaleMap n a ζ) =
      algebraMap k Ω ((ζ : kˣ) : k) * rootCoordinate n a q := by
  have h := Spec.preimage_comp q (kummerAffineScaleMap n a ζ)
  change Spec.preimage (q ≫ kummerAffineScaleMap n a ζ) =
    Spec.preimage (Spec.map (CommRingCat.ofHom (kummerRootScale n a ζ).toRingHom)) ≫
      Spec.preimage q at h
  rw [Spec.preimage_map] at h
  change (Spec.preimage (q ≫ kummerAffineScaleMap n a ζ)).hom (AdjoinRoot.root _) = _
  refine (ConcreteCategory.congr_hom h (AdjoinRoot.root _)).trans ?_
  change (Spec.preimage q).hom (kummerRootScale n a ζ (AdjoinRoot.root _)) = _
  rw [kummerRootScale_root, map_mul, rootCoordinate_coefficient n a q hq]
  rfl

variable [IsSepClosed Ω]

/-- A cartesian actual root chart gives an injective coordinate on the actual finite-étale
fibre, intertwining its original deck morphisms with root multiplication. -/
theorem exists_cartesianRootFiberCoordinate
    {K : Type u} [Field K] (e : K →+* k) {Y : Scheme.{u}} (W : FiniteEtale Y)
    (sc : rootsOfUnity n K → (W ⟶ W))
    (f : Spec (.of k) ⟶ Y)
    (b : Spec (.of (AffineKummerRootAlgebra n a)) ⟶ W.left)
    (hP : IsPullback (kummerAffineRootProjection n a) b f W.hom)
    (hScale : ∀ ζ, kummerAffineScaleMap n a (restrictRootsOfUnity e n ζ) ≫ b =
      b ≫ (sc ζ).left) :
    let η := Spec.algebraMap k Ω
    let basePoint := η ≫ f
    ∃ c : (FiniteEtale.fiber basePoint).obj W → Ω,
      Function.Injective c ∧ (∀ t, c t ^ n = algebraMap k Ω a) ∧
      ∀ ζ t, c ((FiniteEtale.fiber basePoint).map (sc ζ) t) =
        ((algebraMap k Ω).comp e) ((ζ : Kˣ) : K) * c t := by
  intro η basePoint
  let E := FiniteEtale.fiberObjEquivHom basePoint W
  let l (t : (FiniteEtale.fiber basePoint).obj W) := hP.lift η (E t).left (Over.w (E t)).symm
  have hl (t : (FiniteEtale.fiber basePoint).obj W) : l t ≫ kummerAffineRootProjection n a = η :=
    hP.lift_fst _ _ _
  have hb (t : (FiniteEtale.fiber basePoint).obj W) : l t ≫ b = (E t).left := hP.lift_snd _ _ _
  refine ⟨fun t ↦ rootCoordinate n a (l t), ?_, fun t ↦ rootCoordinate_pow n a (l t) (hl t), ?_⟩
  · intro t t' h
    have he := rootCoordinate_injective_over n a (l t) (l t') (hl t) (hl t') h
    apply E.injective
    apply Over.OverMorphism.ext
    exact (hb t).symm.trans ((congrArg (· ≫ b) he).trans (hb t'))
  · intro ζ t
    let s := kummerAffineScaleMap n a (restrictRootsOfUnity e n ζ)
    have hsb : s ≫ b = b ≫ (sc ζ).left := hScale ζ
    let v := (FiniteEtale.fiber basePoint).map (sc ζ) t
    have hE := congrArg (fun p ↦ p.left)
      (FiniteEtale.fiberObjEquivHom_naturality basePoint (sc ζ) t)
    change (E t).left ≫ (sc ζ).left = (E v).left at hE
    have hL : l v = l t ≫ s := by
      apply hP.hom_ext
      · rw [hl, Category.assoc, kummerAffineScaleMap_projection, hl]
      · rw [hb, Category.assoc, hsb, ← Category.assoc, hb, hE]
    change rootCoordinate n a (l v) = _
    rw [hL]
    exact rootCoordinate_scale n a (l t) (hl t) (restrictRootsOfUnity e n ζ)

/-- The original root scalings act simply transitively on a nonzero root fibre. -/
theorem existsUnique_cartesianRootFiberScale
    {K : Type u} [Field K] [IsSepClosed K] (e : K →+* k)
    (m : ℕ+) (hm : IsUnit ((m : ℕ) : K)) (ha : a ≠ 0)
    {Y : Scheme.{u}} (W : FiniteEtale Y) (sc : rootsOfUnity (m : ℕ) K → (W ⟶ W))
    (f : Spec (.of k) ⟶ Y)
    (b : Spec (.of (AffineKummerRootAlgebra (m : ℕ) a)) ⟶ W.left)
    (hP : IsPullback (kummerAffineRootProjection (m : ℕ) a) b f W.hom)
    (hScale : ∀ ζ, kummerAffineScaleMap (m : ℕ) a (restrictRootsOfUnity e (m : ℕ) ζ) ≫ b =
      b ≫ (sc ζ).left) :
    let basePoint := Spec.algebraMap k Ω ≫ f
    ∀ x y : (FiniteEtale.fiber basePoint).obj W,
      ∃! ζ : rootsOfUnity (m : ℕ) K, (FiniteEtale.fiber basePoint).map (sc ζ) x = y := by
  intro basePoint x y
  obtain ⟨c, hc, hp, hs⟩ :=
    exists_cartesianRootFiberCoordinate (Ω := Ω) (m : ℕ) a e W sc f b hP hScale
  have hx : c x ≠ 0 := by
    intro h
    apply ha
    apply (algebraMap k Ω).injective
    rw [← hp x, h, zero_pow m.ne_zero, map_zero]
  obtain ⟨ζ, hζ, huniq⟩ := existsUnique_rootScale ((algebraMap k Ω).comp e) m hm
    (c x) (c y) hx ((hp x).trans (hp y).symm)
  refine ⟨ζ, hc ((hs ζ x).trans hζ), ?_⟩
  intro η hη
  exact huniq η ((hs η x).symm.trans (congrArg c hη))

end EtaleFundamentalGroups.Kummer
