/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Function field maps from transcendental affine Weierstrass coordinates -/

@[expose] public section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- The actual horizontal coordinate in the affine fraction field. -/
def functionFieldX : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial X)

/-- The actual vertical coordinate in the affine fraction field. -/
def functionFieldY : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.root W.polynomial)

/-- The polynomial coefficient ring maps into the affine fraction field
through the original affine coordinate ring. -/
def polynomialFunctionFieldMap : K[X] →+* W.FunctionField :=
  (algebraMap W.CoordinateRing W.FunctionField).comp (AdjoinRoot.of W.polynomial)

theorem polynomialFunctionFieldMap_injective : Function.Injective W.polynomialFunctionFieldMap :=
  (IsFractionRing.injective W.CoordinateRing W.FunctionField).comp
    (FaithfulSMul.algebraMap_injective K[X] W.CoordinateRing)

/-- The horizontal rational field maps to the affine fraction field by the
original horizontal coordinate. -/
def rationalFunctionFieldMap : RatFunc K →+* W.FunctionField :=
  IsFractionRing.lift W.polynomialFunctionFieldMap_injective

@[simp]
theorem rationalFunctionFieldMap_X : W.rationalFunctionFieldMap RatFunc.X = W.functionFieldX :=
  IsFractionRing.lift_algebraMap W.polynomialFunctionFieldMap_injective X

private theorem adjoinRoot_map_mk
    {R L : Type*} [CommRing R] [CommRing L] (f : R →+* L) (p g : R[X]) :
    AdjoinRoot.map f p (p.map f) dvd_rfl (AdjoinRoot.mk p g) =
      AdjoinRoot.mk (p.map f) (g.map f) := by
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← aeval_def, AdjoinRoot.aeval_eq]

private theorem adjoinRoot_map_injective_of_monic
    {R L : Type*} [CommRing R] [CommRing L] (f : R →+* L) (hf : Function.Injective f)
    (p : R[X]) (hp : p.Monic) :
    Function.Injective (AdjoinRoot.map f p (p.map f) dvd_rfl) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [adjoinRoot_map_mk, AdjoinRoot.mk_eq_zero] at ha
  rw [AdjoinRoot.mk_eq_zero]
  exact (Polynomial.map_dvd_map f hf hp).mp ha

/-- An affine solution at a transcendental horizontal coordinate determines
a homomorphism from the actual Weierstrass function field. -/
theorem exists_functionFieldMap_of_transcendental
    {L : Type*} [Field L] [Algebra K L] {x y : L}
    (hx : Transcendental K x) (h : W.polynomial.eval₂ (Polynomial.aeval x).toRingHom y = 0) :
    ∃ f : W.FunctionField →+* L, f W.functionFieldX = x ∧ f W.functionFieldY = y ∧
      (∀ a : K, f (W.polynomialFunctionFieldMap (C a)) = algebraMap K L a) := by
  let F := RatFunc K
  let u : K[X] →+* F := algebraMap _ _
  let ψ : F →+* L := IsFractionRing.lift (transcendental_iff_injective.mp hx)
  let p := W.polynomial.map u
  let : Fact (Irreducible p) :=
    ⟨(monic_polynomial.irreducible_iff_irreducible_map_fraction_map (K := F)).mp
      irreducible_polynomial⟩
  have hψ : ψ.comp u = (Polynomial.aeval x).toRingHom := by
    apply RingHom.ext
    intro z
    exact IsFractionRing.lift_algebraMap (transcendental_iff_injective.mp hx) z
  have hp : p.eval₂ ψ y = 0 := by
    change (W.polynomial.map u).eval₂ ψ y = 0
    rw [eval₂_map, hψ]
    exact h
  let j := AdjoinRoot.map u W.polynomial p dvd_rfl
  let v := AdjoinRoot.lift ψ y hp
  let g := v.comp j
  have hg : Function.Injective g := v.injective.comp
    (adjoinRoot_map_injective_of_monic u (IsFractionRing.injective K[X] F) _ monic_polynomial)
  let f : W.FunctionField →+* L := IsFractionRing.lift hg
  refine ⟨f, ?_, ?_, fun a => ?_⟩
  · dsimp only [functionFieldX, f]
    rw [IsFractionRing.lift_algebraMap]
    change v (AdjoinRoot.map u W.polynomial p dvd_rfl (AdjoinRoot.of W.polynomial X)) = x
    dsimp only [v]
    rw [AdjoinRoot.map_of, AdjoinRoot.lift_of]
    exact (RingHom.congr_fun hψ X).trans (Polynomial.aeval_X _)
  · dsimp only [functionFieldY, f]
    rw [IsFractionRing.lift_algebraMap]
    change v (AdjoinRoot.map u W.polynomial p dvd_rfl (AdjoinRoot.root W.polynomial)) = y
    dsimp only [v]
    rw [AdjoinRoot.map_root, AdjoinRoot.lift_root]
  · change f (algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial (C a))) = _
    dsimp only [f]
    rw [IsFractionRing.lift_algebraMap]
    change v (AdjoinRoot.map u W.polynomial p dvd_rfl (AdjoinRoot.of W.polynomial (C a))) = _
    dsimp only [v]
    rw [AdjoinRoot.map_of, AdjoinRoot.lift_of]
    exact (RingHom.congr_fun hψ (C a)).trans (Polynomial.aeval_C _ _)

end WeierstrassCurve.Affine
