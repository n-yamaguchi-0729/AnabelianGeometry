/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.OpenCurveCoverAction
public import Nyll.AlgebraicCurves.Models.Kummer.CurveCoverLocalAction
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationSourceIso

/-!
# Local root coordinates for the actual Kummer action

The automorphisms of the actual normalized Kummer cover act on its local
root coordinate by multiplication with the root of unity pulled back from the
base field. Equality of sections is proved using the schematic dominance of
the original generic algebra in its normalization. No connectedness assumption
on the cover or irreducibility assumption on the root algebra is used.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open JacobianVarieties.Kummer

namespace AlgebraicCurve.CurveModel.OpenKummer

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) (S : Set (Place K F)) (n : ℕ+)
  (w : Pic0.openKummerUnits K F S n)
  {X : Scheme.{u}} [IsIntegral X]
  (j : X ⟶ M.C) (hj : DenseRange j)

private theorem genericRootScale_appTop (ζ : rootsOfUnity (n : ℕ) K)
    (a : AdjoinRoot (Polynomial.X ^ (n : ℕ) -
      Polynomial.C (j.denseFieldMap hj (M.ffEquiv (w.val : F))) : Polynomial X.functionField)) :
    (Scheme.ΓSpecIso _).hom
      ((kummerGenericRootScale M S n w j hj ζ).hom.appTop ((Scheme.ΓSpecIso _).inv a)) =
        kummerRootScale (n : ℕ) (j.denseFieldMap hj (M.ffEquiv (w.val : F)))
          (restrictRootsOfUnity (baseToFunctionField (j ≫ M.toBase)) (n : ℕ) ζ) a := by
  let e := kummerRootScale (n : ℕ) (j.denseFieldMap hj (M.ffEquiv (w.val : F)))
    (restrictRootsOfUnity (baseToFunctionField (j ≫ M.toBase)) (n : ℕ) ζ)
  change (Scheme.ΓSpecIso _).hom
    ((Spec.map (CommRingCat.ofHom e.toRingHom)).appTop ((Scheme.ΓSpecIso _).inv a)) = e a
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.toRingHom)) a
  change (Scheme.ΓSpecIso _).inv (e a) =
    (Spec.map (CommRingCat.ofHom e.toRingHom)).appTop ((Scheme.ΓSpecIso _).inv a) at h
  rw [← h, Iso.inv_hom_id_apply]

private theorem genericRootScale_rootSection (ζ : rootsOfUnity (n : ℕ) K)
    (h : X.functionField) :
    let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) -
      Polynomial.C (j.denseFieldMap hj (M.ffEquiv (w.val : F))) : Polynomial X.functionField)
    (kummerGenericRootScale M S n w j hj ζ).hom.appTop
        ((Scheme.ΓSpecIso (.of A)).inv
          (algebraMap X.functionField A h⁻¹ * AdjoinRoot.root _)) =
      (Scheme.ΓSpecIso (.of A)).inv
        (algebraMap X.functionField A (baseToFunctionField (j ≫ M.toBase) ((ζ : Kˣ) : K)) *
          (algebraMap X.functionField A h⁻¹ * AdjoinRoot.root _)) := by
  intro A
  apply (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso (.of A)).hom
      ((kummerGenericRootScale M S n w j hj ζ).hom.appTop
        ((Scheme.ΓSpecIso (.of A)).inv
          (algebraMap X.functionField A h⁻¹ * AdjoinRoot.root _))) =
    (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv
      (algebraMap X.functionField A (baseToFunctionField (j ≫ M.toBase) ((ζ : Kˣ) : K)) *
        (algebraMap X.functionField A h⁻¹ * AdjoinRoot.root _)))
  rw [genericRootScale_appTop, Iso.inv_hom_id_apply, map_mul,
    AlgHom.commutes, kummerRootScale_root]
  exact (mul_left_comm _ _ _).symm

/-- The actual root-scaling automorphism multiplies the distinguished local
root coordinate by the root of unity pulled back from the base field. -/
theorem kummerNormalizationRootScale_localRoot
    (V : X.Opens) [Nonempty V]
    (h : X.functionField)
    (T : Γ((M.openKummerGenericMap S n w j hj).normalization,
      (M.openKummerGenericMap S n w j hj).fromNormalization ⁻¹ᵁ V))
    (hT : (M.openKummerGenericMap S n w j hj).toNormalization.app
      ((M.openKummerGenericMap S n w j hj).fromNormalization ⁻¹ᵁ V) T =
        (Spec (.of (AdjoinRoot (Polynomial.X ^ (n : ℕ) -
          Polynomial.C (j.denseFieldMap hj (M.ffEquiv (w.val : F))) : Polynomial
              X.functionField)))).presheaf.map
          (homOfLE le_top).op ((Scheme.ΓSpecIso _).inv
            (algebraMap X.functionField _ h⁻¹ * AdjoinRoot.root _)))
    (ζ : rootsOfUnity (n : ℕ) K) :
    let f := M.openKummerGenericMap S n w j hj
    let e := kummerNormalizationRootScale M S n w j hj ζ
    let W := f.fromNormalization ⁻¹ᵁ V
    let hW : W ≤ e.hom ⁻¹ᵁ W := by
      change f.fromNormalization ⁻¹ᵁ V ≤ e.hom ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V)
      have hover : e.hom ≫ f.fromNormalization = f.fromNormalization :=
        EtaleFundamentalGroups.Inertia.normalizationSourceIso_hom_fromNormalization _ _ _ _
      rw [← Scheme.Hom.comp_preimage, hover]
    e.hom.appLE W W hW T = f.fromNormalization.app V
      ((j ≫ M.toBase).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv ((ζ : Kˣ) : K))) * T := by
  intro f e W hW
  let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) -
    Polynomial.C (j.denseFieldMap hj (M.ffEquiv (w.val : F))) : Polynomial X.functionField)
  let c : Γ(X, V) :=
    (j ≫ M.toBase).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv ((ζ : Kˣ) : K))
  let q : X.functionField := baseToFunctionField (j ≫ M.toBase) ((ζ : Kˣ) : K)
  let ρ : A := algebraMap X.functionField A h⁻¹ * AdjoinRoot.root _
  have hf : f.toNormalization ⁻¹ᵁ W = ⊤ := by
    change f.toNormalization ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V) = ⊤
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
    exact X.genericExtensionMorphism_preimage_eq_top A V
  have : IsSchemeTheoreticallyDominant f.toNormalization := ⟨f.ker_toNormalization⟩
  have hs : f.toNormalization.appLE W ⊤ hf.ge T = (Scheme.ΓSpecIso (.of A)).inv ρ :=
    appLE_of_app f.toNormalization W hf T _ hT
  have hcval : Scheme.RepresentsOn q c := represents_baseScalar (j ≫ M.toBase) V ((ζ : Kˣ) : K)
  have hcf : f.toNormalization.appLE W ⊤ hf.ge (f.fromNormalization.app V c) =
      (Scheme.ΓSpecIso (.of A)).inv (algebraMap X.functionField A q) :=
    (f.toNormalization.app_eq_restrict_iff hf.ge _ _).mp
      (AlgebraicGeometry.Kummer.regular_generic (X := X) (n : ℕ)
        (j.denseFieldMap hj (M.ffEquiv (w.val : F))) hcval)
  apply section_map_eq_of_generic f.toNormalization
    (kummerGenericRootScale M S n w j hj ζ).hom e.hom
    (toNormalization_kummerNormalizationRootScale M S n w j hj ζ) W hW hf T
    (f.fromNormalization.app V c * T) ((Scheme.ΓSpecIso (.of A)).inv ρ) hs
  calc
    f.toNormalization.appLE W ⊤ hf.ge (f.fromNormalization.app V c * T) =
        f.toNormalization.appLE W ⊤ hf.ge (f.fromNormalization.app V c) *
          f.toNormalization.appLE W ⊤ hf.ge T := map_mul _ _ _
    _ = (Scheme.ΓSpecIso (.of A)).inv (algebraMap X.functionField A q) *
        (Scheme.ΓSpecIso (.of A)).inv ρ := congrArg₂ (· * ·) hcf hs
    _ = (Scheme.ΓSpecIso (.of A)).inv (algebraMap X.functionField A q * ρ) :=
      (map_mul (Scheme.ΓSpecIso (.of A)).inv.hom _ _).symm
    _ = (kummerGenericRootScale M S n w j hj ζ).hom.appTop
        ((Scheme.ΓSpecIso (.of A)).inv ρ) := (genericRootScale_rootSection M S n w j hj ζ h).symm

end AlgebraicCurve.CurveModel.OpenKummer
