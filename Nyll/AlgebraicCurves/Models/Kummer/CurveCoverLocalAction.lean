/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Kummer.CurveCoverAction
public import Nyll.AlgebraicCurves.Geometry.Schemes.Kummer.RootFromNormalizationKummerUniqueLift
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationSourceIso
public import Nyll.SchemeTheory.Morphisms.AppLECongr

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

namespace JacobianVarieties.Kummer

/-- Equal scheme morphisms induce equal restricted section maps. -/
theorem appLE_congr_hom {S N : Scheme.{u}} {g g' : S ⟶ N}
    (hgg : g = g') (W : N.Opens) (V : S.Opens)
    (hg : V ≤ g ⁻¹ᵁ W) (hg' : V ≤ g' ⁻¹ᵁ W) :
    g.appLE W V hg = g'.appLE W V hg' :=
  _root_.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom hgg W V hg hg'

/-- Recover the whole-source restriction from a section pullback. -/
theorem appLE_of_app {S N : Scheme.{u}} (f : S ⟶ N)
    (W : N.Opens) (hf : f ⁻¹ᵁ W = ⊤) (s : Γ(N, W)) (t : Γ(S, ⊤))
    (hs : f.app W s = S.presheaf.map (homOfLE le_top).op t) :
    f.appLE W ⊤ hf.ge s = t :=
  (f.app_eq_restrict_iff hf.ge s t).mp hs

end JacobianVarieties.Kummer

namespace AlgebraicCurve.CurveModel

private theorem appLE_commutation {S N : Scheme.{u}}
    (f : S ⟶ N) (eS : S ⟶ S) (eN : N ⟶ N) (hc : f ≫ eN = eS ≫ f)
    (W : N.Opens) (hW : W ≤ eN ⁻¹ᵁ W) (hf : ⊤ ≤ f ⁻¹ᵁ W) :
    eN.appLE W W hW ≫ f.appLE W ⊤ hf =
      f.appLE W ⊤ hf ≫ eS.appTop := by
  have heS : eS.appTop = eS.appLE ⊤ ⊤ le_top := eS.app_eq_appLE
  have hleft := Scheme.Hom.appLE_comp_appLE f eN W W ⊤ hW hf
  have hright := Scheme.Hom.appLE_comp_appLE eS f W ⊤ ⊤ hf le_top
  rw [heS]
  exact hleft.trans ((appLE_congr_hom hc W ⊤ _ _).trans hright.symm)

private theorem appLE_injective_of_preimage_top {S N : Scheme.{u}} (f : S ⟶ N)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    (W : N.Opens) (hf : f ⁻¹ᵁ W = ⊤) :
    Function.Injective (f.appLE W ⊤ hf.ge) := by
  have h := f.app_injective W
  rw [f.app_eq_appLE] at h
  exact (f.appLE_congr le_rfl rfl hf (fun q => Function.Injective q)).mp h

theorem section_map_eq_of_generic {S N : Scheme.{u}}
    (f : S ⟶ N) [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    (eS : S ⟶ S) (eN : N ⟶ N) (hc : f ≫ eN = eS ≫ f)
    (W : N.Opens) (hW : W ≤ eN ⁻¹ᵁ W) (hf : f ⁻¹ᵁ W = ⊤)
    (s t : Γ(N, W)) (ρ : Γ(S, ⊤))
    (hs : f.appLE W ⊤ hf.ge s = ρ)
    (ht : f.appLE W ⊤ hf.ge t = eS.appTop ρ) :
    eN.appLE W W hW s = t := by
  apply appLE_injective_of_preimage_top f W hf
  have happ := ConcreteCategory.congr_hom (appLE_commutation f eS eN hc W hW hf.ge) s
  change f.appLE W ⊤ hf.ge (eN.appLE W W hW s) = eS.appTop (f.appLE W ⊤ hf.ge s) at happ
  exact happ.trans ((congrArg eS.appTop hs).trans ht.symm)

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) (n : ℕ+) (u : Pic0.kummerUnits K F n)

theorem represents_baseScalar {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of K))
    (V : X.Opens) (a : K) :
    Scheme.RepresentsOn (baseToFunctionField p a)
      (p.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv a)) := by
  intro x hx
  rw [baseToFunctionField_apply_eq_algebraMap_stalk p x a]
  exact congrArg (algebraMap (X.presheaf.stalk x) X.functionField)
    (X.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) x hx
      (p.appTop ((Scheme.ΓSpecIso (.of K)).inv a)))

private theorem genericRootScale_appTop (ζ : rootsOfUnity (n : ℕ) K)
    (a : AdjoinRoot (Polynomial.X ^ (n : ℕ) -
      Polynomial.C (M.ffEquiv (u.val : F)) : Polynomial M.C.functionField)) :
    (Scheme.ΓSpecIso _).hom
      ((M.kummerGenericRootScale n u ζ).hom.appTop ((Scheme.ΓSpecIso _).inv a)) =
        kummerRootScale (n : ℕ) (M.ffEquiv (u.val : F))
          (restrictRootsOfUnity (baseToFunctionField M.toBase) (n : ℕ) ζ) a := by
  let e := kummerRootScale (n : ℕ) (M.ffEquiv (u.val : F))
    (restrictRootsOfUnity (baseToFunctionField M.toBase) (n : ℕ) ζ)
  change (Scheme.ΓSpecIso _).hom
    ((Spec.map (CommRingCat.ofHom e.toRingHom)).appTop ((Scheme.ΓSpecIso _).inv a)) = e a
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.toRingHom)) a
  change (Scheme.ΓSpecIso _).inv (e a) =
    (Spec.map (CommRingCat.ofHom e.toRingHom)).appTop ((Scheme.ΓSpecIso _).inv a) at h
  rw [← h, Iso.inv_hom_id_apply]

private theorem genericRootScale_rootSection (ζ : rootsOfUnity (n : ℕ) K)
    (h : M.C.functionField) :
    let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) -
      Polynomial.C (M.ffEquiv (u.val : F)) : Polynomial M.C.functionField)
    (M.kummerGenericRootScale n u ζ).hom.appTop
        ((Scheme.ΓSpecIso (.of A)).inv
          (algebraMap M.C.functionField A h⁻¹ * AdjoinRoot.root _)) =
      (Scheme.ΓSpecIso (.of A)).inv
        (algebraMap M.C.functionField A (baseToFunctionField M.toBase ((ζ : Kˣ) : K)) *
          (algebraMap M.C.functionField A h⁻¹ * AdjoinRoot.root _)) := by
  intro A
  apply (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso (.of A)).hom
      ((M.kummerGenericRootScale n u ζ).hom.appTop
        ((Scheme.ΓSpecIso (.of A)).inv
          (algebraMap M.C.functionField A h⁻¹ * AdjoinRoot.root _))) =
    (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv
      (algebraMap M.C.functionField A (baseToFunctionField M.toBase ((ζ : Kˣ) : K)) *
        (algebraMap M.C.functionField A h⁻¹ * AdjoinRoot.root _)))
  rw [genericRootScale_appTop, Iso.inv_hom_id_apply, map_mul,
    AlgHom.commutes, kummerRootScale_root]
  exact (mul_left_comm _ _ _).symm

/-- The actual root-scaling automorphism multiplies the distinguished local
root coordinate by the root of unity pulled back from the base field. -/
theorem kummerNormalizationRootScale_localRoot
    (V : M.C.Opens) [Nonempty V]
    (h : M.C.functionField)
    (T : Γ((M.kummerGenericMap n u).normalization,
      (M.kummerGenericMap n u).fromNormalization ⁻¹ᵁ V))
    (hT : (M.kummerGenericMap n u).toNormalization.app
      ((M.kummerGenericMap n u).fromNormalization ⁻¹ᵁ V) T =
        (Spec (.of (AdjoinRoot (Polynomial.X ^ (n : ℕ) -
          Polynomial.C (M.ffEquiv (u.val : F)) : Polynomial M.C.functionField)))).presheaf.map
          (homOfLE le_top).op ((Scheme.ΓSpecIso _).inv
            (algebraMap M.C.functionField _ h⁻¹ * AdjoinRoot.root _)))
    (ζ : rootsOfUnity (n : ℕ) K) :
    let f := M.kummerGenericMap n u
    let e := M.kummerNormalizationRootScale n u ζ
    let W := f.fromNormalization ⁻¹ᵁ V
    let hW : W ≤ e.hom ⁻¹ᵁ W := by
      change f.fromNormalization ⁻¹ᵁ V ≤ e.hom ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V)
      have hover : e.hom ≫ f.fromNormalization = f.fromNormalization :=
        EtaleFundamentalGroups.Inertia.normalizationSourceIso_hom_fromNormalization _ _ _ _
      rw [← Scheme.Hom.comp_preimage, hover]
    e.hom.appLE W W hW T = f.fromNormalization.app V
      (M.toBase.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv ((ζ : Kˣ) : K))) * T := by
  intro f e W hW
  let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) -
    Polynomial.C (M.ffEquiv (u.val : F)) : Polynomial M.C.functionField)
  let c : Γ(M.C, V) :=
    M.toBase.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv ((ζ : Kˣ) : K))
  let q : M.C.functionField := baseToFunctionField M.toBase ((ζ : Kˣ) : K)
  let ρ : A := algebraMap M.C.functionField A h⁻¹ * AdjoinRoot.root _
  have hf : f.toNormalization ⁻¹ᵁ W = ⊤ := by
    change f.toNormalization ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V) = ⊤
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
    exact M.C.genericExtensionMorphism_preimage_eq_top A V
  have : IsSchemeTheoreticallyDominant f.toNormalization := ⟨f.ker_toNormalization⟩
  have hs : f.toNormalization.appLE W ⊤ hf.ge T = (Scheme.ΓSpecIso (.of A)).inv ρ :=
    appLE_of_app f.toNormalization W hf T _ hT
  have hcval : Scheme.RepresentsOn q c := represents_baseScalar M.toBase V ((ζ : Kˣ) : K)
  have hcf : f.toNormalization.appLE W ⊤ hf.ge (f.fromNormalization.app V c) =
      (Scheme.ΓSpecIso (.of A)).inv (algebraMap M.C.functionField A q) :=
    (f.toNormalization.app_eq_restrict_iff hf.ge _ _).mp
      (AlgebraicGeometry.Kummer.regular_generic (X := M.C) (n : ℕ)
        (M.ffEquiv (u.val : F)) hcval)
  apply section_map_eq_of_generic f.toNormalization
    (M.kummerGenericRootScale n u ζ).hom e.hom
    (M.toNormalization_kummerNormalizationRootScale n u ζ) W hW hf T
    (f.fromNormalization.app V c * T) ((Scheme.ΓSpecIso (.of A)).inv ρ) hs
  calc
    f.toNormalization.appLE W ⊤ hf.ge (f.fromNormalization.app V c * T) =
        f.toNormalization.appLE W ⊤ hf.ge (f.fromNormalization.app V c) *
          f.toNormalization.appLE W ⊤ hf.ge T := map_mul _ _ _
    _ = (Scheme.ΓSpecIso (.of A)).inv (algebraMap M.C.functionField A q) *
        (Scheme.ΓSpecIso (.of A)).inv ρ := congrArg₂ (· * ·) hcf hs
    _ = (Scheme.ΓSpecIso (.of A)).inv (algebraMap M.C.functionField A q * ρ) :=
      (map_mul (Scheme.ΓSpecIso (.of A)).inv.hom _ _).symm
    _ = (M.kummerGenericRootScale n u ζ).hom.appTop
        ((Scheme.ΓSpecIso (.of A)).inv ρ) := (genericRootScale_rootSection M n u ζ h).symm

end AlgebraicCurve.CurveModel
