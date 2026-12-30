/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.FiniteMapFibreRiemannRochGenus
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelRiemannRoch
import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusOriginalBase

/-! # The native genus determines all geometric fibres -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve

open NeronModelInfra

theorem forall_geometricFibre_riemannRoch_imp_eq_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) (_𝔉 : SmoothProperCurve.FiniteMapData c ε)
    (g : ℕ)
    (hg : ∀ (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ C)
      (_ : e.hom ≫ c = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g) :
    ∀ (k' : Type u) [Field k'] [IsAlgClosed k'] (s : Spec (CommRingCat.of k') ⟶ Spec
      (CommRingCat.of k))
      (L : Type u) [Field L] [Algebra k' L] (M : CurveModel k' L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k' L) (g' : ℕ),
      (∀ D : Divisor k' L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let A := (baseToFunctionField c).toAlgebra
  obtain ⟨curve, finite⟩ := literalCurveModel_functionField_properties c
  obtain ⟨D₀, n, rr⟩ := exists_canonicalDivisor_genus_riemannRoch k C.functionField
  let M₀ := literalCurveModel c
  have native : geometricGenus k c = g :=
    (geometricGenus_eq_nativeFunctionField k c).trans
      ((M₀.eq_genusFF_of_forall_ell_sub_ell_eq rr).symm.trans
        (hg _ M₀ (Iso.refl C) (Category.id_comp _) D₀ n rr))
  intro k' _ _ s L _ _ M e base D₁ n' rr'
  obtain ⟨a, rfl⟩ : ∃ a : CommRingCat.of k ⟶ CommRingCat.of k', Spec.map a = s :=
    ⟨Spec.preimage s, Spec.map_preimage s⟩
  let _ := a.hom.toAlgebra
  exact (rr_genus_of_iso (pullback.snd c (Spec.map a)) M e base rr').trans
    ((geometricGenus_eq_genusFF_baseChange k c k').symm.trans native)

end AlgebraicGeometry.SmoothProperCurve
