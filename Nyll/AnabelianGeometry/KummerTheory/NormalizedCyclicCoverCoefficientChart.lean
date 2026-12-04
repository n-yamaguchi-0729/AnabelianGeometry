module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootFiberTransitivity
public import Nyll.AlgebraicCurves.FunctionFields.Constants.RatFuncConstantExtensionOrders
public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicDeckCoordinates

/-! # Matching the arithmetic and geometric root coordinates -/

public section

noncomputable section

open AlgebraicCurve
open scoped Polynomial RatFunc

attribute [local instance] Polynomial.algebra

namespace AnabelianGeometry.KummerTheory

/-- A rational-function homomorphism is determined by its constants and coordinate. -/
theorem ratFuncRingHom_eq_of_C_X
    {k L : Type*} [Field k] [Field L] {f g : RatFunc k →+* L}
    (hC : ∀ c : k, f (RatFunc.C c) = g (RatFunc.C c)) (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have hpoly (p : Polynomial k) :
      f (algebraMap (Polynomial k) (RatFunc k) p) =
        g (algebraMap (Polynomial k) (RatFunc k) p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq
    | monomial n c =>
      rw [RatFunc.algebraMap_monomial]
      simpa only [map_mul, map_pow] using
        congrArg₂ (· * ·) (hC c) (congrArg (· ^ n) hX)
  apply RingHom.ext
  intro z
  induction z using RatFunc.induction_on with
  | f p q _ => simpa only [map_div₀] using congrArg₂ (· / ·) (hpoly p) (hpoly q)

/-- A cover field map that preserves constants and the original power of the
root is the coefficient extension followed by an actual deck automorphism.
The supplied root determines the scalar, so this applies to a fixed lift. -/
theorem exists_normalizedCyclicCover_coefficientChart
    {k κ : Type} [Field k] [Field κ] [IsAlgClosed κ] [CharZero κ] [Algebra k κ]
    (n : ℕ+) (f : RatFunc k →+* RatFunc κ)
    (hSquare : f.comp (ratFuncPowerHom k n n.pos).toRingHom =
      (ratFuncPowerHom κ n n.pos).toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ))) :
    ∃ (ζ : rootsOfUnity (n : ℕ) κ) (d : RatFunc κ ≃ₐ[κ] RatFunc κ),
      d RatFunc.X = algebraMap κ (RatFunc κ) (ζ.val : κ) * RatFunc.X ∧
      (∀ x, d (ratFuncPowerHom κ n n.pos x) = ratFuncPowerHom κ n n.pos x) ∧
      f = d.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) := by
  have hn : IsUnit ((n : ℕ) : κ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  have hX : f RatFunc.X ^ (n : ℕ) = (RatFunc.X : RatFunc κ) ^ (n : ℕ) := by
    have h := DFunLike.congr_fun hSquare (RatFunc.X : RatFunc k)
    change f (ratFuncPowerHom k n n.pos RatFunc.X) =
      ratFuncPowerHom κ n n.pos (algebraMap (RatFunc k) (RatFunc κ) RatFunc.X) at h
    rwa [ratFuncPowerHom_X, map_pow, ratFunc_constantExtension_map_X, ratFuncPowerHom_X] at h
  obtain ⟨ζ, hζ, _⟩ := EtaleFundamentalGroups.Kummer.existsUnique_rootScale
    (algebraMap κ (RatFunc κ)) n hn (RatFunc.X : RatFunc κ) (f RatFunc.X)
    RatFunc.X_ne_zero hX.symm
  obtain ⟨e, hroot, hcoeff, _⟩ := exists_rationalCyclicDeckCoordinates (k := κ) (n : ℕ) n.pos
  let d := rationalCyclicDeckCoordinate (n : ℕ) e ζ
  have hd := rationalCyclicDeckCoordinate_X (n : ℕ) n.pos e hroot hcoeff ζ
  refine ⟨ζ, d, hd, rationalCyclicDeckCoordinate_coeff (n : ℕ) n.pos e hcoeff ζ, ?_⟩
  apply ratFuncRingHom_eq_of_C_X
  · intro c
    have hconst : algebraMap (RatFunc k) (RatFunc κ) (RatFunc.C c) =
        algebraMap κ (RatFunc κ) (algebraMap k κ c) := by
      rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc κ),
        IsScalarTower.algebraMap_apply k κ (RatFunc κ)]
    have h := DFunLike.congr_fun hSquare (RatFunc.C c)
    change f (ratFuncPowerHom k n n.pos (RatFunc.C c)) =
      ratFuncPowerHom κ n n.pos (algebraMap (RatFunc k) (RatFunc κ) (RatFunc.C c)) at h
    rw [← RatFunc.algebraMap_eq_C, (ratFuncPowerHom k n n.pos).commutes,
      RatFunc.algebraMap_eq_C, hconst, (ratFuncPowerHom κ n n.pos).commutes] at h
    change f (RatFunc.C c) = d (algebraMap (RatFunc k) (RatFunc κ) (RatFunc.C c))
    rwa [hconst, d.commutes]
  · change f RatFunc.X = d (algebraMap (RatFunc k) (RatFunc κ) RatFunc.X)
    rw [ratFunc_constantExtension_map_X, hd]
    exact hζ.symm

/-- If the original base maps and the original cover embeddings land in the
same ambient field, the induced chart map makes the literal power square. -/
theorem normalizedCyclicCover_coefficientChart_square
    {k κ L M Ω : Type} [Field k] [Field κ] [Algebra k κ]
    [Field L] [Field M] [Field Ω]
    (n : ℕ+) (a : RatFunc k →+* Ω) (b : RatFunc κ →+* Ω)
    (C₁ : RatFunc k ≃+* L) (C₂ : RatFunc κ ≃+* M)
    (i₁ : L →+* Ω) (i₂ : M →+* Ω) (f : L →+* M)
    (hbase : b.comp (algebraMap (RatFunc k) (RatFunc κ)) = a)
    (hcover : i₂.comp f = i₁)
    (h₁ : ∀ x, i₁ (C₁ (ratFuncPowerHom k n n.pos x)) = a x)
    (h₂ : ∀ x, i₂ (C₂ (ratFuncPowerHom κ n n.pos x)) = b x) :
    let φ := C₂.symm.toRingHom.comp (f.comp C₁.toRingHom)
    φ.comp (ratFuncPowerHom k n n.pos).toRingHom =
      (ratFuncPowerHom κ n n.pos).toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) := by
  intro φ
  apply RingHom.ext
  intro x
  apply C₂.injective
  apply i₂.injective
  change i₂ (C₂ (C₂.symm (f (C₁ (ratFuncPowerHom k n n.pos x))))) =
    i₂ (C₂ (ratFuncPowerHom κ n n.pos (algebraMap (RatFunc k) (RatFunc κ) x)))
  rw [C₂.apply_symm_apply, h₂]
  exact (DFunLike.congr_fun hcover _).trans ((h₁ x).trans (DFunLike.congr_fun hbase x).symm)

end AnabelianGeometry.KummerTheory
