/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayFactorTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayGenerators
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayReciprocity
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayTransport
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteFiniteQuotients
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# The Artin square for the original semilocal transport

The existing transport preserves the original one-place inclusions. Its
interior coordinates preserve normalized order, so a comparison of the original
arithmetic Frobenius values supplies their Artin square. Boundary coordinates
use the supplied ordinary-unit square. The one-place generation theorem then
proves the square on the whole original semilocal subgroup.

The marked geometric construction must still supply the ray comparison,
boundary unit maps, and Frobenius comparisons. No comparison of full boundary
local factors or global multiplicative field map is assumed here.
-/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

section OnePlace

variable {k K k' K' : Type*} [Field k] [Field K] [Algebra k K]
  [Field k'] [Field K'] [Algebra k' K']

/-- The original semilocal transport preserves the actual one-place family. -/
theorem semilocalRayEquiv_local
    (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
    (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
    (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v))
    (v : Place k K) (x : semilocalRayFactor m v) :
    semilocalRayEquiv m n e hzero φ (localRayToSemilocal m v x) =
      localRayToSemilocal n (e v)
        (semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v) x) := by
  apply Subtype.ext
  apply RestrictedProduct.ext
  intro w
  obtain ⟨u, rfl⟩ := e.surjective w
  refine (semilocalRayEquiv_apply m n e hzero φ (localRayToSemilocal m v x) u).trans ?_
  by_cases hu : u = v
  · subst u
    have hx : (⟨(localRayToSemilocal m v x).val v,
        (localRayToSemilocal m v x).property v⟩ : semilocalRayFactor m v) = x :=
      Subtype.ext (localRayToRestrictedProduct_same m v x.val)
    exact (congrArg
      (fun a => (semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v) a).val) hx).trans
        (localRayToRestrictedProduct_same n (e v)
          (semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v) x).val).symm
  · have heu : e u ≠ e v := fun h => hu (e.injective h)
    have hx : (⟨(localRayToSemilocal m v x).val u,
        (localRayToSemilocal m v x).property u⟩ : semilocalRayFactor m u) = 1 :=
      Subtype.ext (localRayToRestrictedProduct_of_ne m v u x.val hu)
    exact (congrArg
      (fun a => (semilocalRayFactorEquiv m n u (e u) (hzero u) (φ u) a).val) hx).trans
        ((congrArg Subtype.val
          (map_one (semilocalRayFactorEquiv m n u (e u) (hzero u) (φ u)))).trans
          (localRayToRestrictedProduct_of_ne n (e v) (e u)
            (semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v) x).val heu).symm)

end OnePlace

section Reciprocity

variable {k K k' K' : Type*}
  [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K] [HasPrincipalDivisors k K]
  [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  [Algebra (RatFunc k') K'] [IsScalarTower k' (RatFunc k') K']
  [FunctionField k' K'] [HasPrincipalDivisors k' K']

/-- The original Frobenius and ordinary-unit comparisons give the Artin
square for every actual allowed coordinate. -/
theorem localRayAbsoluteArtin_semilocalRayFactorEquiv
    (m : Modulus k K) (n : Modulus k' K') (v : Place k K) (w : Place k' K')
    (hzero : m v = 0 ↔ n w = 0)
    (φ : m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n w)
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n))
    (hfrob : ∀ hv : m v = 0, ρ (arithmeticRayFrobenius m v hv) =
      arithmeticRayFrobenius n w (hzero.mp hv))
    (hunit : ∀ (hv : m v ≠ 0) (a : localRayFactorUnits m v),
      localRayAbsoluteArtin n w (φ hv a).val = ρ (localRayAbsoluteArtin m v a.val))
    (a : semilocalRayFactor m v) :
    localRayAbsoluteArtin n w (semilocalRayFactorEquiv m n v w hzero φ a).val =
      ρ (localRayAbsoluteArtin m v a.val) := by
  by_cases hv : m v = 0
  · rw [localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow n w (hzero.mp hv),
      localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow m v hv,
      semilocalRayFactorEquiv_order, map_zpow, hfrob hv]
  · exact (congrArg (localRayAbsoluteArtin n w)
      (semilocalRayFactorEquiv_boundary m n v w hzero φ hv a)).trans
        (hunit hv ⟨a.val, a.property (Finsupp.mem_support_iff.mpr hv)⟩)

/-- The actual one-place semilocal inclusion has its original local Artin symbol. -/
theorem semilocalRayArtin_localRayToSemilocal
    (m : Modulus k K) (v : Place k K) (a : semilocalRayFactor m v) :
    semilocalRayArtin m (localRayToSemilocal m v a) = localRayAbsoluteArtin m v a.val := rfl

/-- Original Frobenius and boundary unit symbols determine the Artin square
on the entire original semilocal ray subgroup. -/
theorem semilocalRayArtin_comp_equiv
    (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
    (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
    (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v))
    (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
      (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n))
    (hfrob : ∀ (v : Place k K) (hv : m v = 0),
      ρ (arithmeticRayFrobenius m v hv) = arithmeticRayFrobenius n (e v) ((hzero v).mp hv))
    (hunit : ∀ (v : Place k K) (hv : m v ≠ 0) (a : localRayFactorUnits m v),
      localRayAbsoluteArtin n (e v) (φ v hv a).val =
        ρ (localRayAbsoluteArtin m v a.val)) :
    (semilocalRayArtin n).comp (semilocalRayEquiv m n e hzero φ).toMonoidHom =
      ρ.toMonoidHom.comp (semilocalRayArtin m) := by
  apply semilocalRay_hom_ext m
  intro v a
  change semilocalRayArtin n
      (semilocalRayEquiv m n e hzero φ (localRayToSemilocal m v a)) =
    ρ (semilocalRayArtin m (localRayToSemilocal m v a))
  rw [semilocalRayEquiv_local, semilocalRayArtin_localRayToSemilocal,
    semilocalRayArtin_localRayToSemilocal]
  exact localRayAbsoluteArtin_semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v)
    ρ (hfrob v) (hunit v) a

end Reciprocity

end FunctionField.RayClass
