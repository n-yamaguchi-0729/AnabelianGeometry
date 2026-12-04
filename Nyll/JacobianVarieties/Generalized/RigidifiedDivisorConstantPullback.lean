/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierIdealConstantPullback
public import Nyll.JacobianVarieties.Generalized.EffectiveDivisorRigidification
public import Nyll.JacobianVarieties.Generalized.PicardGroupFunctor
public import Nyll.JacobianVarieties.Generalized.RigidifiedIdealPullbackComparison

/-! # Constant-field pullback of canonically rigidified divisor classes -/

@[expose] public section

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

namespace AlgebraicCurve.CurveModel

variable {K L : Type u} [Field K] [Field L] {F : Type v} {F' : Type w}
    [Field F] [Field F'] [Algebra K L] [Algebra K F] [Algebra L F'] [Algebra K F']
    [Algebra F F'] [IsScalarTower K L F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F'] [Algebra.IsSeparable K L] [HasPrincipalDivisors L F']
    (M : CurveModel K F) (N : CurveModel L F') (f : N.C ⟶ M.C)
    [IsIntegralHom f] [FormallyUnramified f] [LocallyOfFiniteType f]
    (hf : DenseRange f)
    (hfield : ∀ a : F, N.ffEquiv (algebraMap F F' a) = f.functionFieldMap hf (M.ffEquiv a))
    (hgen : Algebra.adjoin F (Set.range (algebraMap L F')) = ⊤)
    (I : M.C.IdealSheafData) (hI : I.IsInvertible) (hI' : (I.comap f).IsInvertible)

local notation "pb" => MonoidHom.toAdditive
  (classesPullbackHom f (I.comapSubschemeTo f) (Eq.symm (I.comapSubschemeTo_subschemeι f)))

include hf hfield hgen in
private theorem pullback_rigidifiedDivisorHom_effective
    (E : Modulus K F) (hE : ∀ q, E q ≠ 0 → M.cartierModulus I hI q = 0) :
    pb (M.rigidifiedDivisorHom I hI E.toDivisor) =
      N.rigidifiedDivisorHom (I.comap f) hI' (Divisor.pullbackConstants L F' E.toDivisor) := by
  let J := M.pointIdealProduct E
  let J' := J.comap f
  have hJ : J.IsInvertible := M.pointIdealProduct_isInvertible E
  have hJ' : J'.IsInvertible := by
    have hEq := M.comap_eq_pointIdealProduct_restrictConstants N f hf hfield hgen J hJ
    change (J.comap f).IsInvertible
    rw [hEq]
    exact N.pointIdealProduct_isInvertible _
  have hmod : M.cartierModulus J hJ = E := M.cartierModulus_pointIdealProduct E
  have ha := M.pointIdealProduct_avoids_modulus I hI E hE
  have ha' (z : (I.comap f).subscheme) :
      (I.comap f).subschemeι.base z ∉ J'.support := by
    intro hz
    change (I.comap f).subschemeι z ∈ (J.comap f).support at hz
    rw [Scheme.IdealSheafData.support_comap] at hz
    have hw := congrArg (fun g : (I.comap f).subscheme ⟶ M.C => g z)
      (I.comapSubschemeTo_subschemeι f)
    apply ha (I.comapSubschemeTo f z)
    exact hw ▸ hz
  have hdiv := M.cartierModulus_toDivisor_comap_of_constantExtension N f hf hfield hgen J hJ hJ'
  rw [hmod] at hdiv
  rw [← hdiv, M.rigidifiedDivisorHom_effective I hI E hE,
    N.rigidifiedDivisorHom_cartierModulus (I.comap f) hI' J' hJ' ha']
  apply congrArg Additive.ofMul
  exact (classOf_eq_iff _ _).mpr
    ⟨ofInvertibleIdealPullbackIsoOfEq f (I.comapSubschemeTo f)
      (I.comapSubschemeTo_subschemeι f).symm J hJ ha J' hJ' ha' rfl⟩

include hf hfield hgen in
/-- For every signed divisor away from the full modulus, constant-field
conorm corresponds to pullback of its canonically rigidified line-bundle class. -/
theorem pullback_rigidifiedDivisorHom_of_constantExtension
    (E : (M.cartierModulus I hI).divAway) :
    pb (M.rigidifiedDivisorHom I hI E.val) =
      N.rigidifiedDivisorHom (I.comap f) hI' (Divisor.pullbackConstants L F' E.val) := by
  let P : Modulus K F := E.val.mapRange Int.toNat rfl
  let Q : Modulus K F := (-E.val).mapRange Int.toNat rfl
  have hbreak : E.val = P.toDivisor - Q.toDivisor := by
    ext w
    rw [Finsupp.sub_apply, Modulus.toDivisor_apply, Modulus.toDivisor_apply]
    change E.val w = ((E.val w).toNat : ℤ) - (((-E.val) w).toNat : ℤ)
    rw [Finsupp.neg_apply]
    omega
  have hP (q : Place K F) (hq : P q ≠ 0) : M.cartierModulus I hI q = 0 := by
    by_contra hn
    apply hq
    change (E.val q).toNat = 0
    rw [E.property q hn]
    rfl
  have hQ (q : Place K F) (hq : Q q ≠ 0) : M.cartierModulus I hI q = 0 := by
    by_contra hn
    apply hq
    change ((-E.val) q).toNat = 0
    rw [Finsupp.neg_apply, E.property q hn, neg_zero]
    rfl
  rw [hbreak, map_sub, map_sub, map_sub, map_sub,
    pullback_rigidifiedDivisorHom_effective M N f hf hfield hgen I hI hI' P hP,
    pullback_rigidifiedDivisorHom_effective M N f hf hfield hgen I hI hI' Q hQ]

end AlgebraicCurve.CurveModel
