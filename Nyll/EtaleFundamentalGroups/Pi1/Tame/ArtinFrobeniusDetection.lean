/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.NativeSourceAbelianComparison
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildRayComparison
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Iso

/-!
# Original closed-point Artin values detect actual tame abelian maps

The existing boundary-wild ray comparison and the actual tame-cover quotient
carry the original ray class group to the abelianization of the actual tame
fundamental group. Their representative formulas identify this map on every
original generic Galois element, and their proved isomorphisms supply its
surjectivity.

Interior arithmetic Artin values therefore detect continuous homomorphisms
from the whole tame abelianization. The original proper point-place
correspondence then reindexes this detector by the original closed points of
the open curve. No geometric point-section comparison or arithmetic marking
is assumed by this reindexing.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace LocalClassFieldTheory ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  Inertia.smoothOpenCurve

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "Πt" => π₁ᵗ(c, j, η)
local notation "m" => Inertia.openSourceBoundaryModulus c j
local notation "R" => localAbsoluteAbelianProfinite F ⧸ FunctionField.RayClass.artinRaySubgroup m
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The original ray quotient maps to the abelianization of the actual tame
fibre-functor group through the proved boundary-wild and tame comparisons. -/
noncomputable def rayClassToTameAbelian :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    R →ₜ* TopologicalAbelianization Πt := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact (ContinuousMonoidHom.toContinuousMonoidHom
    (TopologicalAbelianization.congr (tameQuotientEquiv c j))).comp
      (ContinuousMonoidHom.toContinuousMonoidHom (boundaryWildRayEquiv c j).symm)

/-- Surjectivity comes from the original geometric quotient comparisons. -/
theorem rayClassToTameAbelian_surjective :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Surjective (rayClassToTameAbelian c j) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact (TopologicalAbelianization.congr (tameQuotientEquiv c j)).surjective.comp
    (boundaryWildRayEquiv c j).symm.surjective

/-- The original ray comparison is injective, since both geometric
comparisons in its definition are actual continuous group equivalences. -/
theorem rayClassToTameAbelian_injective :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Injective (rayClassToTameAbelian c j) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact (TopologicalAbelianization.congr (tameQuotientEquiv c j)).injective.comp
    (boundaryWildRayEquiv c j).symm.injective

/-- The existing original ray comparison, promoted using its proved
bijectivity. Its forward map remains the already owned continuous homomorphism. -/
noncomputable def rayClassTameAbelianEquiv :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    R ≃ₜ* TopologicalAbelianization Πt := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    (rayClassToTameAbelian c j).toMonoidHom
    (rayClassToTameAbelian c j).continuous_toFun
    ⟨rayClassToTameAbelian_injective c j, rayClassToTameAbelian_surjective c j⟩

/-- The continuous equivalence evaluates by the same original ray map. -/
@[simp] theorem rayClassTameAbelianEquiv_apply :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F] (a : R),
    rayClassTameAbelianEquiv c j a = rayClassToTameAbelian c j a := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors a
  rfl

/-- An original generic Galois representative goes to its original actual
tame projection, followed by the actual abelianization. -/
theorem rayClassToTameAbelian_absolute_mk :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (σ : Gal(Ω/F)),
    rayClassToTameAbelian c j
      (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m) (Ab Gal(Ω/F) σ)) =
      Ab Πt (tameProjection c j η (fieldSourceAbsoluteGaloisHom F Ω p σ)) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors σ
  change TopologicalAbelianization.congr (tameQuotientEquiv c j)
    ((boundaryWildRayEquiv c j).symm
      (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m) (Ab Gal(Ω/F) σ))) = _
  rw [← boundaryWildRayEquiv_absolute_mk c j σ,
    ContinuousMulEquiv.symm_apply_apply, TopologicalAbelianization.congr_apply_mk,
    tameQuotientEquiv_projection]
  rfl

/-- The original ray comparison commutes with the supplied closure comparison
and its literal transport to the chosen geometric point. -/
theorem rayClassTameAbelianEquiv_absolute_point_transport
    (L : Type u) [Field L] [Algebra F L] [IsSepClosure F L] [IsSepClosed L]
    (e : SeparableClosure F ≃ₐ[F] L)
    (x : Spec (.of L) ⟶ U) (hpoint : ξ F L ≫ p = x) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (a : localAbsoluteAbelianProfinite F),
    TopologicalAbelianization.congr
        (tameBasepointChange c j
          (fieldSourceClosureFiberIso p e ≪≫ eqToIso (congrArg fiber hpoint)))
        (rayClassTameAbelianEquiv c j
          (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m) a)) =
      TopologicalAbelianization.map (tameProjection c j x)
        (hpoint ▸ nativeSourceAbelianHomOfClosure p e a) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors a
  subst x
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(SeparableClosure F/F) a
  simp only [eqToIso_refl, Iso.trans_refl]
  rw [rayClassTameAbelianEquiv_apply, rayClassToTameAbelian_absolute_mk]
  change TopologicalAbelianization.congr (tameBasepointChange c j (fieldSourceClosureFiberIso p e))
      (Ab π₁ᵗ(c, j, ξ F Ω ≫ p)
        (tameProjection c j (ξ F Ω ≫ p) (fieldSourceAbsoluteGaloisHom F Ω p σ))) = _
  rw [TopologicalAbelianization.congr_apply_mk, nativeSourceAbelianHomOfClosure_mk,
    TopologicalAbelianization.map_apply_mk, tameBasepointChange_projection]
  exact congrArg
    (fun γ : π₁ᵉᵗ(ξ F L ≫ p) =>
      TopologicalAbelianization.mk π₁ᵗ(c, j, ξ F L ≫ p)
        (tameProjection c j (ξ F L ≫ p) γ))
    (fieldSourceClosureGroupEquiv_galois p e σ)

/-- The original order-one local Artin class at an interior place, in the
abelianization of the actual tame group. -/
noncomputable def tameInteriorArtinFrobenius :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (v : Place k F) (_hv : m v = 0),
    TopologicalAbelianization Πt := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors v hv
  exact rayClassToTameAbelian c j (FunctionField.RayClass.arithmeticRayFrobenius m v hv)

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

/-- Original interior Artin Frobenius values determine a continuous map on
the full actual tame abelianization, including its arithmetic quotient. -/
theorem tameAbelianHom_ext_interiorArtinFrobenius :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (f g : TopologicalAbelianization Πt →ₜ* A),
    (∀ (v : Place k F) (hv : m v = 0),
      f (tameInteriorArtinFrobenius c j v hv) =
        g (tameInteriorArtinFrobenius c j v hv)) → f = g := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors f g hfrob
  have hcomp : f.comp (rayClassToTameAbelian c j) =
      g.comp (rayClassToTameAbelian c j) := by
    apply FunctionField.RayClass.rayAbelianHom_ext_arithmeticFrobenius m
    intro v hv
    exact hfrob v hv
  apply DFunLike.ext
  intro a
  obtain ⟨b, rfl⟩ := rayClassToTameAbelian_surjective c j a
  exact DFunLike.congr_fun hcomp b

/-- The same original Artin value, indexed by an actual closed point of
the open curve. Its zero modulus exponent is supplied by the open immersion. -/
noncomputable def tameClosedPointArtinFrobenius (x : closedPoints U) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    TopologicalAbelianization Πt := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  have hx : m (Inertia.closedPointPlace (j ≫ c) x) = 0 :=
    (Inertia.openSourceBoundaryModulus_eq_zero_iff c j _).mpr
      (Inertia.closedPointPlace_not_mem_openSourceBoundary c j x)
  exact tameInteriorArtinFrobenius c j (Inertia.closedPointPlace (j ≫ c) x) hx

/-- The original closed points of the open curve suffice: the proved
point-place correspondence supplies every interior place used by Artin
detection. -/
theorem tameAbelianHom_ext_closedPointArtinFrobenius :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (f g : TopologicalAbelianization Πt →ₜ* A),
    (∀ x : closedPoints U,
      f (tameClosedPointArtinFrobenius c j x) =
        g (tameClosedPointArtinFrobenius c j x)) → f = g := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors f g hfrob
  apply tameAbelianHom_ext_interiorArtinFrobenius c j f g
  intro v hv
  have hinterior : v ∉ Inertia.openSourceBoundaryPlaces c j :=
    (Inertia.openSourceBoundaryModulus_eq_zero_iff c j v).mp hv
  obtain ⟨x, hx⟩ := Inertia.exists_closedPointPlace_of_not_mem_openSourceBoundary c j v hinterior
  subst v
  exact hfrob x

end EtaleFundamentalGroups.Tame
