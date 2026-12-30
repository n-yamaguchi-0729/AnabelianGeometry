/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.CurveBoundaryArtinSeparation
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationClosureInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SuppliedClosureComparison
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization

/-!
# Full Artin inertia in the original supplied first quotient

The actual closure equivalence transports the original integral-closure
prime and its full inertia. The constructed generic-fiber comparison and
the original first-quotient map then give the same full inertia image in
the abelianization used by the original section families.

The resulting infinitude and finite-intersection theorems retain the
supplied closure, the original generic map and the original first quotient.
No closure comparison or equality of inertia images is an input hypothesis.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve FunctionField
open ProCGroups.Abelian

namespace EtaleFundamentalGroups.Inertia

universe u v

section FirstComparison

variable (X : Scheme.{u}) [IsIntegral X]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(X.genericExtensionMorphism Ω) →ₜ* Γ)

/-- The actual generic-fiber comparison followed by the actual first
quotient gives this isomorphism of arithmetic abelianizations. -/
def nativeToSuppliedFirstAbelianizationEquiv :
    TopologicalAbelianization
        (π₁ᵉᵗ(X.genericExtensionMorphism (AlgebraicClosure X.functionField))) ≃ₜ*
      TopologicalAbelianization (ArithmeticFirstQuotient π.toMonoidHom.ker) :=
  (TopologicalAbelianization.congr (nativeToSuppliedGenericGroupEquiv X Ω)).trans
    (arithmeticFirstAbelianizationEquiv π.toMonoidHom.ker).symm

/-- The comparison uses the same original representative at both stages. -/
theorem nativeToSuppliedFirstAbelianizationEquiv_apply_mk
    (g : π₁ᵉᵗ(X.genericExtensionMorphism (AlgebraicClosure X.functionField))) :
    nativeToSuppliedFirstAbelianizationEquiv X Ω π (TopologicalAbelianization.mk _ g) =
      TopologicalAbelianization.mk _
        (arithmeticFirstMk π.toMonoidHom.ker (nativeToSuppliedGenericGroupEquiv X Ω g)) := rfl

end FirstComparison

attribute [local instance]
  AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring

section InertiaImage

variable {k : Type v} [Field k] [Finite k]
  (X : Scheme.{u}) [IsIntegral X]
  [Algebra k X.functionField] [Algebra (RatFunc k) X.functionField]
  [IsScalarTower k (RatFunc k) X.functionField] [FunctionField k X.functionField]
  [HasPrincipalDivisors k X.functionField]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosed Ω]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(X.genericExtensionMorphism Ω) →ₜ* Γ)

/-- The image of full inertia at the literal supplied-closure prime,
through the original generic map, first quotient and abelianization. -/
def originalFirstPlaceInertiaImage (v : Place k X.functionField)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) :
    Subgroup (TopologicalAbelianization (ArithmeticFirstQuotient π.toMonoidHom.ker)) := by
  let : MulSemiringAction Gal(Ω/X.functionField)
      (integralClosure v.toValuationSubring Ω) :=
    IsIntegralClosure.MulSemiringAction v.toValuationSubring X.functionField Ω
      (integralClosure v.toValuationSubring Ω)
  exact (Q.inertia Gal(Ω/X.functionField)).map
    (((TopologicalAbelianization.mkₜ _).comp
      (arithmeticFirstMk π.toMonoidHom.ker)).comp
      (fieldSourceAbsoluteGaloisHom X.functionField Ω
        (X.fromSpecStalk (genericPoint X)))).toMonoidHom

/-- The native full Artin-unit image becomes precisely the original
normalization inertia image in the abelianized supplied first quotient. -/
theorem native_fullInertiaImage_eq_original_first_image
    (v : Place k X.functionField)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal] :
    let _ : MulSemiringAction Gal(Ω/X.functionField)
        (integralClosure v.toValuationSubring Ω) :=
      IsIntegralClosure.MulSemiringAction v.toValuationSubring X.functionField Ω
        (integralClosure v.toValuationSubring Ω)
    (curveFullInertiaImage X v).map
        (nativeToSuppliedFirstAbelianizationEquiv X Ω π).toMonoidHom =
      (Q.inertia Gal(Ω/X.functionField)).map
        (((TopologicalAbelianization.mkₜ _).comp
          (arithmeticFirstMk π.toMonoidHom.ker)).comp
          (fieldSourceAbsoluteGaloisHom X.functionField Ω
            (X.fromSpecStalk (genericPoint X)))).toMonoidHom := by
  intro action
  let K := X.functionField
  let Ω₀ := SeparableClosure K
  let e := IsSepClosure.equiv K Ω₀ Ω
  let eN := (e.restrictScalars v.toValuationSubring).mapIntegralClosure
  let q := Q.comap eN.toRingHom
  have : q.IsMaximal := Ideal.comap_isMaximal_of_surjective eN.toRingHom eN.surjective
  let : MulSemiringAction Gal(Ω₀/K) (integralClosure v.toValuationSubring Ω₀) :=
    IsIntegralClosure.MulSemiringAction v.toValuationSubring K Ω₀
      (integralClosure v.toValuationSubring Ω₀)
  have hI : (q.inertia Gal(Ω₀/K)).map (AlgEquiv.autCongr e).toMonoidHom =
      Q.inertia Gal(Ω/K) := normalizationInertia_map_autCongr v.toValuationSubring K Ω₀ Ω e Q
  rw [curveFullInertiaImage_eq_originalNormalization X v q, ← hI,
    Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun f : Gal(Ω₀/K) →*
    TopologicalAbelianization (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
      (q.inertia Gal(Ω₀/K)).map f)
  ext σ
  change nativeToSuppliedFirstAbelianizationEquiv X Ω π
    (TopologicalAbelianization.mk _ (genericAbsoluteGaloisHom X σ)) = _
  rw [nativeToSuppliedFirstAbelianizationEquiv_apply_mk,
    nativeToSuppliedGenericGroupEquiv_galois]
  rfl

end InertiaImage

section Boundary

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
  [IsIntegral X] [IsNormalIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosed Ω]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(X.genericExtensionMorphism Ω) →ₜ* Γ)

/-- The actual full boundary inertia image in the original first
quotient abelianization is infinite, for every supplied normalization prime. -/
theorem originalFirstPlaceInertiaImage_infinite :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) X.functionField]
      [IsScalarTower k (RatFunc k) X.functionField] [FunctionField k X.functionField]
      [HasPrincipalDivisors k X.functionField]
      (v : Place k X.functionField)
      (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal],
      v ∉ curveInteriorPlaces c → Infinite (originalFirstPlaceInertiaImage X Ω π v Q) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors v Q hQ hv
  let E := nativeToSuppliedFirstAbelianizationEquiv X Ω π
  let H := curveFullInertiaImage X v
  have hE : H.map E.toMonoidHom = originalFirstPlaceInertiaImage X Ω π v Q :=
    native_fullInertiaImage_eq_original_first_image X Ω π v Q
  have sourceInfinite :=
    @curveFullInertiaImage_infinite
      k ‹Field k› ‹Finite k› X ‹IsIntegral X› ‹IsNormalIntegral X› c
      ‹SmoothOfRelativeDimension 1 c›
  have sourceInfiniteAtInstances :=
    @sourceInfinite rationalAlgebra rationalTower functionField principalDivisors v hv
  have : Infinite H := by
    dsimp +instances only [H, baseAlgebra] at sourceInfiniteAtInstances ⊢
    exact sourceInfiniteAtInstances
  let f : H → originalFirstPlaceInertiaImage X Ω π v Q :=
    fun a => ⟨E a.val, hE ▸ (show E a.val ∈ H.map E.toMonoidHom from
      ⟨a.val, a.property, rfl⟩)⟩
  exact Infinite.of_injective f fun a b hab =>
    Subtype.ext (E.injective (congrArg Subtype.val hab))

/-- Full images at distinct original boundary places have finite
intersection in the original first quotient abelianization. The same
comparison is used for both places and both supplied normalization primes. -/
theorem originalFirstPlaceInertiaImage_finite_intersection :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) X.functionField]
      [IsScalarTower k (RatFunc k) X.functionField] [FunctionField k X.functionField]
      [HasPrincipalDivisors k X.functionField]
      (v w : Place k X.functionField)
      (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal]
      (R : Ideal (integralClosure w.toValuationSubring Ω)) [R.IsMaximal],
      v ∉ curveInteriorPlaces c → v ≠ w →
      (originalFirstPlaceInertiaImage X Ω π v Q ⊓
        originalFirstPlaceInertiaImage X Ω π w R).carrier.Finite := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
    v w Q hQ R hR hv hvw
  let E := nativeToSuppliedFirstAbelianizationEquiv X Ω π
  let H := curveFullInertiaImage X v
  let J := curveFullInertiaImage X w
  have hE : H.map E.toMonoidHom = originalFirstPlaceInertiaImage X Ω π v Q :=
    native_fullInertiaImage_eq_original_first_image X Ω π v Q
  have hE' : J.map E.toMonoidHom = originalFirstPlaceInertiaImage X Ω π w R :=
    native_fullInertiaImage_eq_original_first_image X Ω π w R
  rw [← hE, ← hE']
  have sourceFinite :=
    @curveFullInertiaImage_finite_intersection
      k ‹Field k› ‹Finite k› X ‹IsIntegral X› ‹IsNormalIntegral X› c
      ‹SmoothOfRelativeDimension 1 c›
  have sourceFiniteAtInstances :=
    @sourceFinite rationalAlgebra rationalTower functionField principalDivisors v w hv hvw
  have hfinite : (H ⊓ J).carrier.Finite := by
    dsimp +instances only [H, J, baseAlgebra] at sourceFiniteAtInstances ⊢
    exact sourceFiniteAtInstances
  apply (hfinite.image E).subset
  rintro z ⟨⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩
  have hab : a = b := E.injective (haz.trans hbz.symm)
  subst b
  exact ⟨a, ⟨ha, hb⟩, haz⟩

end Boundary

end EtaleFundamentalGroups.Inertia
