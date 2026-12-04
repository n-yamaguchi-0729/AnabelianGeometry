/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionFrobeniusEquivalence
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.EtaleFundamentalGroups.Inertia.GeometricBoundaryDegree
public import Nyll.AnabelianGeometry.FiniteField.RayClass.PositiveGenusRayPointSeparation
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ArtinFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RationalPointFrobenius
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization

/-! # The first arithmetic section class induced by a rational point -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve FunctionField
open scoped BigOperators
open ProCGroups ProCGroups.Abelian EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ] {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ X)

local notation "f" => j ≫ c
local notation "π" => tameArithmeticProjection k κ c j y
local notation "π₁" => arithmeticFirstProjection π
local notation "mk" => arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
local notation "q" => ContinuousMonoidHom.comp mk (tameProjection c j y)
local notation "Classes" => Quotient (geometricConjugacySetoid π₁ (⊤ : OpenSubgroup Gal(κ/k)))

/-- The actual section induced by a rational point in the geometrically abelian group. -/
noncomputable def rationalPointFirstSection (x : Spec (.of k) ⟶ X)
    (hx : x ≫ f = 𝟙 _) (t : fiber (ξ k κ ≫ x) ≅ fiber y) :
    ArithmeticSection π₁ (⊤ : OpenSubgroup Gal(κ/k)) where
  hom := ContinuousMonoidHom.comp q ((repointedFieldPointGaloisHom k κ x y t).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (OpenSubgroup.topContinuousMulEquiv (Gal(κ/k)))))
  «over» γ := by
    change π₁ (mk (tameProjection c j y (repointedFieldPointGaloisHom k κ x y t γ.val))) = γ.val
    rw [arithmeticFirstProjection_apply_mk, tameArithmeticProjection_apply_projection]
    have hx' : x ≫ f = ξ k k := by
      change _ = Spec.map (𝟙 (CommRingCat.of k))
      simpa only [Spec.map_id] using hx
    apply Eq.trans (repointedFieldPointGaloisHom_arithmetic k k κ f x hx' y t γ.val)
    ext a
    rfl

/-- The first section evaluates at each arithmetic element by the
original point homomorphism followed by the two quotient maps. -/
theorem rationalPointFirstSection_apply (x : Spec (.of k) ⟶ X)
    (hx : x ≫ f = 𝟙 _) (t : fiber (ξ k κ ≫ x) ≅ fiber y)
    (γ : (⊤ : OpenSubgroup Gal(κ/k))) :
    (rationalPointFirstSection k κ c j y x hx t).hom γ =
      q (repointedFieldPointGaloisHom k κ x y t γ.val) := by
  unfold rationalPointFirstSection
  change q (repointedFieldPointGaloisHom k κ x y t
    (OpenSubgroup.topContinuousMulEquiv (Gal(κ/k)) γ)) = _
  rw [OpenSubgroup.topContinuousMulEquiv_apply]

/-- The rational-point section class is independent of its fibre comparison. -/
theorem rationalPointFirstSection_class_eq (x : Spec (.of k) ⟶ X)
    (hx : x ≫ f = 𝟙 _) (t₁ t₂ : fiber (ξ k κ ≫ x) ≅ fiber y) :
    (Quotient.mk _ (rationalPointFirstSection k κ c j y x hx t₁) : Classes) =
      Quotient.mk _ (rationalPointFirstSection k κ c j y x hx t₂) := by
  obtain ⟨d, hd, he⟩ := repointedRationalPointGaloisHom_geometric_conjugate k κ f x hx y t₁ t₂
  apply Quotient.sound
  have hd' : q d ∈ (π₁).toMonoidHom.ker := by
    change π₁ (mk (tameProjection c j y d)) = 1
    rw [arithmeticFirstProjection_apply_mk, tameArithmeticProjection_apply_projection]
    exact hd
  refine ⟨⟨q d, hd'⟩, fun γ => ?_⟩
  change q (repointedFieldPointGaloisHom k κ x y t₂ γ.val) =
    q d * q (repointedFieldPointGaloisHom k κ x y t₁ γ.val) * (q d)⁻¹
  rw [he, map_mul, map_mul, map_inv]

/-- The canonical map from rational points to geometric section classes. -/
noncomputable def rationalPointSectionClass
    (x : {x : Spec (.of k) ⟶ X // x ≫ f = 𝟙 _}) : Classes :=
  Quotient.mk _ (rationalPointFirstSection k κ c j y x.val x.property
    (nonempty_fiber_iso (ξ k κ ≫ x.val) y).some)

/-- Point-theoretic classes are precisely the classes induced by rational points. -/
noncomputable def pointTheoreticSectionClasses : Set Classes :=
  Set.range (rationalPointSectionClass k κ c j y)

/-- Every choice of fibre comparison computes the canonical point class. -/
theorem rationalPointSectionClass_eq
    (x : {x : Spec (.of k) ⟶ X // x ≫ f = 𝟙 _}) (t : fiber (ξ k κ ≫ x.val) ≅ fiber y) :
    rationalPointSectionClass k κ c j y x =
      Quotient.mk _ (rationalPointFirstSection k κ c j y x.val x.property t) :=
  rationalPointFirstSection_class_eq k κ c j y x.val x.property _ t


variable [IsProper c] [IsNormalIntegral X]

local notation "F" => X.functionField
local notation "η" => X.genericExtensionMorphism (SeparableClosure F)

/-- Injectivity of the ray Frobenius values implies injectivity of the point classes. -/
private theorem rationalPointSectionClass_injective_of_rayFrobenius :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Injective (fun P => rationalPointRayFrobenius c j P) →
      Function.Injective (rationalPointSectionClass k κ c j η) := by
  intro coefficient rational tower field principal hRay P Q hPQ
  let tP := (nonempty_fiber_iso (ξ k κ ≫ P.val) η).some
  let tQ := (nonempty_fiber_iso (ξ k κ ≫ Q.val) η).some
  rw [rationalPointSectionClass_eq k κ c j η P tP,
    rationalPointSectionClass_eq k κ c j η Q tQ] at hPQ
  obtain ⟨d, hd⟩ := Quotient.exact hPQ
  let : Fintype k := Fintype.ofFinite k
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let p := tameArithmeticProjection k κ c j η
  let gP := tameProjection c j η (repointedFieldPointGaloisHom k κ P.val η tP fr)
  let gQ := tameProjection c j η (repointedFieldPointGaloisHom k κ Q.val η tQ fr)
  have hconj : arithmeticFirstMk p.toMonoidHom.ker gQ =
      d.val * arithmeticFirstMk p.toMonoidHom.ker gP * d.val⁻¹ := hd ⟨fr, by trivial⟩
  have hab := abelianization_eq_of_arithmeticFirst_conjugate p.toMonoidHom.ker gQ gP d.val hconj
  apply hRay
  apply (rayClassTameAbelianEquiv c j).injective
  rw [rayClassTameAbelianEquiv_apply, rayClassTameAbelianEquiv_apply]
  exact (tameRationalPointGaloisFrobenius_eq_artin c j P κ tP).symm.trans
    (hab.symm.trans (tameRationalPointGaloisFrobenius_eq_artin c j Q κ tQ))


/-- Rational points have distinct geometric section classes when the
boundary modulus has total residue degree greater than one. -/
theorem rationalPointSectionClass_injective_of_boundaryDegree :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (1 : ℤ) < ∑ v ∈ (EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j).support,
      (v.deg : ℤ) →
      Function.Injective (rationalPointSectionClass k κ c j η) := by
  intro coefficient rational tower field principal hdegree
  exact rationalPointSectionClass_injective_of_rayFrobenius k κ c j
    (rationalPointRayFrobenius_injective c j hdegree)

/-- For boundary modulus of total degree greater than one, the rational
points correspond bijectively to the point-theoretic section classes. -/
noncomputable def rationalPointSectionClassEquiv_of_boundaryDegree :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      (1 : ℤ) < ∑ v ∈ (EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j).support,
        (v.deg : ℤ) →
      {x : Spec (.of k) ⟶ X // x ≫ f = 𝟙 _} ≃
        pointTheoreticSectionClasses k κ c j η := by
  intro coefficient rational tower field principal hdegree
  exact Equiv.ofInjective _ (rationalPointSectionClass_injective_of_boundaryDegree k κ c j hdegree)

variable [GeometricallyIntegral c]

/-- Rational points on a positive-genus curve give distinct geometric
section classes even when the boundary is empty or has degree one. -/
theorem rationalPointSectionClass_injective_of_genus_pos (hg : 0 < geometricGenus k c) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      Function.Injective (rationalPointSectionClass k κ c j η) := by
  intro coefficient rational tower field principal
  exact rationalPointSectionClass_injective_of_rayFrobenius k κ c j
    (rationalPointRayFrobenius_injective_of_genus_pos c j hg)

/-- The actual points of a positive-genus curve are in bijection with their
point-theoretic section classes. -/
noncomputable def rationalPointSectionClassEquiv_of_genus_pos
    (hg : 0 < geometricGenus k c) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      {x : Spec (.of k) ⟶ X // x ≫ (j ≫ c) = 𝟙 _} ≃
        pointTheoreticSectionClasses k κ c j η := by
  intro coefficient rational tower field principal
  exact Equiv.ofInjective _ (rationalPointSectionClass_injective_of_genus_pos k κ c j hg)

attribute [local instance] EtaleFundamentalGroups.Inertia.geometricBoundaryConstants
  EtaleFundamentalGroups.Inertia.geometricBoundaryConstantTower

local notation "Ω" => SeparableClosure F
local notation "B" => GeometricBoundaryPoint k κ c j

/-- For every hyperbolic type, the canonical point map to geometric
section classes is injective. -/
theorem rationalPointSectionClass_injective_of_hyperbolic
    (h : 2 < 2 * geometricGenus k c + Nat.card B) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      Function.Injective (rationalPointSectionClass k κ c j η) := by
  intro coefficient rational tower field principal
  by_cases hg : 0 < geometricGenus k c
  · exact rationalPointSectionClass_injective_of_genus_pos k κ c j hg
  have hr : 3 ≤ Nat.card B := by omega
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype B := Fintype.ofFinite B
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e⟩ := nonempty_geometricBoundaryPoint_embedding_places k κ c j Ω
  have hcard : 3 ≤ Fintype.card B := by simpa only [Nat.card_eq_fintype_card] using hr
  let a : Fin 3 → B := fun i => (Fintype.equivFin B).symm
    ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩
  have ha : Function.Injective a := by
    intro i j hij
    exact Fin.ext (congrArg (fun t : Fin (Fintype.card B) => t.val)
      ((Fintype.equivFin B).symm.injective hij))
  have he :=
    EtaleFundamentalGroups.Inertia.one_lt_sum_openSourceBoundary_degrees_of_three_geometric_places
    c j Ω (fun i => (e (a i)).val) (Subtype.val_injective.comp (e.injective.comp ha))
    (fun i => (e (a i)).property)
  exact rationalPointSectionClass_injective_of_boundaryDegree k κ c j he

/-- The rational points of a hyperbolic curve are canonically in
bijection with its point-theoretic section classes. -/
noncomputable def rationalPointSectionClassEquiv_of_hyperbolic
    (h : 2 < 2 * geometricGenus k c + Nat.card B) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      {x : Spec (.of k) ⟶ X // x ≫ (j ≫ c) = 𝟙 _} ≃
        pointTheoreticSectionClasses k κ c j η := by
  intro coefficient rational tower field principal
  exact Equiv.ofInjective _ (rationalPointSectionClass_injective_of_hyperbolic k κ c j h)

end AnabelianGeometry.FiniteField.ArithmeticSection
