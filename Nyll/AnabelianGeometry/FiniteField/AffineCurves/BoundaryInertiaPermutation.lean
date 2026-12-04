/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.GeometricMixedAbelianization

/-!
# Boundary inertia under marked mixed-quotient isomorphisms

For affine curves over finite fields, a marked mixed isomorphism reconstructs the closed
points and their full inertia. The canonical first-geometric-kernel equivalences transport
this correspondence to the full geometric abelianizations.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups

/-- A commutative square of actual group maps transports inverse images of subgroups. -/
theorem map_comap_of_equiv_square
    {A B P Q : Type*} [Group A] [Group B] [Group P] [Group Q]
    (e : A ≃* B) (f : P ≃* Q) (a : A →* P) (b : B →* Q)
    (hsquare : ∀ x, b (e x) = f (a x))
    (I : Subgroup P) (J : Subgroup Q) (hIJ : I.map f.toMonoidHom = J) :
    (I.comap a).map e.toMonoidHom = J.comap b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change b (e x) ∈ J
    rw [hsquare, ← hIJ]
    exact ⟨a x, hx, rfl⟩
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change b y ∈ J at hy
    rw [← hIJ] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have heq : z = a (e.symm y) := f.injective <|
      calc
        f z = b y := hzy
        _ = b (e (e.symm y)) := congrArg b (e.apply_symm_apply y).symm
        _ = f (a (e.symm y)) := hsquare (e.symm y)
    change a (e.symm y) ∈ I
    exact heq ▸ hz

end ProCGroups

namespace AnabelianGeometry.FiniteField

universe u

open ArithmeticSection

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))
local notation "X₁" => FirstCoverClosedPoint j₁ Ω₁ π₁
local notation "X₂" => FirstCoverClosedPoint j₂ Ω₂ π₂
local notation "b₁" => firstCoverClosedPointBase j₁ Ω₁ π₁
local notation "b₂" => firstCoverClosedPointBase j₂ Ω₂ π₂

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) x)
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "F" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂


local notation "A₁" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₁))
local notation "A₂" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₂))
local notation "E₁" => arithmeticFirstGeometricEquiv π₁
local notation "E₂" => arithmeticFirstGeometricEquiv π₂
local notation "Eker" => ProCGroups.kernelContinuousMulEquiv e₁
  (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₁))
  (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₂))
  (firstEquivOfMarked_over_base sigma π₁ π₂ e he)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same original marked mixed isomorphism preserves each full inertia
inside the actual geometric abelianization. The original inertia is pulled
back along its canonical inclusion into the first arithmetic quotient. -/
theorem geometricAbelianization_inertia_of_existing_marked_reconstruction (x : X₁) :
    let E := (E₁).trans ((Eker).trans (E₂).symm)
    let a₁ : TopologicalAbelianization (π₁).toMonoidHom.ker →* P₁ :=
      (A₁).subtype.comp (E₁).toMonoidHom
    let a₂ : TopologicalAbelianization (π₂).toMonoidHom.ker →* P₂ :=
      (A₂).subtype.comp (E₂).toMonoidHom
    ((MulAction.stabilizer P₁ x.val).comap a₁).map E.toMonoidHom =
      (MulAction.stabilizer P₂ (F x).val).comap a₂ := by
  intro E a₁ a₂
  have hsquare (a : TopologicalAbelianization (π₁).toMonoidHom.ker) :
      a₂ (E a) = e₁ (a₁ a) := by
    change ((E₂) ((E₂).symm (Eker (E₁ a))) : P₂) = _
    rw [(E₂).apply_symm_apply]
    rfl
  exact ProCGroups.map_comap_of_equiv_square E.toMulEquiv (e₁).toMulEquiv
    a₁ a₂ hsquare _ _
    (firstCoverClosedPointMapOfMarkedSigma_decomposition
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x)

end AnabelianGeometry.FiniteField
