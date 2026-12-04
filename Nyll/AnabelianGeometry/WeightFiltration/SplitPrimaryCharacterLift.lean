/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitCyclicCharacterArithmetic

/-!
# The primary restriction of a retained arithmetic character

Restricting an actual arithmetic character to the original geometric kernel
and using its abelianization gives the precise character used by the geometric
Kummer formula. This also transports the geometric formula back to the actual
retained kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Reduction of a p-adic unit gives the actual coefficient power equivalence
on any finite commutative group of the specified p-power order. -/
def finitePadicUnitPowerEquiv
    (ell : ℕ) [Fact ell.Prime] (r : ℕ)
    (C : Type*) [CommGroup C] (hcard : Nat.card C = ell ^ r) (u : ℤ_[ell]ˣ) : C ≃* C := by
  let a := ((u : ℤ_[ell]).toZModPow r).val
  have hu : IsUnit ((a : ℕ) : ZMod (ell ^ r)) := by
    change IsUnit (((((u : ℤ_[ell]).toZModPow r).val) : ℕ) : ZMod (ell ^ r))
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit.map (PadicInt.toZModPow r)
  have hc : (Nat.card C).Coprime a := by
    rw [hcard]
    exact ((ZMod.isUnit_iff_coprime a (ell ^ r)).mp hu).symm
  exact { powCoprime hc with
    map_mul' := fun x y => mul_pow x y a }

/-- The finite coefficient equivalence is powering by the literal residue of the p-adic unit. -/
theorem finitePadicUnitPowerEquiv_apply
    (ell : ℕ) [Fact ell.Prime] (r : ℕ)
    (C : Type*) [CommGroup C] (hcard : Nat.card C = ell ^ r) (u : ℤ_[ell]ˣ) (x : C) :
    finitePadicUnitPowerEquiv ell r C hcard u x = x ^ ((u : ℤ_[ell]).toZModPow r).val := rfl

section OneConfiguration

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [Infinite k] [IsSepClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]

/-- The actual metabelian geometric group identified with the kernel of the retained marking. -/
def rationalConfigurationRetainedKernelEquiv :
    MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω ell) 2 ≃ₜ*
      (rationalConfigurationRetainedProjection k κ s Ω ell).toMonoidHom.ker :=
  geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω) ell

variable {C : Type*} [CommGroup C] [TopologicalSpace C] [T1Space C]
    (χ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω ell →ₜ* C)

/-- A retained arithmetic character restricts canonically to the actual primary abelianization. -/
def rationalConfigurationRetainedCharacterOnPrimary :
    TopologicalAbelianization (rationalConfigurationProPGroup k κ s Ω ell) →ₜ* C :=
  let q := rationalConfigurationRetainedProjection k κ s Ω ell
  let E := rationalConfigurationRetainedKernelEquiv k κ s Ω ell
  let ι := (ContinuousMonoidHom.subtype q.toMonoidHom.ker).comp
    (ContinuousMonoidHom.toContinuousMonoidHom E)
  (TopologicalAbelianization.lift (χ.comp ι)).comp
    (ContinuousMonoidHom.toContinuousMonoidHom
      (metabelianAbelianizationEquiv (rationalConfigurationProPGroup k κ s Ω ell)))

/-- On the metabelian quotient, the primary character evaluates on the same geometric element. -/
theorem rationalConfigurationRetainedCharacterOnPrimary_projection
    (z : MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω ell) 2) :
    rationalConfigurationRetainedCharacterOnPrimary k κ s Ω ell χ
        (metabelianAbelianProjection (rationalConfigurationProPGroup k κ s Ω ell) z) =
      χ (rationalConfigurationRetainedKernelEquiv k κ s Ω ell z).val := by
  let B := rationalConfigurationProPGroup k κ s Ω ell
  let q := rationalConfigurationRetainedProjection k κ s Ω ell
  let E := rationalConfigurationRetainedKernelEquiv k κ s Ω ell
  let ι := (ContinuousMonoidHom.subtype q.toMonoidHom.ker).comp
    (ContinuousMonoidHom.toContinuousMonoidHom E)
  change TopologicalAbelianization.lift (χ.comp ι)
      (metabelianAbelianizationEquiv B (metabelianAbelianProjection B z)) =
    (χ.comp ι) z
  rw [metabelianAbelianizationEquiv_projection, TopologicalAbelianization.lift_apply_mk]

/-- The original geometric fundamental group representative retains its literal character value. -/
theorem rationalConfigurationRetainedCharacterOnPrimary_mk
    (g : rationalConfigurationGeometricGroup k κ s Ω) :
    rationalConfigurationRetainedCharacterOnPrimary k κ s Ω ell χ
        (TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ s Ω ell g)) =
      χ (arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω)
        (rationalConfigurationGeometricInclusion k κ s Ω g)) := by
  let B := rationalConfigurationProPGroup k κ s Ω ell
  let E := rationalConfigurationRetainedKernelEquiv k κ s Ω ell
  let y := toMaxSolvQuot B 2 (rationalConfigurationProPProjection k κ s Ω ell g)
  have hgeom := geometricProPMetabelianKernelEquiv_apply_mk k κ
    (rationalConfigurationOpen s : Scheme) ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω) ell g
  change (E y).val =
    arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω)
      (rationalConfigurationGeometricInclusion k κ s Ω g) at hgeom
  exact (rationalConfigurationRetainedCharacterOnPrimary_projection k κ s Ω ell χ y).trans
    (congrArg χ hgeom)

end OneConfiguration

/-- Agreement of the primary characters of the marked map gives agreement on
the actual retained kernel of the source arithmetic projection. -/
theorem rationalConfigurationRetainedCharacters_eq_on_kernel_of_primary
    (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    {C E : Type*} [CommGroup C] [TopologicalSpace C] [T1Space C]
    [CommGroup E] [TopologicalSpace E] [T1Space E]
    (χ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell →ₜ* C)
    (ψ : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell →ₜ* E)
    (u : C ≃* E)
    (hprimary : ∀ g,
      rationalConfigurationRetainedCharacterOnPrimary k κ t Ω₂ ell ψ
          (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ g) =
        u (rationalConfigurationRetainedCharacterOnPrimary k κ s Ω₁ ell χ g)) :
    ∀ x ∈ (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom.ker,
      ψ (Φ x) = u (χ x) := by
  intro x hx
  let q₁ := rationalConfigurationRetainedProjection k κ s Ω₁ ell
  let q₂ := rationalConfigurationRetainedProjection k κ t Ω₂ ell
  let E₁ := rationalConfigurationRetainedKernelEquiv k κ s Ω₁ ell
  let E₂ := rationalConfigurationRetainedKernelEquiv k κ t Ω₂ ell
  let e := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
  let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
  let x₁ : q₁.toMonoidHom.ker := ⟨x, hx⟩
  let z := E₁.symm x₁
  have hz : (E₁ z).val = x := congrArg Subtype.val (E₁.apply_symm_apply x₁)
  have hι : (E₂ (e z)).val = Φ (E₁ z).val := by
    let yz := kernelContinuousMulEquiv Φ q₁.toMonoidHom q₂.toMonoidHom hΦ (E₁ z)
    change (E₂ (E₂.symm yz)).val = yz.val
    exact congrArg Subtype.val (E₂.apply_symm_apply yz)
  let b₁ := metabelianAbelianProjection (rationalConfigurationProPGroup k κ s Ω₁ ell)
  let b₂ := metabelianAbelianProjection (rationalConfigurationProPGroup k κ t Ω₂ ell)
  let χ₀ := rationalConfigurationRetainedCharacterOnPrimary k κ s Ω₁ ell χ
  let ψ₀ := rationalConfigurationRetainedCharacterOnPrimary k κ t Ω₂ ell ψ
  have hα : α (b₁ z) = b₂ (e z) := metabelianInducedAbelianEquiv_projection e z
  calc
    ψ (Φ x) = ψ (Φ (E₁ z).val) := congrArg (fun y => ψ (Φ y)) hz.symm
    _ = ψ (E₂ (e z)).val := congrArg ψ hι.symm
    _ = ψ₀ (b₂ (e z)) :=
      (rationalConfigurationRetainedCharacterOnPrimary_projection k κ t Ω₂ ell ψ (e z)).symm
    _ = ψ₀ (α (b₁ z)) := congrArg ψ₀ hα.symm
    _ = u (χ₀ (b₁ z)) := hprimary (b₁ z)
    _ = u (χ (E₁ z).val) := congrArg u
      (rationalConfigurationRetainedCharacterOnPrimary_projection k κ s Ω₁ ell χ z)
    _ = u (χ x) := congrArg (fun y => u (χ y)) hz

end AnabelianGeometry.WeightFiltration
