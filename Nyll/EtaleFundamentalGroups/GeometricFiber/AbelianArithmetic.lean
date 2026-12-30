/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective

/-! # The abelianized arithmetic map over a finite field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]

local notation "Ab" => TopologicalAbelianization.mk

/-- The absolute Galois group of a finite field, viewed as the abelianized
fundamental group at a chosen separable closure. -/
def finiteFieldAbelianEquiv : Gal(κ/k) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(ξ k κ) := by
  let : CommGroup Gal(κ/k) :=
    { (inferInstance : Group Gal(κ/k)) with
      mul_comm := GaloisCohomology.galois_mul_comm_of_finite_base k κ }
  exact (TopologicalAbelianization.continuousMulEquivOfCommGroup Gal(κ/k)).symm.trans
    (TopologicalAbelianization.congr (suppliedGaloisEquivFundamentalGroup k κ))

/-- Compute the field comparison on any Galois element. -/
theorem finiteFieldAbelianEquiv_apply (σ : Gal(κ/k)) :
    finiteFieldAbelianEquiv k κ σ = Ab _ (suppliedGaloisEquivFundamentalGroup k κ σ) := by
  exact TopologicalAbelianization.congr_apply_mk (suppliedGaloisEquivFundamentalGroup k κ) σ

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (p : X ⟶ Spec (.of k)) (z : Spec (.of Ω) ⟶ X)

/-- The structure morphism on abelianized fundamental groups with values
in the actual Galois group of the base. -/
def abelianArithmetic : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Gal(κ/k) :=
  (ContinuousMonoidHom.ofClass (finiteFieldAbelianEquiv k κ).symm).comp
    (abelianFundamentalGroupHom z p (ξ k κ))

/-- On representatives the map is the original arithmetic Galois projection. -/
theorem abelianArithmetic_mk (a : π₁ᵉᵗ(z)) :
    abelianArithmetic k κ p z (Ab _ a) = arithmeticFundamentalGroupHom k κ p z a := by
  let t := (nonempty_fiber_iso (z ≫ p) (ξ k κ)).some
  apply (finiteFieldAbelianEquiv k κ).injective
  change finiteFieldAbelianEquiv k κ ((finiteFieldAbelianEquiv k κ).symm
    (abelianFundamentalGroupHom z p (ξ k κ) (Ab _ a))) = _
  rw [ContinuousMulEquiv.apply_symm_apply, abelianFundamentalGroupHom_mk z p _ t,
    finiteFieldAbelianEquiv_apply]
  let e := suppliedGaloisEquivFundamentalGroup k κ
  let b := t.conjAut (fundamentalGroupHom p z a)
  exact congrArg (Ab _) (e.apply_symm_apply b).symm

/-- The arithmetic projection remains onto after abelianization. -/
theorem abelianArithmetic_surjective [GeometricallyConnected p] :
    Function.Surjective (abelianArithmetic k κ p z) := by
  intro σ
  obtain ⟨a, ha⟩ := arithmeticFundamentalGroupHom_surjective k κ p z σ
  exact ⟨Ab _ a, (abelianArithmetic_mk k κ p z a).trans ha⟩

end AlgebraicGeometry.FiniteEtale
