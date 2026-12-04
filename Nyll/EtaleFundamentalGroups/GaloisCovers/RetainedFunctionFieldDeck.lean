/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteDivisorialFiniteQuotientNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.NativeCyclicCoverDeck

/-!
# The native function-field deck quotient in a retained monodromy group

The known retained torsor character factors the original finite field
quotient. Absolute-field representatives retain their actual restriction
on the function field selected by the same pointed lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry SchemeTheory
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Cohomology
open EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups

universe u v

/-- The native function-field quotient factors through any quotient retaining
the original torsor character, with evaluation on each original representative. -/
theorem exists_retainedFunctionFieldDeck
    {X : Scheme.{u}} [ConnectedSpace X] [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) [IsConnected W]
    (A : Type v) [CommGroup A] [TopologicalSpace A]
    [Torsor A ((fiber xi).obj W)] [SMulCommClass π₁ᵉᵗ(xi) A ((fiber xi).obj W)]
    (w : (fiber xi).obj W)
    {P : Type*} [Group P] (m : π₁ᵉᵗ(xi) →* P) (χ : P →* A)
    (hχ : ∀ g, torsorCharacter (G := π₁ᵉᵗ(xi)) (A := A) w g = χ (m g)) :
    ∃ hW : IsGalois W,
      let : IsGalois W := hW
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      ∃ (d : Gal(W.left.functionField/X.functionField) ≃* A)
        (ρ : P →* Gal(W.left.functionField/X.functionField)),
        Function.Surjective ρ ∧
          ρ.comp m = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom xi W hW w ∧
          ∀ x, d (ρ x) = χ x := by
  obtain ⟨hW, d, hD⟩ := exists_functionFieldDeckEquiv_of_torsor xi W A w
  let : IsGalois W := hW
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let ρ₀ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom xi W hW w
  let ρ := d.symm.toMonoidHom.comp χ
  have hrep (g : π₁ᵉᵗ(xi)) : ρ (m g) = ρ₀ g := by
    apply d.injective
    exact (d.apply_symm_apply (χ (m g))).trans ((hD g).trans (hχ g)).symm
  have hsurj : Function.Surjective ρ := by
    intro x
    obtain ⟨g, rfl⟩ :=
      finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective xi W hW w x
    exact ⟨m g, hrep g⟩
  exact ⟨hW, d, ρ, hsurj, MonoidHom.ext hrep, fun x => d.apply_symm_apply (χ x)⟩

/-- The pointed original finite field quotient, once factored through a
retained group, still evaluates absolute representatives by their literal
restriction to the original covering function field. -/
theorem retainedFunctionFieldDeck_comp_absoluteGeneric
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (W : FiniteEtale U) (hW : IsGalois W)
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W)
    {P : Type*} [Group P] (m : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →* P) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := U.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale W hW
    let h : ξ F Ω ≫ U.genericExtensionMorphism F = U.genericExtensionMorphism Ω := by
      simp only [Scheme.genericExtensionMorphism]
      rw [← Spec.map_comp_assoc]
      congr 1
    let x := (absoluteGenericFiberIso U Ω).inv.app W w
    let g := genericPointLiftRebase h W
      (fiberObjEquivHom (ξ F Ω ≫ U.genericExtensionMorphism F) W x)
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower F L Ω := by
      apply IsScalarTower.of_algebraMap_eq'
      ext z
      exact (j.commutes z).symm
    ∀ ρ : P →* Gal(L/F),
      ρ.comp m = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
        (U.genericExtensionMorphism Ω) W hW w →
      ρ.comp (m.comp (absoluteGenericGaloisToFundamentalGroup U Ω)) =
        AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L := by
  intro galois integral F L baseAlgebra finiteExtension galoisExtension h x g j
    ambientAlgebra ambientTower ρ hρ
  apply MonoidHom.ext
  intro σ
  have heval (z : π₁ᵉᵗ(U.genericExtensionMorphism Ω)) :
      ρ (m z) = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
        (U.genericExtensionMorphism Ω) W hW w z :=
    DFunLike.congr_fun hρ z
  exact (heval (absoluteGenericGaloisToFundamentalGroup U Ω σ)).trans
    ((finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_apply
      (U.genericExtensionMorphism Ω) W hW w
      (absoluteGenericGaloisToFundamentalGroup U Ω σ)).trans
      (restrictNormalHom_eq_finiteEtaleAutFunctionFieldAlgEquiv_absoluteGenericGalois_rebased
        Ω W hW w σ).symm)

/-- Character transport on two retained groups, through specified native
deck identifications, gives the exact native deck comparison. -/
theorem exists_retainedFunctionFieldDeckEquiv_of_character_transport
    {P₁ P₂ D₁ D₂ A : Type*} [Group P₁] [Group P₂] [Group D₁] [Group D₂] [Group A]
    (ρ₁ : P₁ →* D₁) (ρ₂ : P₂ →* D₂)
    (d₁ : D₁ ≃* A) (d₂ : D₂ ≃* A)
    (χ₁ : P₁ →* A) (χ₂ : P₂ →* A)
    (h₁ : ∀ x, d₁ (ρ₁ x) = χ₁ x) (h₂ : ∀ x, d₂ (ρ₂ x) = χ₂ x)
    (e : P₁ ≃* P₂) (v : A ≃* A)
    (hv : ∀ x, χ₂ (e x) = v (χ₁ x)) :
    ∃ μ : D₁ ≃* D₂, (∀ z, d₂ (μ z) = v (d₁ z)) ∧
      ∀ g, ρ₂ (e g) = μ (ρ₁ g) := by
  let μ := (d₁.trans v).trans d₂.symm
  have hμ (z : D₁) : d₂ (μ z) = v (d₁ z) := d₂.apply_symm_apply (v (d₁ z))
  refine ⟨μ, hμ, ?_⟩
  intro g
  apply d₂.injective
  exact (h₂ (e g)).trans ((hv g).trans
    ((congrArg v (h₁ g)).symm.trans (hμ (ρ₁ g)).symm))

end EtaleFundamentalGroups
