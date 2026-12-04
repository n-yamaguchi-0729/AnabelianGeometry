/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.TorsorCharacter
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiberQuotient
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.EtaleFundamentalGroups.Inertia.SurjectiveActionDoubleCoset

/-!
# Native deck actions of cyclic covers

A connected torsor cover has the same finite quotient on its function
field as on its actual pointed fibre. When two covers carry the same
deck character up to coefficient transport, their transitive extending
place actions can be compared through the same double cosets.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Cohomology
open scoped FintypeCatDiscrete

namespace EtaleFundamentalGroups

universe u v

/-- The deck group of the actual covering function field carries the pointed
monodromy character of a connected abelian torsor. -/
theorem exists_functionFieldDeckEquiv_of_torsor
    {X : Scheme.{u}} [ConnectedSpace X] [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) [IsConnected W]
    (A : Type v) [CommGroup A] [TopologicalSpace A]
    [Torsor A ((fiber xi).obj W)] [SMulCommClass π₁ᵉᵗ(xi) A ((fiber xi).obj W)]
    (w : (fiber xi).obj W) :
    ∃ hW : IsGalois W,
      let : IsGalois W := hW
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      ∃ d : Gal(W.left.functionField/X.functionField) ≃* A,
        ∀ γ, d (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom xi W hW w γ) =
          torsorCharacter (G := π₁ᵉᵗ(xi)) (A := A) w γ := by
  let χ := torsorCharacter (G := π₁ᵉᵗ(xi)) (A := A) w
  have hker : χ.toMonoidHom.ker = MulAction.stabilizer π₁ᵉᵗ(xi) w := by
    ext g
    change ((g • w) /ₛ w : A) = 1 ↔ g • w = w
    exact sdiv_eq_one_iff_eq
  let : MulAction.IsPretransitive π₁ᵉᵗ(xi) ((fiber xi).obj W) :=
    FiberFunctor.isPretransitive_of_isConnected (fiber xi) W
  have hχ : Function.Surjective χ := by
    intro a
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(xi) w (a • w)
    refine ⟨g, ?_⟩
    change ((g • w) /ₛ w : A) = a
    rw [hg, smul_sdiv]
  have hnormal : (MulAction.stabilizer π₁ᵉᵗ(xi) w).Normal :=
    hker ▸ MonoidHom.normal_ker χ.toMonoidHom
  let hW := isGalois_of_stabilizer_normal (fiber xi) W w hnormal
  refine ⟨hW, ?_⟩
  let : IsGalois W := hW
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let ρ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom xi W hW w
  have hρ := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective xi W hW w
  have hρker := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_ker xi W hW w
  let eρ := QuotientGroup.quotientKerEquivOfSurjective ρ hρ
  let eχ := QuotientGroup.quotientKerEquivOfSurjective χ.toMonoidHom hχ
  let b := QuotientGroup.quotientMulEquivOfEq (hρker.trans hker.symm)
  refine ⟨eρ.symm.trans (b.trans eχ), ?_⟩
  intro g
  have hrep : eρ (QuotientGroup.mk' ρ.ker g) = ρ g := rfl
  change eχ (b (eρ.symm (ρ g))) = χ g
  rw [← hrep, eρ.symm_apply_apply]
  rfl

end EtaleFundamentalGroups

namespace EtaleFundamentalGroups.Inertia

/-- Two different deck realizations of the same double coset give an
equivariant correspondence of the extending-place fibres. -/
theorem exists_equivariant_equiv_of_common_deck_quotients
    {G D E X Y : Type*} [Group G] [Group D] [Group E]
    [MulAction D X] [MulAction.IsPretransitive D X]
    [MulAction E Y] [MulAction.IsPretransitive E Y]
    (ρ : G →* D) (hρ : Function.Surjective ρ)
    (ψ : G →* E) (a : D ≃* E) (ha : ∀ g, ψ g = a (ρ g))
    (I : Subgroup G) (x : X) (y : Y)
    (hx : I.map ρ = MulAction.stabilizer D x)
    (hy : I.map ψ = MulAction.stabilizer E y) :
    ∃ τ : X ≃ Y, τ x = y ∧ ∀ (d : D) (z : X), τ (d • z) = a d • τ z := by
  have hk : ρ.ker = ψ.ker := by
    ext g
    change ρ g = 1 ↔ ψ g = 1
    rw [ha, ← a.map_one]
    exact a.injective.eq_iff.symm
  have hψ : Function.Surjective ψ := by
    intro e
    obtain ⟨g, hg⟩ := hρ (a.symm e)
    refine ⟨g, ?_⟩
    rw [ha, hg, a.apply_symm_apply]
  let s := doubleCosetEquivOfSurjectiveAction ρ hρ ρ.ker I rfl x hx
  let t := doubleCosetEquivOfSurjectiveAction ψ hψ ρ.ker I hk y hy
  let τ := s.symm.trans t
  have hrep (g : G) : τ (ρ g • x) = ψ g • y := by
    change t (s.symm (ρ g • x)) = ψ g • y
    have hs : s (DoubleCoset.mk ρ.ker I g) = ρ g • x := rfl
    rw [← hs, s.symm_apply_apply]
    rfl
  refine ⟨τ, ?_, ?_⟩
  · simpa only [map_one, one_smul] using hrep (1 : G)
  · intro d z
    obtain ⟨r, rfl⟩ := hρ d
    obtain ⟨d, rfl⟩ := MulAction.exists_smul_eq D x z
    obtain ⟨g, rfl⟩ := hρ d
    rw [← mul_smul, ← map_mul, hrep, hrep, map_mul, mul_smul, ha r]

end EtaleFundamentalGroups.Inertia
