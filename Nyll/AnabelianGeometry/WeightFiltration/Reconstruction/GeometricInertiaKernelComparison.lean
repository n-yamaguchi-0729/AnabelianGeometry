/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryGaloisRepresentation
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.InertiaQuotientFunctoriality
public import Nyll.ProCGroups.Abelian.RelativeAbelianSpecialization

/-! # Comparison of geometric abelian specialization kernels -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AlgebraicGeometry.FiniteEtale

universe u v

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap k K) g)
  (p : ℕ) [Fact p.Prime]

local notation "A" => TopologicalAbelianization (π₁ᵉᵗ(x))
local notation "B" => TopologicalAbelianization (π₁ᵉᵗ(y))
local notation "actX" => geometricAbelianGaloisAction k K X f x
local notation "actY" => geometricAbelianGaloisAction k K Y g y

/-- An equivariant isomorphism of full geometric abelianizations respects the
actual primary Galois actions. -/
theorem geometricPrimaryGaloisAut_equivariant_of_abelian
    (e : A ≃ₜ* B) (he : ∀ σ a, e (actX σ a) = actY σ (e a)) (σ : Gal(K/k)) :
    let E := residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) e
    ∀ z : AbelianProPQuotient p (π₁ᵉᵗ(x)),
      E (geometricPrimaryGaloisAut k K f x p σ z) =
        geometricPrimaryGaloisAut k K g y p σ (E z) := by
  intro E z
  let P := FiniteGroupClass.pGroup p
  obtain ⟨v, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(x)) z
  let a : A := TopologicalAbelianization.mk (π₁ᵉᵗ(x)) v
  exact congrArg (QuotientGroup.mk' (proCResidualCore P B)) (he σ a)

variable {G H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]
  [T2Space G] [T2Space H] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]

/-- The same full comparison induces a linear isomorphism on the two specified
presentations of the primary groups and intertwines the actual actions there. -/
theorem exists_geometricPrimaryGaloisLinearEquiv_of_abelian
    (e : A ≃ₜ* B) (he : ∀ σ a, e (actX σ a) = actY σ (e a))
    (c : AbelianProPQuotient p (π₁ᵉᵗ(x)) ≃ₜ* AbelianProPQuotient p G)
    (d : AbelianProPQuotient p (π₁ᵉᵗ(y)) ≃ₜ* AbelianProPQuotient p H) :
    let P := FiniteGroupClass.pGroup p
    ∃ L : Additive (AbelianProPQuotient p G) ≃ₗ[ℤ_[p]] Additive (AbelianProPQuotient p H),
      (∀ a : A, L (Additive.ofMul (c (QuotientGroup.mk' (proCResidualCore P A) a))) =
        Additive.ofMul (d (QuotientGroup.mk' (proCResidualCore P B) (e a)))) ∧
      ∀ σ z, L (geometricPrimaryGaloisRepresentation k K f x p c σ z) =
        geometricPrimaryGaloisRepresentation k K g y p d σ (L z) := by
  intro P
  let E := residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) e
  let w := (c.symm.trans E).trans d
  let L₀ := continuousHom_padicLinearMap p (AbelianProPQuotient.hasOpenNormalBasisInClass p G)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p H)
    (ContinuousMonoidHom.ofClass w)
  let L := LinearEquiv.ofBijective L₀ (show Function.Bijective w from w.bijective)
  have hL (z : Additive (AbelianProPQuotient p G)) : (L z).toMul = d (E (c.symm z.toMul)) := rfl
  refine ⟨L, ?_, ?_⟩
  · intro a
    apply Additive.toMul.injective
    rw [hL]
    change d (E (c.symm (c (QuotientGroup.mk' (proCResidualCore P A) a)))) = _
    rw [c.symm_apply_apply]
    rfl
  · intro σ z
    apply Additive.toMul.injective
    rw [hL, geometricPrimaryGaloisRepresentation_toMul, geometricPrimaryGaloisRepresentation_toMul,
      c.symm_apply_apply, hL, d.symm_apply_apply]
    exact congrArg d (geometricPrimaryGaloisAut_equivariant_of_abelian
      k K f g x y p e he σ (c.symm z.toMul))

end AlgebraicGeometry.FiniteEtale

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u v

variable {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
  [CompactSpace G] [CompactSpace G'] [CompactSpace H] [CompactSpace H']
  [T2Space H] [T2Space H']
  [TotallyDisconnectedSpace H] [TotallyDisconnectedSpace H']
  {B B' : Type u} [CommGroup B] [CommGroup B'] [TopologicalSpace B] [TopologicalSpace B']
  [IsTopologicalGroup B] [IsTopologicalGroup B'] [CompactSpace B] [CompactSpace B']
  [T2Space B] [T2Space B'] [TotallyDisconnectedSpace B] [TotallyDisconnectedSpace B']
  (p : ℕ) [Fact p.Prime] {I : Type v} [Monoid I]

local notation "A" => TopologicalAbelianization G
local notation "A'" => TopologicalAbelianization G'
local notation "P" => FiniteGroupClass.pGroup p
local notation "q" => QuotientGroup.mk' (proCResidualCore P A)
local notation "q'" => QuotientGroup.mk' (proCResidualCore P A')

/-- When the actual primary kernels are described in tame coordinates, an
equivariant comparison of those coordinates identifies the full abelian
specialization kernels. The kernel tests may be checked on original representatives. -/
private theorem ker_eq_comap_abelianSpecialization_of_native_inertia
    (e : A ≃ₜ* A') (f : A →ₜ* B) (g : A' →ₜ* B')
    (hf : f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A)
    (hg : g.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A')
    (c : AbelianProPQuotient p G ≃ₜ* AbelianProPQuotient p H)
    (d : AbelianProPQuotient p G' ≃ₜ* AbelianProPQuotient p H')
    (ρ : Representation ℤ_[p] I (Additive (AbelianProPQuotient p H)))
    (τ : Representation ℤ_[p] I (Additive (AbelianProPQuotient p H')))
    (L : Additive (AbelianProPQuotient p H) ≃ₗ[ℤ_[p]] Additive (AbelianProPQuotient p H'))
    (hL : ∀ a : A, L (Additive.ofMul (c (q a))) = Additive.ofMul (d (q' (e a))))
    (heq : ∀ i z, L (ρ i z) = τ i (L z))
    (hfρ : ∀ x : G, primaryQuotientMap p f (AbelianProPQuotient.mk p G x) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul (c (AbelianProPQuotient.mk p G x))) = 0)
    (hgτ : ∀ x : G', primaryQuotientMap p g (AbelianProPQuotient.mk p G' x) = 1 ↔
      inertiaTorsionFreeProjection p τ (Additive.ofMul (d (AbelianProPQuotient.mk p G' x))) = 0) :
    f.ker = g.ker.comap e.toMulEquiv.toMonoidHom := by
  apply ker_eq_comap_abelianSpecialization_of_primary p e f g hf hg
  intro a
  have h₁ : primaryQuotientMap p f (q a) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul (c (q a))) = 0 := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk G a
    exact hfρ x
  have h₂ : primaryQuotientMap p g (q' (e a)) = 1 ↔
      inertiaTorsionFreeProjection p τ (Additive.ofMul (d (q' (e a)))) = 0 := by
    obtain ⟨x, hx⟩ := TopologicalAbelianization.surjective_mk G' (e a)
    rw [← hx]
    exact hgτ x
  have h := inertiaTorsionFreeProjection_eq_zero_of_equivariantEquiv p ρ τ L heq
    (Additive.ofMul (c (q a)))
  rw [hL a] at h
  exact h₁.trans (h.symm.trans h₂.symm)

end AnabelianGeometry.WeightFiltration

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u v

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap k K) g)
  (p : ℕ) [Fact p.Prime]

local notation "GX" => π₁ᵉᵗ(x)
local notation "GY" => π₁ᵉᵗ(y)
local notation "AX" => TopologicalAbelianization GX
local notation "AY" => TopologicalAbelianization GY
local notation "actX" => geometricAbelianGaloisAction k K X f x
local notation "actY" => geometricAbelianGaloisAction k K Y g y

variable {H H' : Type (u + 1)} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup H] [IsTopologicalGroup H'] [CompactSpace H] [CompactSpace H']
  [T2Space H] [T2Space H'] [TotallyDisconnectedSpace H] [TotallyDisconnectedSpace H']
  {B B' : Type (u + 1)} [CommGroup B] [CommGroup B'] [TopologicalSpace B] [TopologicalSpace B']
  [IsTopologicalGroup B] [IsTopologicalGroup B'] [CompactSpace B] [CompactSpace B']
  [T2Space B] [T2Space B'] [TotallyDisconnectedSpace B] [TotallyDisconnectedSpace B']

/-- An isomorphism compatible with the original coefficient Galois actions
identifies the full abelian kernels once the actual specialization maps have
the prime-to-residue and primary inertia kernel descriptions. -/
theorem ker_eq_comap_abelianSpecialization_of_geometric_inertia
    {I : Type v} [Monoid I] (l : I →* Gal(K/k))
    (e : AX ≃ₜ* AY) (he : ∀ σ a, e (actX σ a) = actY σ (e a))
    (s : AX →ₜ* B) (t : AY →ₜ* B')
    (hs : s.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) AX)
    (ht : t.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) AY)
    (c : AbelianProPQuotient p GX ≃ₜ* AbelianProPQuotient p H)
    (d : AbelianProPQuotient p GY ≃ₜ* AbelianProPQuotient p H') :
    let ρ := (geometricPrimaryGaloisRepresentation k K f x p c).comp l
    let τ := (geometricPrimaryGaloisRepresentation k K g y p d).comp l
    (∀ z : GX, primaryQuotientMap p s (AbelianProPQuotient.mk p GX z) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul (c (AbelianProPQuotient.mk p GX z))) = 0) →
    (∀ z : GY, primaryQuotientMap p t (AbelianProPQuotient.mk p GY z) = 1 ↔
      inertiaTorsionFreeProjection p τ (Additive.ofMul (d (AbelianProPQuotient.mk p GY z))) = 0) →
    s.ker = t.ker.comap e.toMulEquiv.toMonoidHom := by
  intro ρ τ hsρ htτ
  obtain ⟨L, hL, hAction⟩ :=
    exists_geometricPrimaryGaloisLinearEquiv_of_abelian k K f g x y p e he c d
  exact ker_eq_comap_abelianSpecialization_of_native_inertia p e s t hs ht c d ρ τ L hL
    (fun i z => hAction (l i) z) hsρ htτ

end AnabelianGeometry.WeightFiltration
