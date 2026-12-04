/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.ProCGroups.Topologies.NormalizerConjugation

/-!
# The original recovered cover action on retained primary coefficients

An actual arithmetic lift acts on the actual geometric cover through its kernel equivalence.
Under any continuous arithmetic quotient its image normalizes the original geometric image.
The original primary coefficient map intertwines this conjugation with the cover's original
Galois action. Thus the comparison is supplied by the arithmetic diagram, not postulated for
a transported roots map.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.ProC

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
variable (f : X ⟶ Spec (.of k))
variable [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
variable (xi : Spec (.of Ω) ⟶
  Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

local notation "P" => π₁ᵉᵗ(xi ≫ Limits.pullback.snd _ f)
local notation "G" => π₁ᵉᵗ(xi)
local notation "iG" => fundamentalGroupHom (Limits.pullback.snd _ f) xi
local notation "q" => arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd _ f)

/-- The actual arithmetic lift induces its actual geometric conjugation automorphism. -/
def geometricArithmeticLiftAut (γ : P) : G ≃ₜ* G :=
  let E := geometricFundamentalGroupKernelEquiv k L X f xi
  E.trans ((ProCGroups.Subgroup.conjNormalContinuousMulEquiv
    (q).toMonoidHom.ker γ).trans E.symm)

/-- The geometric lift automorphism is original arithmetic conjugation. -/
theorem geometricArithmeticLiftAut_inclusion (γ : P) (x : G) :
    iG (geometricArithmeticLiftAut k L X f xi γ x) = γ * iG x * γ⁻¹ := by
  let E := geometricFundamentalGroupKernelEquiv k L X f xi
  let a := ProCGroups.Subgroup.conjNormalContinuousMulEquiv (q).toMonoidHom.ker γ
  change (E (E.symm (a (E x))) : P) = γ * iG x * γ⁻¹
  rw [E.apply_symm_apply]
  rfl

/-- The full original Galois action is the abelianization of the actual lift automorphism. -/
theorem geometricAbelianGaloisContinuousAut_eq_liftAut
    (γ : P) (z : TopologicalAbelianization G) :
    geometricAbelianGaloisContinuousAut k L X f xi ((q) γ) z =
      TopologicalAbelianization.congr (geometricArithmeticLiftAut k L X f xi γ) z := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk G z
  rw [geometricAbelianGaloisContinuousAut_apply, TopologicalAbelianization.congr_apply_mk]
  exact geometricAbelianGaloisAction_mk_of_conjugate k L X f xi γ x
    (geometricArithmeticLiftAut k L X f xi γ x)
    (geometricArithmeticLiftAut_inclusion k L X f xi γ x)

/-- The original primary action is induced by the same actual arithmetic lift. -/
theorem geometricPrimaryGaloisAction_eq_liftAut
    (p : ℕ) [Fact p.Prime] (γ : P) (z : AbelianProPQuotient p G) :
    residualQuotientContinuousMulEquiv (ProCGroups.FiniteGroupClass.pGroup_hereditary p)
        (geometricAbelianGaloisContinuousAut k L X f xi ((q) γ)) z =
      AbelianProPQuotient.map p
        (ContinuousMonoidHom.toContinuousMonoidHom
          (geometricArithmeticLiftAut k L X f xi γ)) z := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p G z
  change residualQuotientContinuousMulEquiv _ _
    (QuotientGroup.mk' _ (TopologicalAbelianization.mk G x)) = _
  rw [residualQuotientContinuousMulEquiv_apply_mk,
    geometricAbelianGaloisContinuousAut_eq_liftAut,
    TopologicalAbelianization.congr_apply_mk]
  rfl

variable {B : Type (u + 1)} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]

/-- The retained geometric image of the original recovered arithmetic cover. -/
def recoveredGeometricImage (β : P →ₜ* B) : Subgroup B :=
  (β.comp iG).toMonoidHom.range

/-- The original geometric map onto its retained image. -/
def recoveredGeometricImageProjection (β : P →ₜ* B) :
    G →ₜ* recoveredGeometricImage k L X f xi β :=
  { toMonoidHom := (β.comp iG).toMonoidHom.rangeRestrict
    continuous_toFun := (β.continuous.comp (iG).continuous).subtype_mk _ }

local instance compactRecoveredGeometricImage (β : P →ₜ* B) :
    CompactSpace (recoveredGeometricImage k L X f xi β) :=
  isCompact_iff_compactSpace.mp (isCompact_range (β.comp iG).continuous)

omit [IsTopologicalGroup B] [T2Space B] in
/-- Every original arithmetic lift normalizes the original retained cover image. -/
theorem recoveredGeometricImage_normalized (β : P →ₜ* B) (γ : P) :
    β γ ∈ Subgroup.normalizer (recoveredGeometricImage k L X f xi β : Set B) := by
  have hstable (δ : P) {y : B} (hy : y ∈ recoveredGeometricImage k L X f xi β) :
      β δ * y * (β δ)⁻¹ ∈ recoveredGeometricImage k L X f xi β := by
    obtain ⟨x, rfl⟩ := hy
    refine ⟨geometricArithmeticLiftAut k L X f xi δ x, ?_⟩
    change β (iG (geometricArithmeticLiftAut k L X f xi δ x)) = _
    rw [geometricArithmeticLiftAut_inclusion, map_mul, map_mul, map_inv]
    rfl
  apply Subgroup.mem_set_normalizer_iff.mpr
  intro y
  constructor
  · exact hstable γ
  · intro hy
    change y ∈ recoveredGeometricImage k L X f xi β
    have h := hstable γ⁻¹ hy
    simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
      mul_one] using h

/-- Original conjugation restricted to the retained geometric cover image. -/
def recoveredGeometricImageAut (β : P →ₜ* B) (γ : P) :
    recoveredGeometricImage k L X f xi β ≃ₜ* recoveredGeometricImage k L X f xi β :=
  ProCGroups.Subgroup.conjNormalizerContinuousMulEquiv
    (recoveredGeometricImage k L X f xi β) (β γ)
    (recoveredGeometricImage_normalized k L X f xi β γ)

omit [T2Space B] in
/-- The actual group diagram intertwines geometric lift conjugation and retained conjugation. -/
theorem recoveredGeometricImageProjection_conjugation (β : P →ₜ* B) (γ : P) (x : G) :
    recoveredGeometricImageProjection k L X f xi β
        (geometricArithmeticLiftAut k L X f xi γ x) =
      recoveredGeometricImageAut k L X f xi β γ
        (recoveredGeometricImageProjection k L X f xi β x) := by
  apply Subtype.ext
  change β (iG (geometricArithmeticLiftAut k L X f xi γ x)) =
    β γ * β (iG x) * (β γ)⁻¹
  rw [geometricArithmeticLiftAut_inclusion, map_mul, map_mul, map_inv]

omit [T2Space B] in
/-- The original retained primary coefficient map is equivariant for the
actual recovered cover Galois action and actual quotient conjugation. -/
theorem recoveredGeometricImage_primary_action
    (p : ℕ) [Fact p.Prime] (β : P →ₜ* B) (γ : P) (z : AbelianProPQuotient p G) :
    AbelianProPQuotient.map p (recoveredGeometricImageProjection k L X f xi β)
        (residualQuotientContinuousMulEquiv
          (ProCGroups.FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k L X f xi ((q) γ)) z) =
      AbelianProPQuotient.map p
        (ContinuousMonoidHom.toContinuousMonoidHom
          (recoveredGeometricImageAut k L X f xi β γ))
        (AbelianProPQuotient.map p (recoveredGeometricImageProjection k L X f xi β) z) := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p G z
  rw [geometricPrimaryGaloisAction_eq_liftAut, AbelianProPQuotient.map_apply_mk,
    AbelianProPQuotient.map_apply_mk, AbelianProPQuotient.map_apply_mk,
    AbelianProPQuotient.map_apply_mk]
  exact congrArg (AbelianProPQuotient.mk p _)
    (recoveredGeometricImageProjection_conjugation k L X f xi β γ x)

omit [T2Space B] in
/-- The roots equation in the retained arithmetic quotient transfers to the
original recovered cover's primary action through its canonical coefficient
equivalence. Only coefficient representatives are used; the roots map itself
is never lifted to the full cover group. -/
theorem recoveredRetainedRoots_primary_cyclotomic
    (p : ℕ) [Fact p.Prime] (β : P →ₜ* B) (γ : P)
    (E : AbelianProPQuotient p G ≃ₜ*
      TopologicalAbelianization (recoveredGeometricImage k L X f xi β))
    (hE : ∀ x : G, E (AbelianProPQuotient.mk p G x) =
      TopologicalAbelianization.mk _ (recoveredGeometricImageProjection k L X f xi β x))
    {R : Type*} [Group R]
    (psi : R →* recoveredGeometricImage k L X f xi β) (χ : R → R)
    (hcycl : ∀ t, (psi (χ t) : B) = β γ * (psi t : B) * (β γ)⁻¹) (t : R) :
    E.symm (TopologicalAbelianization.mk _ (psi (χ t))) =
      residualQuotientContinuousMulEquiv
        (ProCGroups.FiniteGroupClass.pGroup_hereditary p)
        (geometricAbelianGaloisContinuousAut k L X f xi ((q) γ))
        (E.symm (TopologicalAbelianization.mk _ (psi t))) := by
  let b := recoveredGeometricImageAut k L X f xi β γ
  let rho := residualQuotientContinuousMulEquiv
    (ProCGroups.FiniteGroupClass.pGroup_hereditary p)
    (geometricAbelianGaloisContinuousAut k L X f xi ((q) γ))
  have haction (z : AbelianProPQuotient p G) :
      E (rho z) = TopologicalAbelianization.congr b (E z) := by
    obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p G z
    change E (residualQuotientContinuousMulEquiv _ _ (AbelianProPQuotient.mk p G x)) = _
    rw [geometricPrimaryGaloisAction_eq_liftAut, AbelianProPQuotient.map_apply_mk,
      hE, hE, TopologicalAbelianization.congr_apply_mk]
    exact congrArg (TopologicalAbelianization.mk _)
      (recoveredGeometricImageProjection_conjugation k L X f xi β γ x)
  apply E.injective
  change E (E.symm (TopologicalAbelianization.mk _ (psi (χ t)))) =
    E (rho (E.symm (TopologicalAbelianization.mk _ (psi t))))
  rw [E.apply_symm_apply, haction, E.apply_symm_apply,
    TopologicalAbelianization.congr_apply_mk]
  apply congrArg (TopologicalAbelianization.mk _)
  apply Subtype.ext
  exact hcycl t

end AlgebraicGeometry.FiniteEtale
