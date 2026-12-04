/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianSpecializationKernelTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMixedSpecializationTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimarySpecializationCoinvariantKernel

/-! # Transport of the native characteristic-primary specialization -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u v w

section

variable (E L K Kbar : Type u) [Field E] [Field L] [Algebra E L] [IsSepClosure E L]
  [Field K] [Field Kbar] [Algebra K Kbar] [IsSepClosure K Kbar]
  {U₁ U₀ : Scheme.{u}} [CompactSpace U₁] [QuasiSeparatedSpace U₁]
  [CompactSpace U₀] [QuasiSeparatedSpace U₀]
  (d₁ : U₁ ⟶ Spec (.of E)) (d₀ : U₀ ⟶ Spec (.of K))
  [ConnectedSpace (pullback (Spec.algebraMap E L) d₁ : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap K Kbar) d₀ : Scheme)]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x₁ : Spec (.of Ω) ⟶ pullback (Spec.algebraMap E L) d₁)
  (x₀ : Spec (.of Λ) ⟶ pullback (Spec.algebraMap K Kbar) d₀)
  (p : ℕ) [Fact p.Prime]

local notation "G₁" => π₁ᵉᵗ(x₁)
local notation "G₀" => π₁ᵉᵗ(x₀)
local notation "A₁" => TopologicalAbelianization G₁
local notation "A₀" => TopologicalAbelianization G₀
local notation "Q₁" => AbelianProPQuotient p G₁
local notation "Q₀" => AbelianProPQuotient p G₀

/-- Transport the total kernel and the primary coinvariant isomorphism through
the equivariant comparison of generic fibres and the comparison of closed
tame fibres. The displayed isomorphism is induced by the transported map. -/
theorem exists_originalAbelianSpecialization_of_coefficientComparisons
    {I : Type v} {J : Type w} [Monoid I] [Monoid J]
    (l₁ : J →* Gal(L/E)) (hl₁ : Function.Surjective l₁)
    (r : I →* Gal(L/E)) (hr : Function.Surjective r) (l₀ : I →* Gal(Kbar/K))
    (e : A₁ ≃ₜ* A₀)
    (he : ∀ i z, e (geometricAbelianGaloisAction E L U₁ d₁ x₁ (r i) z) =
      geometricAbelianGaloisAction K Kbar U₀ d₀ x₀ (l₀ i) (e z))
    {T B₁ B₀ : Type (u + 1)} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [Group B₁] [TopologicalSpace B₁] [IsTopologicalGroup B₁]
    [CompactSpace B₁] [T2Space B₁] [TotallyDisconnectedSpace B₁]
    [Group B₀] [TopologicalSpace B₀] [IsTopologicalGroup B₀]
    [CompactSpace B₀] [T2Space B₀] [TotallyDisconnectedSpace B₀]
    [Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p B₀))]
    (j : TopologicalAbelianization B₁ ≃ₜ* TopologicalAbelianization B₀)
    (q : Q₁ ≃ₜ* AbelianProPQuotient p T)
    (s : A₁ →ₜ* TopologicalAbelianization B₁) (hs : Function.Surjective s)
    {C : FiniteGroupClass.{u + 1}} (hPro : HasOpenNormalBasisInClass C s.ker) :
    let _ : TotallyDisconnectedSpace (TopologicalAbelianization B₁) :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator B₁)
        (Subgroup.isClosed_closedCommutator B₁)
    let _ : TotallyDisconnectedSpace (TopologicalAbelianization B₀) :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator B₀)
        (Subgroup.isClosed_closedCommutator B₀)
    (∀ z : G₁, primaryQuotientMap p s (AbelianProPQuotient.mk p G₁ z) = 1 ↔
      inertiaTorsionFreeProjection p
        ((geometricPrimaryGaloisRepresentation E L d₁ x₁ p q).comp l₁)
        (Additive.ofMul (q (AbelianProPQuotient.mk p G₁ z))) = 0) →
    let S := (ContinuousMonoidHom.toContinuousMonoidHom j).comp
      (s.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm))
    Function.Surjective S ∧ HasOpenNormalBasisInClass C S.ker ∧
    ∃ d : Q₀ ≃ₜ* AbelianProPQuotient p T,
    let ρ : Representation ℤ_[p] I (Additive (AbelianProPQuotient p T)) :=
      (geometricPrimaryGaloisRepresentation K Kbar d₀ x₀ p d).comp l₀
    ∃ a : (ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants) ≃ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p B₀),
      ∀ z : G₀, a (inertiaTorsionFreeProjection p ρ
        (Additive.ofMul (d (AbelianProPQuotient.mk p G₀ z)))) =
        Additive.ofMul (primaryQuotientMap p S (AbelianProPQuotient.mk p G₀ z)) := by
  intro hB₁ hB₀ hK S
  let : TotallyDisconnectedSpace (TopologicalAbelianization B₁) := hB₁
  let : TotallyDisconnectedSpace (TopologicalAbelianization B₀) := hB₀
  let S₀ := s.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  have hS₀ (z : A₁) : S₀ (e z) = s z := congrArg s (e.symm_apply_apply z)
  have hSK : S.ker = S₀.ker :=
    MonoidHom.ker_comp_of_injective S₀.toMonoidHom j.toMonoidHom j.injective
  let J₀ := kernelContinuousMulEquiv e s.toMonoidHom S₀.toMonoidHom hS₀
  have hProS : HasOpenNormalBasisInClass C S.ker :=
    hSK ▸ HasOpenNormalBasisInClass.ofContinuousMulEquiv hPro J₀
  have hSurj : Function.Surjective S := j.surjective.comp (hs.comp e.symm.surjective)
  obtain ⟨d, hd⟩ := exists_originalPrimaryKernel_of_completed_inertia E L K Kbar
    d₁ d₀ x₁ x₀ p l₁ hl₁ r hr l₀ e he q s hK
  refine ⟨hSurj, hProS, d, ?_⟩
  intro ρ
  apply exists_primarySpecializationCoinvariantEquiv_of_representativeKernel p S hSurj d ρ
  intro z
  have hz := primaryQuotientMap_postcomp_equiv_eq_one_iff p S₀ j
    (AbelianProPQuotient.mk p G₀ z)
  exact hz.trans (hd z)

end

end AnabelianGeometry.WeightFiltration
