/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeAbelianProperSquare
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.ProCGroups.Abelian.RelativeAbelianSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativePathComposition
public import Nyll.ProCGroups.Abelian.SigmaExactSequence

/-! # Equivariance and base paths of relative specialization -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

variable {B T G : Type u} [Group B] [Group T] [Group G]
  [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  (a : B →ₜ* T) (q : B →ₜ* G)
  (b : B ≃ₜ* B) (d : T ≃ₜ* T) (e : G ≃ₜ* G)
  (ha : ∀ v, d (a v) = a (b v)) (hq : ∀ v, e (q v) = q (b v))

local notation "A" => TopologicalAbelianization G
local notation "E" => TopologicalAbelianization.congr e

include ha hq in
/-- Compatibility of the primary coordinate with the chosen automorphisms
extends to the full relative abelian lift via the prime-to-residue comparison. -/
theorem relativeAbelianSpecializationLift_equivariant
    [IsTopologicalGroup B] [IsTopologicalGroup T] [CompactSpace B] [CompactSpace T]
    (p : ℕ) [Fact p.Prime] [TotallyDisconnectedSpace A]
    (h : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ a))
    (r : T →ₜ* A) (hr : ∀ v, r (a v) = TopologicalAbelianization.mk G (q v))
    (hp : ∀ v, (primaryQuotientPair p A (r (d v))).1 =
      (primaryQuotientPair p A (E (r v))).1) :
    ∀ v, r (d v) = E (r v) := by
  let r₁ := r.comp (ContinuousMonoidHom.toContinuousMonoidHom d)
  let r₂ := (ContinuousMonoidHom.toContinuousMonoidHom E).comp r
  have hEq : r₁ = r₂ := by
    apply relativeAbelianLift_ext_of_primeTo_comparison p a h r₁ r₂ _ hp
    apply ContinuousMonoidHom.ext
    intro v
    change r (d (a v)) = E (r (a v))
    rw [ha, hr, hr, TopologicalAbelianization.congr_apply_mk, hq]
  exact DFunLike.congr_fun hEq

include ha hq in
/-- The unique relative mixed lift intertwines the automorphisms of the
original geometric groups when its full relative abelian lift does. -/
theorem relativeMixedSpecializationLift_equivariant
    (sigma : Set ℕ) (r : T →ₜ* A) (hr : ∀ v, r (d v) = E (r v))
    (u : T →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma)
    (hu : u.comp a = (MixedAbelianProSigma.mk sigma).comp q)
    (hAb : (TopologicalAbelianization.mkₜ _).comp u =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r)
    (hUnique : ∀ v : T →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma,
      (v.comp a = (MixedAbelianProSigma.mk sigma).comp q ∧
        (TopologicalAbelianization.mkₜ _).comp v =
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) →
      v = u) :
    ∀ x, u (d x) = MixedAbelianProSigma.congr sigma e (u x) := by
  let M := MixedAbelianProSigma.Quotient (G := G) sigma
  let C := MixedAbelianProSigma.congr sigma e
  let eAb := TopologicalAbelianization.congr C
  let m : G →ₜ* M := MixedAbelianProSigma.mk sigma
  let v := (ContinuousMonoidHom.toContinuousMonoidHom C.symm).comp
    (u.comp (ContinuousMonoidHom.toContinuousMonoidHom d))
  have h₁ : v.comp a = m.comp q := by
    apply ContinuousMonoidHom.ext
    intro z
    change C.symm (u (d (a z))) = m (q z)
    rw [ha]
    apply C.injective
    rw [C.apply_symm_apply]
    have h₀ : C (m (q z)) = m (e (q z)) := MixedAbelianProSigma.congr_apply_mk sigma e (q z)
    rw [h₀, hq]
    exact DFunLike.congr_fun hu (b z)
  have h₂ (x : A) : eAb (TopologicalAbelianization.map m x) =
      TopologicalAbelianization.map m (E x) := by
    obtain ⟨z, rfl⟩ := TopologicalAbelianization.surjective_mk G x
    rw [TopologicalAbelianization.map_apply_mk, TopologicalAbelianization.congr_apply_mk,
      TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.map_apply_mk]
    exact congrArg (TopologicalAbelianization.mk M) (MixedAbelianProSigma.congr_apply_mk sigma e z)
  have h₃ : (TopologicalAbelianization.mkₜ M).comp v =
      (TopologicalAbelianization.map m).comp r := by
    apply ContinuousMonoidHom.ext
    intro x
    change TopologicalAbelianization.mk M (C.symm (u (d x))) =
      TopologicalAbelianization.map m (r x)
    apply eAb.injective
    have heAb (w : M) : eAb (TopologicalAbelianization.mk M (C.symm w)) =
        TopologicalAbelianization.mk M w := by
      change TopologicalAbelianization.congr C (TopologicalAbelianization.mk M (C.symm w)) = _
      rw [TopologicalAbelianization.congr_apply_mk, C.apply_symm_apply]
    rw [heAb, h₂]
    have ha' := DFunLike.congr_fun hAb (d x)
    change TopologicalAbelianization.mk M (u (d x)) =
      TopologicalAbelianization.map m (r (d x)) at ha'
    rw [hr] at ha'
    exact ha'
  have heq := hUnique v ⟨h₁, h₃⟩
  intro x
  have hh := DFunLike.congr_fun heq x
  change C.symm (u (d x)) = u x at hh
  exact (C.apply_symm_apply (u (d x))).symm.trans (congrArg C hh)

/-- An automorphism of the closed, relative open and proper groups
preserves the unique relative mixed lift. The two abelian coordinates are
determined by the actual closed and proper restriction maps. -/
theorem relativeMixedLift_equivariant_of_proper_square
    {B T P G : Type u} [Group B] [Group T] [Group P] [Group G]
    [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace P] [TopologicalSpace G]
    [IsTopologicalGroup B] [IsTopologicalGroup T] [IsTopologicalGroup G]
    [CompactSpace B] [CompactSpace T] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (p : ℕ) [Fact p.Prime]
    (a : B →ₜ* T) (j : T →ₜ* P) (q : B →ₜ* G)
    (b : B ≃ₜ* B) (d : T ≃ₜ* T) (F : P →ₜ* P) (e : G ≃ₜ* G)
    (ha : ∀ z, d (a z) = a (b z)) (hj : ∀ z, j (d z) = F (j z))
    (hq : ∀ z, e (q z) = q (b z))
    (hProper : Function.Surjective (j.comp a))
    (hPrimeTo : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ a))
    (r : T →ₜ* TopologicalAbelianization G)
    (hr : ∀ z, r (a z) = TopologicalAbelianization.mk G (q z))
    (rₚ : P →ₜ* AbelianProPQuotient p G)
    (hp : ∀ z, (primaryQuotientPair p (TopologicalAbelianization G) (r z)).1 = rₚ (j z))
    (sigma : Set ℕ) (u : T →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma)
    (hu : u.comp a = (MixedAbelianProSigma.mk sigma).comp q)
    (hAb : (TopologicalAbelianization.mkₜ _).comp u =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r)
    (hUnique : ∀ u' : T →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma,
      (u'.comp a = (MixedAbelianProSigma.mk sigma).comp q ∧
        (TopologicalAbelianization.mkₜ _).comp u' =
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) →
      u' = u) :
    ∀ z, u (d z) = MixedAbelianProSigma.congr sigma e (u z) := by
  let Ab := TopologicalAbelianization G
  let action := TopologicalAbelianization.congr e
  let _ : TotallyDisconnectedSpace Ab := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator _)
  have hClosed (z : B) : r (a (b z)) = action (r (a z)) := by
    rw [hr, hr, TopologicalAbelianization.congr_apply_mk, hq]
  have hR := relativeAbelianLift_natural_of_proper_square p a a j j
    (b : B →ₜ* B) (d : T →ₜ* T) F (action : Ab →ₜ* Ab)
    ha hj hProper hPrimeTo r r hClosed rₚ rₚ hp hp
  exact relativeMixedSpecializationLift_equivariant a q b d e ha hq sigma r hR u hu hAb hUnique

end AnabelianGeometry.WeightFiltration

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- When the relative lift is fixed, changing the specialization path conjugates
the actual mixed specialization by the relative image of the difference path. -/
theorem mixedSpecialization_eq_conj_of_relativePaths
    {W S : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]
    (a : W ⟶ S) (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ S)
    (t t' : fiber (x ≫ a) ≅ fiber y)
    {H : Type (u + 1)} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (sigma : Set ℕ) (r : π₁ᵉᵗ(y) →ₜ* H)
    (p q : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ* H)
    (hp : ∀ v : π₁ᵉᵗ(x),
      p (MixedAbelianProSigma.mk sigma v) = r (t.conjAut (fundamentalGroupHom a x v)))
    (hq : ∀ v : π₁ᵉᵗ(x),
      q (MixedAbelianProSigma.mk sigma v) = r (t'.conjAut (fundamentalGroupHom a x v))) :
    let g : π₁ᵉᵗ(y) := Aut.of (t.symm ≪≫ t')
    ∀ z, q z = r g * p z * (r g)⁻¹ := by
  intro g z
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma (π₁ᵉᵗ(x))) z
  let b := fundamentalGroupHom a x v
  have ht : t ≪≫ (t.symm ≪≫ t') = t' := by
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have h (v : π₁ᵉᵗ(x ≫ a)) : t'.conjAut v = g * t.conjAut v * g⁻¹ := by
    rw [← ht, Iso.trans_conjAut]
    apply Aut.ext
    apply Iso.ext
    rfl
  have hp' := hp v
  have hq' := hq v
  change p (MixedAbelianProSigma.mk sigma v) = r (t.conjAut b) at hp'
  change q (MixedAbelianProSigma.mk sigma v) = r (t'.conjAut b) at hq'
  change q (MixedAbelianProSigma.mk sigma v) = r g * p (MixedAbelianProSigma.mk sigma v) * (r g)⁻¹
  rw [hq', hp', h b, map_mul, map_mul, map_inv]

end AnabelianGeometry.WeightFiltration
