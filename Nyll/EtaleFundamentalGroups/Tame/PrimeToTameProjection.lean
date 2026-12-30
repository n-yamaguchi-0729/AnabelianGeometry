/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildCharacters
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma

/-!
# Prime-to-characteristic tame restriction

The actual normalization wild groups are pro-p in characteristic p.
Therefore every map to a pro-Sigma group with p excluded factors through
tame restriction. In particular the actual abelian pro-Sigma quotient is
unchanged by restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
  AlgebraicGeometry.FiniteEtale TopologicalSpace SchemeTheory NeronModelInfra
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

universe u v

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  Inertia.normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : ℕ) [Fact p.Prime] [CharP k p] {sigma : Set ℕ} (hp : p ∉ sigma)
  {H : Type v} [Group H] [TopologicalSpace H] [ContinuousMul H] [T2Space H]
  (hH : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) H)

local notation "F" => U.functionField
local notation "Ωη" => SeparableClosure U.functionField
local notation "iη" => U.fromSpecStalk (genericPoint U)
local notation "η" => ξ (U.functionField) Ωη ≫ iη

include hp hH in
private theorem tameProjection_generic_ker_le_proSigma (q : π₁ᵉᵗ(η) →ₜ* H) :
    (tameProjection c j η).toMonoidHom.ker ≤ q.toMonoidHom.ker := by
  rw [tameProjection_ker c j]
  apply (boundaryWildKernel_le_ker_iff k F Ωη c j iη q).mpr
  intro a ha _
  suffices hkill : normalizationWildImageAt k F Ωη c j iη a ha ≤ q.toMonoidHom.ker from
    fun _ hγ => hkill hγ
  let A := X.presheaf.stalk a
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c a ha
  let : Algebra A F := genericFieldSourceStalkAlgebra (iη ≫ j) a
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (iη ≫ j) a
  let : Algebra A Ωη := ((algebraMap F Ωη).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ωη := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k A := stalkAlgebra c a
  let v : k →+* IsLocalRing.ResidueField A :=
    (IsLocalRing.residue A).comp (algebraMap k A)
  have : CharP (IsLocalRing.ResidueField A) p := charP_of_injective_ringHom v.injective p
  change (⨆ Q : MaximalSpectrum (normalizationCommAlgCat A Ωη),
    let : Q.asIdeal.IsMaximal := Q.isMaximal
    (Inertia.actualNormalizationWildSubgroup A F Ωη Q.asIdeal).map
      ((fieldSourceAbsoluteGaloisHom F Ωη iη).toMonoidHom.comp
        (Inertia.actualNormalizationInertiaInclusion A F Ωη Q.asIdeal).hom')) ≤ _
  apply iSup_le
  intro Q
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  rintro γ ⟨τ, hτ, rfl⟩
  exact continuousMonoidHom_eq_one_of_proP_to_proSigma p hp
    (Inertia.actualNormalizationWildGroup_hasPGroupOpenNormalBasis A F Ωη Q.asIdeal p)
    hH (q.comp (normalizationWildFieldSourceHom A F Ωη Q.asIdeal iη)) ⟨τ, hτ⟩

include hp hH in
/-- Every continuous map to a Hausdorff pro-Sigma group kills the original
wild kernel if the characteristic is excluded from Sigma. -/
theorem tameProjection_ker_le_proSigma
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (q : π₁ᵉᵗ(x) →ₜ* H) :
    (tameProjection c j x).toMonoidHom.ker ≤ q.toMonoidHom.ker := by
  obtain ⟨t⟩ := nonempty_fiber_iso η x
  let e := continuousConjAut t
  let et := tameBasepointChange c j t
  intro g hg
  have hc := tameBasepointChange_projection c j t (e.symm g)
  change et (tameProjection c j η (e.symm g)) = tameProjection c j x (e (e.symm g)) at hc
  rw [e.apply_symm_apply, show tameProjection c j x g = 1 from hg, ← map_one et] at hc
  have hd : e.symm g ∈ (tameProjection c j η).toMonoidHom.ker := et.injective hc
  have hq : q (e (e.symm g)) = 1 :=
    tameProjection_generic_ker_le_proSigma c j p hp hH
      (q.comp (ContinuousMonoidHom.ofClass e)) hd
  exact (congrArg q (e.apply_symm_apply g)).symm.trans hq

include hp hH in
/-- A map to a prime-to-characteristic pro-Sigma group factors continuously
through the tame restriction, with its values on all original representatives. -/
theorem exists_tameProSigmaFactor
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (q : π₁ᵉᵗ(x) →ₜ* H) :
    ∃ f : π₁ᵗ(c, j, x) →ₜ* H, ∀ g, f (tameProjection c j x g) = q g := by
  let t := tameProjection c j x
  have ht := tameProjection_surjective c j x
  have hker := tameProjection_ker_le_proSigma c j p hp hH x q
  let f := t.toMonoidHom.liftOfSurjective ht ⟨q.toMonoidHom, hker⟩
  have hf (g : π₁ᵉᵗ(x)) : f (t g) = q g :=
    MonoidHom.liftOfRightInverse_comp_apply
      (f := t.toMonoidHom) (f_inv := Function.surjInv ht)
      (Function.rightInverse_surjInv ht) ⟨q.toMonoidHom, hker⟩ g
  have hcont : Continuous f := by
    apply (Topology.IsQuotientMap.of_surjective_continuous
      ht t.continuous_toFun).continuous_iff.mpr
    convert q.continuous_toFun using 1
    funext g
    exact hf g
  exact ⟨⟨f, hcont⟩, hf⟩

include hp in
/-- Tame restriction induces the original comparison on the maximal abelian
pro-Sigma quotients for any set of primes excluding the characteristic. -/
theorem tameAbelianProSigmaMap_bijective
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    Function.Bijective
      (AbelianProSigmaQuotient.map sigma (tameProjection c j x)) := by
  let q := AbelianProSigmaQuotient.mk sigma (π₁ᵉᵗ(x))
  let t := tameProjection c j x
  let m := AbelianProSigmaQuotient.map sigma t
  have hq := AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma (π₁ᵉᵗ(x))
  obtain ⟨f, hf⟩ := exists_tameProSigmaFactor c j p hp hq x q
  let l := AbelianProSigmaQuotient.lift sigma f hq
  have hl : Function.LeftInverse l m := by
    intro a
    obtain ⟨g, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma (π₁ᵉᵗ(x)) a
    exact hf g
  refine ⟨hl.injective, ?_⟩
  intro a
  obtain ⟨g, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma (π₁ᵗ(c, j, x)) a
  obtain ⟨b, rfl⟩ := tameProjection_surjective c j x g
  exact ⟨q b, rfl⟩

end EtaleFundamentalGroups.Tame
