/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildCharacters
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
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

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  Inertia.normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : ℕ) [Fact p.Prime] [CharP k p] {sigma : Set ℕ} (hp : p ∉ sigma)
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (D : Subgroup H) (hD : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) D)

local notation "F" => U.functionField
local notation "Ωη" => SeparableClosure U.functionField
local notation "iη" => U.fromSpecStalk (genericPoint U)
local notation "η" => ξ (U.functionField) Ωη ≫ iη

include hp hD in
private theorem tameProjection_generic_ker_le_of_proSigma_image
    (q : π₁ᵉᵗ(η) →ₜ* H)
    (hq : (tameProjection c j η).ker ≤ D.comap q.toMonoidHom) :
    (tameProjection c j η).toMonoidHom.ker ≤ q.toMonoidHom.ker := by
  rw [tameProjection_ker c j]
  apply (boundaryWildKernel_le_ker_iff k F Ωη c j iη q).mpr
  intro a ha hb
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
  let image (Q : MaximalSpectrum (normalizationCommAlgCat A Ωη)) : Subgroup (π₁ᵉᵗ(η)) :=
    let : Q.asIdeal.IsMaximal := Q.isMaximal
    (Inertia.actualNormalizationWildSubgroup A F Ωη Q.asIdeal).map
      ((fieldSourceAbsoluteGaloisHom F Ωη iη).toMonoidHom.comp
        (Inertia.actualNormalizationInertiaInclusion A F Ωη Q.asIdeal).hom')
  change (⨆ Q, image Q) ≤ _
  apply iSup_le
  intro Q
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  let W := (Inertia.actualNormalizationWildGroup A F Ωη Q.asIdeal).carrier
  let ι := normalizationWildFieldSourceHom A F Ωη Q.asIdeal iη
  have hι (t : W) : ι t ∈ (tameProjection c j η).ker := by
    rw [tameProjection_ker c j]
    apply Subgroup.le_topologicalClosure
    apply Subgroup.subset_normalClosure
    refine ⟨a, ha, hb, ?_⟩
    change ι t ∈ (⨆ Q, image Q)
    exact (le_iSup image Q) ⟨t.val, t.property, rfl⟩
  let ψ : W →ₜ* D :=
    { toMonoidHom := (q.comp ι).toMonoidHom.codRestrict D (fun t => hq (hι t))
      continuous_toFun := (q.comp ι).continuous_toFun.subtype_mk _ }
  rintro γ ⟨τ, hτ, rfl⟩
  exact congrArg Subtype.val (continuousMonoidHom_eq_one_of_proP_to_proSigma p hp
    (Inertia.actualNormalizationWildGroup_hasPGroupOpenNormalBasis A F Ωη Q.asIdeal p)
    hD ψ ⟨τ, hτ⟩)

include hp hD in
/-- If the original wild kernel maps into a pro-Sigma subgroup and Sigma
excludes the characteristic, the map kills the original wild kernel. -/
theorem tameProjection_ker_le_of_proSigma_image
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (q : π₁ᵉᵗ(x) →ₜ* H)
    (hq : (tameProjection c j x).ker ≤ D.comap q.toMonoidHom) :
    (tameProjection c j x).toMonoidHom.ker ≤ q.toMonoidHom.ker := by
  obtain ⟨t⟩ := nonempty_fiber_iso η x
  let e := continuousConjAut t
  let et := tameBasepointChange c j t
  intro g hg
  have hc := tameBasepointChange_projection c j t (e.symm g)
  change et (tameProjection c j η (e.symm g)) = tameProjection c j x (e (e.symm g)) at hc
  rw [e.apply_symm_apply, show tameProjection c j x g = 1 from hg, ← map_one et] at hc
  have hd : e.symm g ∈ (tameProjection c j η).toMonoidHom.ker := et.injective hc
  let qη := q.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
  have hqη : (tameProjection c j η).ker ≤ D.comap qη.toMonoidHom := by
    intro v hv
    apply hq
    have h := tameBasepointChange_projection c j t v
    change et (tameProjection c j η v) = tameProjection c j x (e v) at h
    rw [show tameProjection c j η v = 1 from hv, map_one] at h
    exact h.symm
  have hkill : q (e (e.symm g)) = 1 :=
    tameProjection_generic_ker_le_of_proSigma_image c j p hp D hD qη hqη hd
  exact (congrArg q (e.apply_symm_apply g)).symm.trans hkill

end EtaleFundamentalGroups.Tame
