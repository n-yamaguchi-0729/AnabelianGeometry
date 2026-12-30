/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointRationality
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointOrbits
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Rational centers and geometric fibers of the original first cover

Every original base point lifts to the actual normalization and hence to its
first cover. Full arithmetic image of an actual closed stabilizer forces its
base point to be an actual rational point. Conversely, above a rational base
point, the geometric first kernel acts transitively: an arbitrary Galois
displacement is corrected by a decomposition element with the same constant
label. All comparisons retain the original normalization representatives.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups ProCGroups.Abelian NeronModelInfra
open scoped IsMulCommutative

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

private local instance integralOpenDominant
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

/-- Every original base point lifts to the normalization in the given
generic field extension. -/
theorem openGenericNormalization_fromNormalization_surjective
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (j : U ⟶ C) [IsOpenImmersion j]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] :
    Function.Surjective (U.genericExtensionMorphism Ω ≫ j).fromNormalization := by
  let f := U.genericExtensionMorphism Ω ≫ j
  have : IsDominant (U.genericExtensionMorphism Ω) := by
    change IsDominant (Spec.algebraMap U.functionField Ω ≫
      U.fromSpecStalk (genericPoint U))
    infer_instance
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  have : IsDominant f.fromNormalization :=
    IsDominant.of_comp f.toNormalization f.fromNormalization
  have : Surjective f.fromNormalization :=
    surjective_of_isDominant_of_isClosed_range _ f.fromNormalization.isClosedMap.isClosed_range
  exact f.fromNormalization.surjective

/-- The original normalization supplies an actual first-cover point above
every original base point. -/
theorem firstCoverNormalizationBase_surjective
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
    (j : U ⟶ C) [IsOpenImmersion j]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ) :
    Function.Surjective (firstCoverNormalizationBase j Ω π) := by
  intro x
  obtain ⟨z, hz⟩ := openGenericNormalization_fromNormalization_surjective j Ω x
  exact ⟨firstCoverNormalizationPointMk j Ω π z, hz⟩

/-- An actual rational section has a closed center in the original curve. -/
theorem rationalPoint_center_isClosed
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsSeparated c]
    (P : SchemeHomOver (𝟙 (Spec (.of k))) c) :
    IsClosed ({P.val (IsLocalRing.closedPoint k)} : Set C) := by
  have : IsClosedImmersion P.val := isClosedImmersion_of_comp_eq_id c P.val P.property
  have h := P.val.isClosedMap ({IsLocalRing.closedPoint k} : Set (Spec (.of k)))
    isClosed_singleton
  exact (congrArg (fun S : Set C => IsClosed S)
    (Set.image_singleton (f := fun a : Spec (.of k) => P.val a)
      (a := IsLocalRing.closedPoint k))).mp h

variable (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) (j : U ⟶ C) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P₁" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω))))
local notation "π₁" => arithmeticFirstProjection π

omit [IsNormalIntegral C] in
/-- Full arithmetic image of the actual closed first-cover stabilizer
constructs a rational point with exactly its original center. -/
theorem exists_rationalPoint_of_firstCover_arithmetic_lifts [IsProper c]
    (x : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C))
    (h : ∀ γ : Gal(κ/k), ∃ d : MulAction.stabilizer P₁ x, π₁ d.val = γ) :
    ∃ P : SchemeHomOver (𝟙 (Spec (.of k))) c,
      P.val (IsLocalRing.closedPoint k) = firstCoverNormalizationBase j Ω π x := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have hbase : U.fromSpecStalk (genericPoint U) ≫ (j ≫ c) = Spec.algebraMap k F :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (j ≫ c) (genericPoint U)
  let _ := openGenericNormalizationPointAction j Ω
  have hlifts : ∀ γ : Gal(κ/k), ∃ τ : Gal(Ω/F),
      τ ∈ MulAction.stabilizer Gal(Ω/F) z ∧
        π (absoluteGenericGaloisToFundamentalGroup U Ω τ) = γ := by
    intro γ
    obtain ⟨d, hd⟩ := h γ
    have hdD := (congrArg (fun H : Subgroup P₁ => d.val ∈ H)
      (firstCoverNormalizationPoint_stabilizer j Ω π z)).mp d.property
    obtain ⟨τ, hτ, hτd⟩ := hdD
    exact ⟨τ, hτ, (congrArg π₁ hτd).trans hd⟩
  exact exists_rationalPoint_of_normalization_arithmetic_lifts k κ Ω c j hbase z hx hlifts

/-- The actual first-cover fiber over an original rational point is one
geometric first-kernel orbit. The arithmetic displacement is corrected by
an element of the same original decomposition group. -/
theorem firstCoverRationalPoint_exists_geometric_smul
    (P : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : firstCoverNormalizationBase j Ω π x = P.val (IsLocalRing.closedPoint k))
    (hy : firstCoverNormalizationBase j Ω π y = P.val (IsLocalRing.closedPoint k)) :
    ∃ a : (π₁).toMonoidHom.ker, (a : P₁) • x = y := by
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  obtain ⟨γ, hγ⟩ := firstCoverNormalizationPoint_exists_smul_of_base_eq
    j Ω π x y (hx.trans hy.symm)
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  obtain ⟨d, hd⟩ := firstCoverNormalizationPoint_exists_arithmetic_lift_of_rational
    k κ Ω c j P.val P.property z hx (π₁ γ)
  refine ⟨⟨γ * d.val⁻¹, ?_⟩, ?_⟩
  · change π₁ (γ * d.val⁻¹) = 1
    rw [map_mul, map_inv, hd, mul_inv_cancel]
  · change (γ * d.val⁻¹) • firstCoverNormalizationPointMk j Ω π z = y
    rw [mul_smul, show d.val⁻¹ • firstCoverNormalizationPointMk j Ω π z =
      firstCoverNormalizationPointMk j Ω π z from
        (MulAction.stabilizer P₁ (firstCoverNormalizationPointMk j Ω π z)).inv_mem d.property]
    exact hγ

/-- The full inertia intersection is independent of the actual first-cover
lift over a rational center. The geometric displacement acts trivially on
the original commutative geometric kernel, before any abelianization. -/
theorem firstCoverRationalPoint_inertia_eq
    (P : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : firstCoverNormalizationBase j Ω π x = P.val (IsLocalRing.closedPoint k))
    (hy : firstCoverNormalizationBase j Ω π y = P.val (IsLocalRing.closedPoint k)) :
    MulAction.stabilizer P₁ x ⊓ (π₁).toMonoidHom.ker =
      MulAction.stabilizer P₁ y ⊓ (π₁).toMonoidHom.ker := by
  have hle (x' y' : FirstCoverNormalizationPoint j Ω π)
      (hx' : firstCoverNormalizationBase j Ω π x' = P.val (IsLocalRing.closedPoint k))
      (hy' : firstCoverNormalizationBase j Ω π y' = P.val (IsLocalRing.closedPoint k)) :
      MulAction.stabilizer P₁ x' ⊓ (π₁).toMonoidHom.ker ≤
        MulAction.stabilizer P₁ y' ⊓ (π₁).toMonoidHom.ker := by
    obtain ⟨a, ha⟩ := firstCoverRationalPoint_exists_geometric_smul
      k κ Ω c j P x' y' hx' hy'
    rintro b ⟨hbD, hbA⟩
    refine ⟨?_, hbA⟩
    rw [← ha, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    refine ⟨b, hbD, ?_⟩
    have hcomm : a * (⟨b, hbA⟩ : (π₁).toMonoidHom.ker) =
        (⟨b, hbA⟩ : (π₁).toMonoidHom.ker) * a := mul_comm _ _
    have hval : a.val * b = b * a.val := congrArg Subtype.val hcomm
    change a.val * b * a.val⁻¹ = b
    rw [hval, mul_assoc, mul_inv_cancel, mul_one]
  exact le_antisymm (hle x y hx hy) (hle y x hy hx)

end EtaleFundamentalGroups.Inertia
