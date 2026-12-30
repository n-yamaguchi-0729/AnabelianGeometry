/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding
public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspRetainedDecomposition

/-!
# Aligned arithmetic normalizers at closed cusps

The actual field-source action has its literal constant restriction after
aligning the coefficient embedding. A closed-cusp decomposition image is
therefore the whole inertia normalizer exactly when the normalizer's labels
fix the selected residue embedding.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale SchemeTheory EtaleFundamentalGroups.Inertia
open AnabelianGeometry.WeightFiltration

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- At the aligned original arithmetic point the field-source label is
literal restriction on the given coefficients. -/
theorem fieldSource_arithmetic_restriction_label_of_alignedComparison
    (k F κ Ω : Type u) [Field k] [Field F] [Field κ] [Field Ω]
    [Algebra k F] [Algebra k κ] [Algebra k Ω]
    [Algebra F Ω] [Algebra κ Ω]
    [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
    [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosure F Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
    (hbase : (ξ F Ω ≫ j) ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫
      (eqToIso (congrArg fiber hbase)).symm =
        ((nonempty_fiber_iso ((ξ F Ω ≫ j) ≫ f) (ξ k κ)).some).symm)
    (γ : Gal(Ω/F)) :
    arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ j)
        (fieldSourceAbsoluteGaloisHom F Ω j γ) =
      (γ.restrictScalars k).restrictNormal κ := by
  let e := Scheme.Spec.mapIso γ.toRingEquiv.toCommRingCatIso.op
  have hfix : e.hom ≫ ξ F Ω = ξ F Ω := by
    change Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F Ω)) = _
    rw [← Spec.map_comp]
    exact congrArg (fun z : F →+* Ω => Spec.map (CommRingCat.ofHom z))
      γ.toAlgHom.comp_algebraMap
  have hsource : e.hom ≫ (ξ F Ω ≫ j) = ξ F Ω ≫ j := by
    rw [← Category.assoc, hfix]
  have hρ : γ.toRingHom.comp (algebraMap κ Ω) =
      (algebraMap κ Ω).comp ((γ.restrictScalars k).restrictNormal κ).toRingHom := by
    ext x
    exact ((γ.restrictScalars k).restrictNormal_commutes κ x).symm
  have hq : fieldSourceAbsoluteGaloisHom F Ω j γ =
      Aut.of (fiberSourceIso (ξ F Ω ≫ j) e ≪≫ eqToIso (congrArg fiber hsource)) := by
    apply Aut.ext
    apply Iso.ext
    ext W w
    apply (fiberObjEquivHom (ξ F Ω ≫ j) W).injective
    apply Over.OverMorphism.ext
    exact (fundamentalGroupHom_point_of_point_action j (ξ F Ω)
      (suppliedGaloisEquivFundamentalGroup F Ω γ) γ.toRingHom
      (suppliedGaloisEquivFundamentalGroup_point F Ω γ) W w).trans
      (fiberSourceIso_aut_point (ξ F Ω ≫ j) e hsource W w).symm
  rw [hq]
  exact arithmeticFundamentalGroupHom_sourceAction_of_alignedComparison k κ Ω f
    (ξ F Ω ≫ j) hbase halign e γ.toRingHom rfl ((γ.restrictScalars k).restrictNormal κ)
      hρ hsource

end AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.CuspidalInertia

universe u v

/-- An arithmetic subgroup containing inertia and normalizing it is the
whole normalizer when every normalizer label lifts in that same subgroup. -/
theorem arithmeticImage_normalizer_eq_of_projection_le
    {G P Γ : Type*} [Group G] [Group P] [Group Γ]
    (i : G →* P) (π : P →* Γ) (hi : Function.Injective i) (hker : i.range = π.ker)
    (J : Subgroup G) (hself : Subgroup.normalizer (J : Set G) = J)
    (D : Subgroup P) (hID : J.map i ≤ D) (hDN : D ≤ Subgroup.normalizer (J.map i : Set P))
    (hproj : (Subgroup.normalizer (J.map i : Set P)).map π ≤ D.map π) :
    D = Subgroup.normalizer (J.map i : Set P) := by
  apply le_antisymm hDN
  intro g hg
  obtain ⟨d, hd, hpd⟩ := hproj ⟨g, hg, rfl⟩
  have hdg : d⁻¹ * g ∈ π.ker := by
    change π (d⁻¹ * g) = 1
    rw [map_mul, map_inv, hpd, inv_mul_cancel]
  have hrange : d⁻¹ * g ∈ i.range := hker.symm ▸ hdg
  obtain ⟨x, hx⟩ := hrange
  let N := Subgroup.normalizer (J.map i : Set P)
  have hxN : x ∈ N.comap i := by
    change i x ∈ N
    rw [hx]
    exact N.mul_mem (N.inv_mem (hDN hd)) hg
  have hxJ : x ∈ J := by
    change x ∈ (Subgroup.normalizer (J.map i : Set P)).comap i at hxN
    rw [Subgroup.comap_normalizer_eq_of_le_range (J.map_le_range i),
      Subgroup.comap_map_eq_self_of_injective hi, hself] at hxN
    exact hxN
  have h := D.mul_mem hd (hID ⟨x, hxJ, rfl⟩)
  rw [hx] at h
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h

attribute [local instance] normalizationCommAlgGaloisAction

variable (k A F κ Ω : Type u)
  [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [Field κ] [Field Ω]
  [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  [Algebra.IsAlgebraic k (A ⧸ Q.under A)]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
  (hbase : (ξ F Ω ≫ j) ≫ c = ξ k Ω)
  (halign : fieldFiberExtensionIso k κ Ω ≪≫
    (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso ((ξ F Ω ≫ j) ≫ c) (ξ k κ)).some).symm)

include hbase halign in
/-- The same original decomposition subgroup in the aligned quotient
projects to exactly the literal residue stabilizer. -/
theorem closedCusp_arithmetic_quotient_decomposition_label_of_alignedComparison
    {P : Type v} [Group P]
    (ρ : π₁ᵉᵗ(ξ F Ω ≫ j) →* P) (π : P →* Gal(κ/k))
    (hπ : π.comp ρ = (arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)).toMonoidHom) :
    let q := ρ.comp (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom
    let D := (q.comp (normalizationDecompositionInclusion A F Ω Q)).range
    ∀ σ : Gal(κ/k), σ ∈ D.map π ↔
      ∀ a : A, σ (closedCuspResidueMap k A κ Ω Q a) = closedCuspResidueMap k A κ Ω Q a := by
  intro q D σ
  have hlabel (g : Gal(Ω/F)) : π (q g) = (g.restrictScalars k).restrictNormal κ :=
    (DFunLike.congr_fun hπ (fieldSourceAbsoluteGaloisHom F Ω j g)).trans
      (fieldSource_arithmetic_restriction_label_of_alignedComparison k F κ Ω c j hbase halign g)
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, hd⟩
    exact (closedCusp_exists_decomposition_lift_iff k A F κ Ω Q σ).mp
      ⟨d, (hlabel d.val).symm.trans hd⟩
  · intro hσ
    obtain ⟨d, hd⟩ := (closedCusp_exists_decomposition_lift_iff k A F κ Ω Q σ).mpr hσ
    exact ⟨q d.val, ⟨d, rfl⟩, (hlabel d.val).trans hd⟩

include hbase halign in
/-- For a self-normalizing geometric inertia image, the original aligned
decomposition is its full arithmetic normalizer exactly when the normalizer
fixes the residue embedding through its actual Galois labels. -/
theorem closedCusp_arithmetic_quotient_decomposition_eq_normalizer_iff_of_alignedComparison
    {G P : Type v} [Group G] [Group P]
    (ρ : π₁ᵉᵗ(ξ F Ω ≫ j) →* P) (π : P →* Gal(κ/k))
    (hπ : π.comp ρ = (arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)).toMonoidHom)
    (i : G →* P) (hi : Function.Injective i) (hker : i.range = π.ker)
    (J : Subgroup G) (hself : Subgroup.normalizer J.carrier = J) :
    let q := ρ.comp (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom
    let D := (q.comp (normalizationDecompositionInclusion A F Ω Q)).range
    let I := (Q.inertia Gal(Ω/F)).map q
    J.map i = I →
    (D = Subgroup.normalizer I.carrier ↔
      ∀ γ ∈ Subgroup.normalizer I.carrier, ∀ a : A,
        (π γ) (closedCuspResidueMap k A κ Ω Q a) = closedCuspResidueMap k A κ Ω Q a) := by
  intro q D I hI
  have hlabel (σ : Gal(κ/k)) : σ ∈ D.map π ↔
      ∀ a : A, σ (closedCuspResidueMap k A κ Ω Q a) = closedCuspResidueMap k A κ Ω Q a :=
    closedCusp_arithmetic_quotient_decomposition_label_of_alignedComparison
      k A F κ Ω Q c j hbase halign ρ π hπ σ
  obtain ⟨hIgeo, hDN, _⟩ :=
    closedCusp_arithmetic_quotient_decomposition_data k A F κ Ω Q c j hbase ρ π hπ
  change D ⊓ π.ker = I at hIgeo
  change D ≤ Subgroup.normalizer I.carrier at hDN
  have hID : I ≤ D := hIgeo ▸ (inf_le_left : D ⊓ π.ker ≤ D)
  constructor
  · intro h γ hγ
    have hγD : γ ∈ D := h.symm ▸ hγ
    exact (hlabel (π γ)).mp ⟨γ, hγD, rfl⟩
  · intro h
    have hproj : (Subgroup.normalizer I.carrier).map π ≤ D.map π := by
      rintro _ ⟨γ, hγ, rfl⟩
      exact (hlabel (π γ)).mpr (h γ hγ)
    rw [← hI]
    exact arithmeticImage_normalizer_eq_of_projection_le i π hi hker J hself D
      (hI.symm ▸ hID) (hI.symm ▸ hDN) (hI.symm ▸ hproj)

end AnabelianGeometry.CuspidalInertia
