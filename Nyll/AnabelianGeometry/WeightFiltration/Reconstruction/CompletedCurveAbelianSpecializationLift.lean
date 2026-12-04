/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeResidueSpecializationInputs

/-! # The representative data for comparison with a lifted residue isomorphism -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The relative pointed specialization, its representative on the original
residue fibre, and the precise transfer along the original geometric projection. -/
structure CompletedCurveAbelianSpecializationLift
    {Q W V V₀ U : Scheme} (a : W ⟶ Q) (b : V ⟶ Q) (P₀ : W ⟶ U)
    (J : V ≅ V₀)
    {Λ Ω Ξ : Type} [Field Λ] [Field Ω] [Field Ξ]
    [IsSepClosed Λ] [IsSepClosed Ω] [IsSepClosed Ξ]
    (x : Spec (.of Λ) ⟶ W) (y : Spec (.of Ω) ⟶ V) (z : Spec (.of Ξ) ⟶ U)
    (p : ℕ) [Fact p.Prime]
    {G H P : Type 1} {Γ : Type} [Group G] [Group H] [Group P] [Group Γ]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace Γ]
    [IsTopologicalGroup G] [CompactSpace G] [CompactSpace P]
    (π : P →ₜ* Γ) (g : π₁ᵉᵗ(y ≫ J.hom) →ₜ* H) (k : H →ₜ* P)
    (e : G ≃ₜ* π.ker) (F : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ*
      TopologicalAbelianization G) where
  /-- The path comparing the relative generic and closed points. -/
  relativePath : fiber (x ≫ a) ≅ fiber (y ≫ b)
  /-- The path comparing the completed generic point with the original point. -/
  originalPath : fiber (x ≫ P₀) ≅ fiber z
  /-- The restriction of the pointed relative open to the closed abelian group. -/
  relativeRestriction : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G
  /-- The tame projection at the point transported to the original closed open. -/
  residueTame : π₁ᵉᵗ(y ≫ J.hom) →ₜ* G
  /-- Its arithmetic representative is the original marked one. -/
  residueRepresentative (v : π₁ᵉᵗ(y ≫ J.hom)) : (e (residueTame v) : P) = k (g v)
  /-- Its abelian value is the restriction of the same relative representative. -/
  residueAbelian (v : π₁ᵉᵗ(y)) :
    TopologicalAbelianization.map residueTame
        (geometricAbelianMap y (y ≫ J.hom) J.hom (Iso.refl _)
          (TopologicalAbelianization.mk _ v)) = relativeRestriction (fundamentalGroupHom b y v)
  /-- Change of geometric constants along the specified projection. -/
  originalEquiv : TopologicalAbelianization π₁ᵉᵗ(x) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(z)
  /-- The change of constants is induced by the displayed projection and path. -/
  originalEquiv_apply (v : TopologicalAbelianization π₁ᵉᵗ(x)) :
    originalEquiv v = geometricAbelianMap x z P₀ originalPath v
  /-- The specialization restricted to the relative generic group is surjective. -/
  surjective : Function.Surjective (TopologicalAbelianization.lift
    (relativeRestriction.comp
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut relativePath)).comp
        (fundamentalGroupHom a x))))
  /-- The kernel on the relative abelianization is pro-primary. -/
  primary : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (TopologicalAbelianization.lift
    (relativeRestriction.comp
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut relativePath)).comp
        (fundamentalGroupHom a x)))).ker
  /-- Closed specialization is surjective after removing the residue characteristic. -/
  primeToClosed : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ
    (fundamentalGroupHom b y))
  /-- This same specialization is the one transported to the original group. -/
  transport :
    F = (TopologicalAbelianization.lift (relativeRestriction.comp
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut relativePath)).comp
        (fundamentalGroupHom a x)))).comp
      (ContinuousMonoidHom.toContinuousMonoidHom originalEquiv.symm)

/-- At the pointed closed-open comparison the same tame representative
determines both the arithmetic kernel element and the abelian restriction. -/
theorem exists_residueTameAndAbelianMaps_of_completedOpenIso
    {U V W : Scheme} (I : U ≅ V) (b : U ⟶ W) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ U)
    {G H P : Type 1} {Γ : Type}
    [Group G] [Group H] [Group P] [Group Γ]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace Γ]
    [IsTopologicalGroup G] [CompactSpace G] [CompactSpace P]
    (π : P →ₜ* Γ)
    (q : π₁ᵉᵗ(x) →ₜ* G) (e : G ≃ₜ* π.ker)
    (a : π₁ᵉᵗ(x ≫ I.hom) →ₜ* H) (k : H →ₜ* P)
    (h : ∀ z, (e (q z) : P) = k (a (fundamentalGroupHom I.hom x z)))
    (r : π₁ᵉᵗ(x ≫ b) →ₜ* TopologicalAbelianization G)
    (hr : ∀ z, r (fundamentalGroupHom b x z) = TopologicalAbelianization.mk G (q z)) :
    ∃ d : π₁ᵉᵗ(x ≫ I.hom) →ₜ* G,
      (∀ w, (e (d w) : P) = k (a w)) ∧
      ∀ z : π₁ᵉᵗ(x),
        TopologicalAbelianization.map d
            (geometricAbelianMap x (x ≫ I.hom) I.hom (Iso.refl _)
              (TopologicalAbelianization.mk _ z)) = r (fundamentalGroupHom b x z) := by
  obtain ⟨d, hd, hRep⟩ := exists_residueTameMap_of_completedOpenIso I x π q e a k h
  refine ⟨d, hRep, ?_⟩
  intro z
  have hRefl (g : Aut (fiber (x ≫ I.hom))) : (Iso.refl _).conjAut g = g := by
    apply Aut.ext
    simp only [Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  change TopologicalAbelianization.mk G
      (d ((Iso.refl _).conjAut (fundamentalGroupHom I.hom x z))) = _
  rw [hRefl, hd]
  exact (hr z).symm

end AnabelianGeometry.WeightFiltration
