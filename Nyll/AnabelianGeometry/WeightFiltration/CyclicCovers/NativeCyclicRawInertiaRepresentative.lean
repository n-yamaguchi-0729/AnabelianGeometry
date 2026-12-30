module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeCyclicModelInertia
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicChartGeometricInclusion

/-! # Raw representatives from the exact local geometric cover inertia -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  placeBaseAmbientAlgebra placeBaseAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Restrict the actual local cover inertia to the arithmetic cover. Its
literal arithmetic model image is the included geometric model inertia
representative, whose primary value is computed by the same root parameter. -/
theorem rationalConfiguration_nativeCyclicRawInertia_of_commonChart
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    {G A : Scheme} [IsIntegral G] [IsIntegral A]
    [Algebra κ G.functionField] [Algebra G.functionField Ω] [Algebra A.functionField Ω]
    [Algebra A.functionField G.functionField] [IsScalarTower A.functionField G.functionField Ω]
    [IsSepClosure G.functionField Ω] [IsSepClosure A.functionField Ω]
    (f : G ⟶ A) (I : G ≅ originalFieldGeometricScheme k κ s)
    (J : A ≅ (rationalConfigurationOpen s : Scheme))
    (C : RatFunc κ ≃ₐ[κ] G.functionField) :
    let U := originalFieldGeometricScheme k κ s
    let z := rationalConfigurationArithmeticBasePoint k κ s Ω
    let y := U.genericExtensionMorphism Ω
    let g := G.genericExtensionMorphism Ω
    let a := A.genericExtensionMorphism Ω
    let base := Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
      ((rationalConfigurationOpen s).ι ≫ π k 1)
    let D := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    ∀ (_hSq : I.hom ≫ base = f ≫ J.hom) (hg : g ≫ I.hom = y)
      (ha : a ≫ J.hom = z) (_hf : g ≫ f = a),
      (algebraMap G.functionField Ω).comp C.toRingHom =
        (algebraMap U.functionField Ω).comp D.toRingHom →
      ∀ (v : Place κ G.functionField)
        (_hv : v = Place.congrRingEquiv C.toRingEquiv C.commutes p.val)
        (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal]
        (b : (primeToRootsSystem κ κ).inverseLimit),
        let ρ := actualNormalizationInertiaElement v.toValuationSubring G.functionField Ω Q
          (placeInertiaConstantRootsEquiv κ G.functionField Ω v Q b)
        let x := absoluteGenericGaloisToFundamentalGroup A Ω (ρ.restrictScalars A.functionField)
        let t := pointedFundamentalGroupHom I.hom g y hg
          (absoluteGenericGaloisToFundamentalGroup G Ω ρ)
        pointedFundamentalGroupHom J.hom a z ha x =
          rationalConfigurationGeometricInclusion k κ s Ω t ∧
          TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ s Ω ell t) =
            rationalConfigurationPrimaryBoundaryHom k κ s Ω ell p
              (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b) := by
  intro U z y g a base D coeff hSq hg ha hf hchart v hv Q maxQ b ρ x t
  subst v
  have hNat := absoluteGenericGaloisToFundamentalGroup_pointed_naturality f Ω hf ρ
  have hInc := rationalConfiguration_nativeCyclicChart_geometricInclusion k κ Ω s f I J hSq
    g a hg ha hf (absoluteGenericGaloisToFundamentalGroup G Ω ρ)
  refine ⟨(congrArg (pointedFundamentalGroupHom J.hom a z ha) hNat.symm).trans hInc, ?_⟩
  exact rationalConfiguration_nativePrimeInertia_of_commonChart
    k κ s hs Ω ell p I hg C hchart Q b

/-- The arithmetic representative obtained by restricting a geometric
cover automorphism maps to its actual retained geometric base representative.
The displayed arithmetic point may be the originally marked basepoint. -/
theorem nativeCyclicCover_absoluteRepresentative_into_base
    {G A X Y : Scheme} [IsIntegral G] [IsIntegral A] [IsIntegral X]
    (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra G.functionField Ω] [Algebra A.functionField Ω] [Algebra X.functionField Ω]
    [Algebra A.functionField G.functionField] [IsScalarTower A.functionField G.functionField Ω]
    [Algebra X.functionField G.functionField] [IsScalarTower X.functionField G.functionField Ω]
    [IsSepClosure G.functionField Ω] [IsSepClosure A.functionField Ω]
    [IsSepClosure X.functionField Ω]
    (f : G ⟶ A) (g : G ⟶ X) (j : A ⟶ Y) (b : X ⟶ Y)
    (hSquare : g ≫ b = f ≫ j)
    (z : Spec (.of Ω) ⟶ Y)
    (hf : G.genericExtensionMorphism Ω ≫ f = A.genericExtensionMorphism Ω)
    (hg : G.genericExtensionMorphism Ω ≫ g = X.genericExtensionMorphism Ω)
    (hj : A.genericExtensionMorphism Ω ≫ j = z)
    (hb : X.genericExtensionMorphism Ω ≫ b = z)
    (σ : Gal(Ω/G.functionField)) :
    pointedFundamentalGroupHom j (A.genericExtensionMorphism Ω) z hj
        (absoluteGenericGaloisToFundamentalGroup A Ω (σ.restrictScalars A.functionField)) =
      pointedFundamentalGroupHom b (X.genericExtensionMorphism Ω) z hb
        (absoluteGenericGaloisToFundamentalGroup X Ω (σ.restrictScalars X.functionField)) := by
  let qA := pointedFundamentalGroupHom j (A.genericExtensionMorphism Ω) z hj
  let qX := pointedFundamentalGroupHom b (X.genericExtensionMorphism Ω) z hb
  have hfσ := absoluteGenericGaloisToFundamentalGroup_pointed_naturality f Ω hf σ
  have hgσ := absoluteGenericGaloisToFundamentalGroup_pointed_naturality g Ω hg σ
  have h := pointedFundamentalGroupHom_commSquare g b f j hSquare
    (G.genericExtensionMorphism Ω) (X.genericExtensionMorphism Ω)
    (A.genericExtensionMorphism Ω) z hg hb hf hj
  exact (congrArg qA hfσ.symm).trans
    ((DFunLike.congr_fun h (absoluteGenericGaloisToFundamentalGroup G Ω σ)).symm.trans
      (congrArg qX hgσ))

end AnabelianGeometry.WeightFiltration
