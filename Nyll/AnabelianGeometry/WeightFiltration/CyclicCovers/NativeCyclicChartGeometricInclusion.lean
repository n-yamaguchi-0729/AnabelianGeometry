module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PointedCoverArithmeticGeometricSquare
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalConfigurationCuspRecognition

/-! # Genuine geometric representatives in the arithmetic cyclic chart -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- The actual arithmetic and geometric charts carry the original raw
representatives through the literal geometric-to-arithmetic inclusion. -/
theorem rationalConfiguration_nativeCyclicChart_geometricInclusion
    (k κ Ω : Type) [Field k] [Field κ] [Algebra k κ] [Infinite k] [Field Ω]
    (s : Finset (Projectivization k (k × k)))
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    {G A : Scheme} (q : G ⟶ A)
    (I : G ≅ originalFieldGeometricScheme k κ s)
    (J : A ≅ (rationalConfigurationOpen s : Scheme)) :
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let b := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let y := (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω
    let x := rationalConfigurationArithmeticBasePoint k κ s Ω
    ∀ (_ : I.hom ≫ b = q ≫ J.hom)
      (y₀ : Spec (.of Ω) ⟶ G) (x₀ : Spec (.of Ω) ⟶ A)
      (hy : y₀ ≫ I.hom = y) (hx : x₀ ≫ J.hom = x) (hq : y₀ ≫ q = x₀)
      (g : π₁ᵉᵗ(y₀)),
      pointedFundamentalGroupHom J.hom x₀ x hx
          (pointedFundamentalGroupHom q y₀ x₀ hq g) =
        rationalConfigurationGeometricInclusion k κ s Ω
          (pointedFundamentalGroupHom I.hom y₀ y hy g) := by
  intro f b y x hSquare y₀ x₀ hy hx hq g
  have hb : y ≫ b = x := rfl
  have h := pointedFundamentalGroupHom_commSquare I.hom b q J.hom hSquare
    y₀ y x₀ x hy hb hq hx
  exact (DFunLike.congr_fun h g).symm

end AnabelianGeometry.WeightFiltration
