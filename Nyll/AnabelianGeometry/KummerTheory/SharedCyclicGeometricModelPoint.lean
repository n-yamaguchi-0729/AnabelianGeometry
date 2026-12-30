module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicRootAmbientField

/-! # The same original geometric lift in the rational cyclic model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- The original geometric generic point has the specified coefficient
projection at any of its actual ambient field embeddings. -/
theorem rationalConfiguration_genericExtension_coeff_point
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω] :
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
          ((rationalConfigurationOpen s).ι ≫ π k 1) =
      Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) := by
  intro coefficientAmbient
  have h := (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.2.2.2
  rw [rationalConfigurationBaseChangeChart_comp_π] at h
  exact h

/-- The native geometric lift maps to the literal rational model point.
Its arithmetic projection uses the same chosen lift and its coefficient
projection is fixed by the common root field. -/
theorem rationalConfiguration_sharedCyclicGeometricModel_point
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ] [Algebra (RatFunc κ) Ω]
    [IsAlgClosure (RatFunc κ) Ω]
    (s S : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m)
    (G : FiniteEtale (originalFieldGeometricScheme k κ s))
    {A : Scheme} (J : A ≅ (rationalConfigurationOpen S : Scheme))
    (q : G.left ⟶ A) (I : G.left ≅ originalFieldGeometricScheme k κ S)
    (xG : Spec (.of Ω) ⟶ G.left) (xA : Spec (.of Ω) ⟶ A) (hGA : xG ≫ q = xA) :
    let φ := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let g := (rationalConfigurationOpen S).ι ≫ π k 1
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
    let : Algebra (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ S Ω
    I.hom ≫ pullback.snd φ g = q ≫ J.hom →
    I.hom ≫ pullback.fst φ g = G.hom ≫ pullback.fst φ f →
    xA ≫ J.hom = rationalConfigurationArithmeticBasePoint k κ S Ω →
    xG ≫ G.hom = (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω →
    xG ≫ I.hom = (originalFieldGeometricScheme k κ S).genericExtensionMorphism Ω := by
  intro φ f g baseAmbient coverAmbient hI₁ hI₂ hA hG
  let Aκ := (algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ))
  let : IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω :=
    rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω s m hm
  let : IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω :=
    rationalConfigurationSharedAmbient_isAlgClosure k κ S Ω
  apply pullback.hom_ext
  · rw [Category.assoc, hI₂, ← Category.assoc, hG]
    have h₁ := rationalConfiguration_genericExtension_coeff_point k κ Ω s
    have h₂ := rationalConfiguration_genericExtension_coeff_point k κ Ω S
    have hc₁ : (rationalConfigurationGeometricAmbientMap k κ s Ω).comp
        (algebraMap κ (RatFunc κ)) = Aκ :=
      rationalConfigurationCyclicBaseAmbient_constants k κ Ω s m hm
    have hc₂ : (rationalConfigurationGeometricAmbientMap k κ S Ω).comp
        (algebraMap κ (RatFunc κ)) = Aκ := by
      rw [rationalConfigurationSharedAmbient_map]
    change _ = Spec.map (CommRingCat.ofHom
      ((rationalConfigurationGeometricAmbientMap k κ S Ω).comp
        (algebraMap κ (RatFunc κ)))) at h₂
    change _ = Spec.map (CommRingCat.ofHom
      ((rationalConfigurationGeometricAmbientMap k κ s Ω).comp
        (algebraMap κ (RatFunc κ)))) at h₁
    exact h₁.trans ((congrArg (fun r => Spec.map (CommRingCat.ofHom r))
      (hc₁.trans hc₂.symm)).trans h₂.symm)
  · rw [Category.assoc, hI₁, ← Category.assoc, hGA, hA]
    rfl

end AnabelianGeometry.KummerTheory
