module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMetabelianCuspDecomposition

/-!
# Transport of the actual split-cusp decomposition groups

A geometric inertia conjugator for a marked equivalence transports the
original arithmetic decomposition images by the same conjugation.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

section OneConfiguration

variable (k κ : Type) [Field k] [CharZero k]
    [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]

/-- Mapping from the chosen geometric inertia through either actual quotient
diagram gives identical arithmetic subgroups. -/
theorem rationalConfigurationMetabelianInertia_arithmetic_image_eq
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    let E := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
      ((rationalConfigurationOpen s).ι ≫ π k 1)
      ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω) ell
    let ι := (rationalConfigurationRetainedProjection k κ s Ω ell).toMonoidHom.ker.subtype.comp
      E.toMonoidHom
    let I := rationalConfigurationChosenInertia k κ s Ω v
    (I.map (proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom).map ι =
      (I.map (rationalConfigurationGeometricInclusion k κ s Ω).toMonoidHom).map
        (arithmeticProPMetabelianMk ell q).toMonoidHom := by
  intro q E ι I
  rw [Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun f => I.map f)
  apply MonoidHom.ext
  intro x
  exact geometricProPMetabelianKernelEquiv_apply_mk k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω) ell x

end OneConfiguration

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)

include hs ht in
/-- The same conjugation transports the original retained arithmetic
inertia and decomposition subgroups. -/
theorem rationalConfigurationMetabelianDecomposition_map_of_inertia
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t)) :
    let E₁ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
      ((rationalConfigurationOpen s).ι ≫ π k 1)
      ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω₁) ell
    let E₂ := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen t : Scheme)
      ((rationalConfigurationOpen t).ι ≫ π k 1)
      ((originalFieldGeometricScheme k κ t).genericExtensionMorphism Ω₂) ell
    let ι₁ := (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom.ker.subtype.comp
      E₁.toMonoidHom
    let ι₂ := (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom.ker.subtype.comp
      E₂.toMonoidHom
    let eΔ := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    let J₁ := (rationalConfigurationChosenInertia k κ s Ω₁ v).map
      (proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω₁)).toMonoidHom
    let J₂ := (rationalConfigurationChosenInertia k κ t Ω₂ w).map
      (proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ t Ω₂)).toMonoidHom
    let qout₁ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω₁)
    let qout₂ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ t Ω₂)
    let D₁ := (rationalConfigurationChosenDecomposition k κ s Ω₁ v).map qout₁.toMonoidHom
    let D₂ := (rationalConfigurationChosenDecomposition k κ t Ω₂ w).map qout₂.toMonoidHom
    ∀ (a : MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω₂ ell) 2),
      ((J₁.map eΔ.toMonoidHom).map (MulAut.conj a).toMonoidHom = J₂) →
      (((J₁.map ι₁).map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom =
        J₂.map ι₂) ∧
      ((D₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = D₂) := by
  intro E₁ E₂ ι₁ ι₂ eΔ J₁ J₂ qout₁ qout₂ D₁ D₂ a ha
  have hD₁ : D₁ = Subgroup.normalizer (J₁.map ι₁).carrier := by
    have hi := rationalConfigurationMetabelianInertia_arithmetic_image_eq k κ s Ω₁ ell v
    change J₁.map ι₁ = _ at hi
    rw [hi]
    exact rationalConfigurationMetabelianDecomposition_eq_normalizer k κ s Ω₁ ell v hs
  have hD₂ : D₂ = Subgroup.normalizer (J₂.map ι₂).carrier := by
    have hi := rationalConfigurationMetabelianInertia_arithmetic_image_eq k κ t Ω₂ ell w
    change J₂.map ι₂ = _ at hi
    rw [hi]
    exact rationalConfigurationMetabelianDecomposition_eq_normalizer k κ t Ω₂ ell w ht
  have hker (x : MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω₁ ell) 2) :
      ι₂ (eΔ x) = Φ (ι₁ x) := by
    let p₁ := (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    let p₂ := (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom
    let f := kernelContinuousMulEquiv Φ p₁ p₂ hΦ
    exact congrArg Subtype.val (E₂.apply_symm_apply (f (E₁ x)))
  let f := Φ.toMulEquiv.trans (MulAut.conj (ι₂ a))
  let g := eΔ.toMulEquiv.trans (MulAut.conj a)
  have hcomm (x : MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω₁ ell) 2) :
      ι₂ (g x) = f (ι₁ x) := by
    change ι₂ (a * eΔ x * a⁻¹) = ι₂ a * Φ (ι₁ x) * (ι₂ a)⁻¹
    rw [map_mul, map_mul, map_inv, hker]
  have hg : J₁.map g.toMonoidHom = J₂ :=
    (Subgroup.map_map J₁ (MulAut.conj a).toMonoidHom eΔ.toMonoidHom).symm.trans ha
  have hI : (J₁.map ι₁).map f.toMonoidHom = J₂.map ι₂ := by
    have hcomp : f.toMonoidHom.comp ι₁ = ι₂.comp g.toMonoidHom :=
      MonoidHom.ext (fun x => (hcomm x).symm)
    calc
      (J₁.map ι₁).map f.toMonoidHom = J₁.map (f.toMonoidHom.comp ι₁) :=
        Subgroup.map_map J₁ f.toMonoidHom ι₁
      _ = J₁.map (ι₂.comp g.toMonoidHom) := congrArg (fun u => J₁.map u) hcomp
      _ = (J₁.map g.toMonoidHom).map ι₂ := (Subgroup.map_map J₁ ι₂ g.toMonoidHom).symm
      _ = J₂.map ι₂ := congrArg (fun J => J.map ι₂) hg
  refine ⟨(Subgroup.map_map (J₁.map ι₁)
    (MulAut.conj (ι₂ a)).toMonoidHom Φ.toMonoidHom).trans hI, ?_⟩
  calc
    (D₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = D₁.map f.toMonoidHom :=
      Subgroup.map_map D₁ (MulAut.conj (ι₂ a)).toMonoidHom Φ.toMonoidHom
    _ = (Subgroup.normalizer (J₁.map ι₁).carrier).map f.toMonoidHom :=
      congrArg (fun J => J.map f.toMonoidHom) hD₁
    _ = Subgroup.normalizer ((J₁.map ι₁).map f.toMonoidHom).carrier :=
      Subgroup.map_normalizer_eq_of_bijective (J₁.map ι₁) f.bijective
    _ = Subgroup.normalizer (J₂.map ι₂).carrier :=
      congrArg (fun J => Subgroup.normalizer J.carrier) hI
    _ = D₂ := hD₂.symm

end AnabelianGeometry.WeightFiltration
