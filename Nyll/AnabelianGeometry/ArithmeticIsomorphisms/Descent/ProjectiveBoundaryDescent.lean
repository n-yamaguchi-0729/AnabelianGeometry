/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.ProjectiveModelEquivariance
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GeometricGaloisDescent

/-! # Descending the reconstructed projective boundary matching

The same open-curve isomorphism that matches the coordinate labels descends:
three distinct boundary points suffice to prove that its actual scalar
extension intertwines the coefficient action.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ProjectiveLine NeronModelInfra
open scoped RatFunc

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- A projective model isomorphism matching the same equivariant boundary
labels descends to the original open curves, with its finite scalar extension
retained by the comparison square. -/
theorem exists_schemeIso_of_equivariant_projective_cusps
    (k E κ : Type) [Field k] [Field E] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    [FiniteDimensional k E] [_root_.IsGalois k E] [Normal k κ]
    {C₁ U₁ C₂ U₂ : Scheme} (c₁ : C₁ ⟶ Spec (.of k)) (i₁ : U₁ ⟶ C₁)
    (c₂ : C₂ ⟶ Spec (.of k)) (i₂ : U₂ ⟶ C₂)
    [GeometricallyConnected (i₁ ≫ c₁)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ U₁)
    (eC₁ : projectiveLineScheme κ ≅ pullback c₁ (specMap k κ))
    (eC₂ : projectiveLineScheme κ ≅ pullback c₂ (specMap k κ))
    (heC₁ : eC₁.hom ≫ pullback.snd c₁ (specMap k κ) = π κ 1)
    (heC₂ : eC₂.hom ≫ pullback.snd c₂ (specMap k κ) = π κ 1)
    (j₁ : pullback (specMap k κ) (i₁ ≫ c₁) ⟶ projectiveLineScheme κ)
    (j₂ : pullback (specMap k κ) (i₂ ≫ c₂) ⟶ projectiveLineScheme κ)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hproj₁ : j₁ ≫ eC₁.hom ≫ pullback.fst c₁ (specMap k κ) =
      pullback.snd (specMap k κ) (i₁ ≫ c₁) ≫ i₁)
    (hproj₂ : j₂ ≫ eC₂.hom ≫ pullback.fst c₂ (specMap k κ) =
      pullback.snd (specMap k κ) (i₂ ≫ c₂) ≫ i₂)
    (hbase₁ : j₁ ≫ π κ 1 = pullback.fst (specMap k κ) (i₁ ≫ c₁))
    (hbase₂ : j₂ ≫ π κ 1 = pullback.fst (specMap k κ) (i₂ ≫ c₂))
    (I : pullback (specMap k E) (i₁ ≫ c₁) ≅ pullback (specMap k E) (i₂ ≫ c₂))
    (hI : I.hom ≫ pullback.fst (specMap k E) (i₂ ≫ c₂) =
      pullback.fst (specMap k E) (i₁ ≫ c₁))
    (F : (κ × κ) ≃ₗ[κ] (κ × κ))
    (hFchart : (constantCoverIsoScalarExtension k E κ (i₁ ≫ c₁) (i₂ ≫ c₂) I hI).hom ≫ j₂ =
      j₁ ≫ (pairLinearCoordinateIso F).hom)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces j₁ ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces j₂)
    {ι : Type} (x y : ι → Projectivization κ (κ × κ)) (hx : Function.Injective x)
    (a b d : ι) (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (labels : ι ≃ (projectiveLineRatFuncModel κ).openBoundaryPlaces j₁)
    (hxlabels : ∀ v, (labels v).val = projectiveRatFuncPlace (x v))
    (hylabels : ∀ v, (τ (labels v)).val = projectiveRatFuncPlace (y v))
    (hF : ∀ v, projectiveLinearEquiv F (x v) = y v)
    (hGalois : ∀ σ : Gal(κ/k),
      ∃ (θ₁ θ₂ : projectiveLineScheme κ ≅ projectiveLineScheme κ)
        (g₁ g₂ : SemilinearAut κ (RatFunc κ)),
        (θ₁.hom ≫ eC₁.hom ≫ pullback.fst c₁ (specMap k κ) =
            eC₁.hom ≫ pullback.fst c₁ (specMap k κ) ∧
          θ₁.hom ≫ π κ 1 = π κ 1 ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
          SemilinearAut.baseAut g₁ = σ.toRingEquiv ∧
          ∀ v w : SchemeHomOver (𝟙 (Spec (.of κ))) (π κ 1),
            w.val ≫ θ₁.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ v.val →
              (projectiveLineRatFuncModel κ).pointEquivPlace w =
                g₁ • (projectiveLineRatFuncModel κ).pointEquivPlace v) ∧
        (θ₂.hom ≫ eC₂.hom ≫ pullback.fst c₂ (specMap k κ) =
            eC₂.hom ≫ pullback.fst c₂ (specMap k κ) ∧
          θ₂.hom ≫ π κ 1 = π κ 1 ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
          SemilinearAut.baseAut g₂ = σ.toRingEquiv ∧
          ∀ v w : SchemeHomOver (𝟙 (Spec (.of κ))) (π κ 1),
            w.val ≫ θ₂.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ v.val →
              (projectiveLineRatFuncModel κ).pointEquivPlace w =
                g₂ • (projectiveLineRatFuncModel κ).pointEquivPlace v) ∧
        ∃ hS : ∀ v : Place κ (RatFunc κ),
          v ∈ (projectiveLineRatFuncModel κ).openBoundaryPlaces j₁ ↔
            g₁ • v ∈ (projectiveLineRatFuncModel κ).openBoundaryPlaces j₁,
          ∀ v : (projectiveLineRatFuncModel κ).openBoundaryPlaces j₁,
            (τ ⟨g₁ • v.val, (hS v.val).mp v.property⟩).val = g₂ • (τ v).val) :
    ∃ J : U₁ ≅ U₂, J.hom ≫ (i₂ ≫ c₂) = i₁ ≫ c₁ ∧
      pullback.snd (specMap k E) (i₁ ≫ c₁) ≫ J.hom =
        I.hom ≫ pullback.snd (specMap k E) (i₂ ≫ c₂) := by
  apply exists_schemeIso_of_geometricGalois_equivariant k E κ (i₁ ≫ c₁) (i₂ ≫ c₂) xi I hI
  intro σ
  obtain ⟨θ₁, θ₂, g₁, g₂, ⟨hθ₁p, hθ₁b, hg₁b, hg₁⟩,
    ⟨hθ₂p, hθ₂b, hg₂b, hg₂⟩, hS, hτ⟩ := hGalois σ
  let r (v : ι) := labels.symm
    ⟨g₁ • (labels v).val, (hS (labels v).val).mp (labels v).property⟩
  have hr (v : ι) :
      labels (r v) = ⟨g₁ • (labels v).val, (hS (labels v).val).mp (labels v).property⟩ :=
    labels.apply_symm_apply _
  have hxr (v : ι) : g₁ • projectiveRatFuncPlace (x v) = projectiveRatFuncPlace (x (r v)) :=
    (congrArg (g₁ • ·) (hxlabels v).symm).trans
      ((congrArg Subtype.val (hr v)).symm.trans (hxlabels (r v)))
  have hyr (v : ι) : g₂ • projectiveRatFuncPlace (y v) = projectiveRatFuncPlace (y (r v)) :=
    (congrArg (g₂ • ·) (hylabels v).symm).trans
      ((hτ (labels v)).symm.trans
        ((congrArg (fun w => (τ w).val) (hr v)).symm.trans (hylabels (r v))))
  exact geometricOpenIso_equivariant_of_projective_boundary k κ c₁ i₁ c₂ i₂
    eC₁ eC₂ heC₁ heC₂ j₁ j₂ hproj₁ hproj₂ hbase₁ hbase₂
    (constantCoverIsoScalarExtension k E κ (i₁ ≫ c₁) (i₂ ≫ c₂) I hI) F hFchart
    σ θ₁ θ₂ g₁ g₂ hθ₁p hθ₂p hθ₁b hθ₂b hg₁ hg₂ (hg₁b.trans hg₂b.symm)
    x y hx a b d hab hda hdb r hxr hyr hF

end AnabelianGeometry.ArithmeticIsomorphisms
