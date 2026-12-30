/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.BijectiveClosedMixedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedClosedArithmeticSpecializationCharZero

/-! # Marked arithmetic lifts for a bijective closed mixed comparison -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- Choose actual pointed paths for the fixed coefficient actions and retain
the original generic and residue labels on the same mixed specialization.
The native closed-fibre, kernel, and coefficient-square comparisons supply
the premises in residue characteristic zero. -/
theorem exists_markedOpenSpecializationLiftFamily_residueCharZero
    (k κ F K : Type) [Field k] [Field κ] [Field F] [Field K] [Algebra F K]
    [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    {B Y V W O X : Scheme} [IsIntegral B] [IsIntegral Y] [ConnectedSpace V]
    [ConnectedSpace W] [ConnectedSpace O] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (i : Y ⟶ B) [IsOpenImmersion i]
    (f : X ⟶ Spec (.of F)) :
    let b₀ := i ≫ c
    let β := Spec.algebraMap k κ
    let V₀ := pullback β b₀
    let p₀ := pullback.snd β b₀
    ∀ [IsIntegral V₀] (J : V ≅ V₀) (marking : TameGenericMarking k κ b₀),
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra V₀.functionField Λ := marking.fieldAlgebra
    ∀ (y : Spec (.of Λ) ⟶ V),
    let y₀ := y ≫ J.hom
    y₀ = (V₀ : Scheme).genericExtensionMorphism Λ →
    ∀ (a : W ⟶ O) (b : V ⟶ O) {Ω : Type} [Field Ω] [IsSepClosed Ω]
      (x : Spec (.of Ω) ⟶ W) (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
      (P : W ⟶ pullback (Spec.algebraMap F K) f),
    let π := tameArithmeticProjection k κ c i (y₀ ≫ p₀)
    let g := (tameProjection c i (y₀ ≫ p₀)).comp
      ((fundamentalGroupHom p₀ y₀).comp (fundamentalGroupHom J.hom y))
    ∀ {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      (q : π₁ᵉᵗ(y) →ₜ* G) (d : G ≃ₜ* π.ker), (∀ z, (d (q z)).val = g z) →
    ∀ (sigma : Set ℕ),
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    ∀ (hClosed : Function.Bijective (MixedAbelianProSigma.map sigma (fundamentalGroupHom b y)))
      (ρ : Gal(K/F) →* Gal(κ/k)),
    (∀ σ : Gal(K/F), ∃ (F₀ : O ≅ O) (Fη : W ≅ W) (Fₛ : V ≅ V),
        Fη.hom ≫ a = a ≫ F₀.hom ∧ Fₛ.hom ≫ b = b ≫ F₀.hom ∧
        Fη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K f σ).hom ∧
        Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ b₀ (ρ σ)).hom) →
    let sp := mixedSpecializationOfBijectiveClosedFibre sigma α (fundamentalGroupHom b y) q hClosed
    ∀ δ : Gal(K/F), ∃ (Fη : W ≅ W) (r : fiber (x ≫ Fη.hom) ≅ fiber x),
      Fη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K f δ⁻¹).hom ∧
      let Dη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ r)
      Nonempty (ClosedMixedFibreArithmeticLift sigma π q g sp Dη (ρ δ)) := by
  intro b₀ β V₀ p₀ hV₀ J marking Λ hAlg y y₀ hy
    a b Ω hΩ hSep x t P π g G hG hTop hGroup hCompact q d hd sigma α hClosed ρ hSquares sp δ
  obtain ⟨F₀, Fη, Fₛ, hη, hₛ, hP, hJ⟩ := hSquares δ⁻¹
  obtain ⟨r⟩ := nonempty_fiber_iso (x ≫ Fη.hom) x
  obtain ⟨rₛ⟩ := nonempty_fiber_iso (y ≫ Fₛ.hom) y
  refine ⟨Fη, r, hP, ?_⟩
  have hLift := nonempty_closedMixedFibreArithmeticLift_of_bijective_markedClosedFibre
    k κ c i J marking y hy (ρ δ⁻¹) Fₛ hJ a b Fη F₀ hη hₛ x t r rₛ q d hd sigma hClosed
  rw [map_inv, inv_inv] at hLift
  exact hLift

end AnabelianGeometry.WeightFiltration
