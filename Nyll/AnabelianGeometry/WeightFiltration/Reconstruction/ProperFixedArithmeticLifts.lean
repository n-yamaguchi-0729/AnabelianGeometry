/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperResidueArithmeticSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMarkedSpecializationIntertwining

/-! # Fixed geometric lifts for proper arithmetic specialization -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms IsLocalRing
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- Fixed generic and residue coefficient squares provide the whole
family of pointed lifts for the literal proper specialization. The
generic label is the original Galois element and the residue label is
its image under the given specialization homomorphism. -/
theorem exists_properSpecializationLiftFamily_of_fixedCoefficientSquares
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsSepClosed (ResidueField R)]
    (k F K : Type) [Field k] [Field F] [Field K] [Algebra F K]
    [Algebra k (ResidueField R)] [IsAlgClosure k (ResidueField R)] [IsSepClosure k (ResidueField R)]
    {C B X : Scheme} [IsIntegral B] [CompactSpace B] [QuasiSeparatedSpace B]
    (f : C ⟶ Spec (.of R)) [IsProper f]
    (c : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (a : X ⟶ Spec (.of F))
    {L Ω : Type} [Field L] [Field Ω] [IsSepClosed Ω]
    (η : Spec (.of L) ⟶ Spec (.of R)) [ConnectedSpace (pullback f η : Scheme)]
    (x : Spec (.of Ω) ⟶ pullback f η)
    (ρ : Gal(K/F) →* Gal(ResidueField R/k)) (sigma : Set ℕ) :
    let κ := ResidueField R
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let b := (𝟙 B) ≫ c
    let β := Spec.algebraMap k κ
    let V := pullback f s
    let W := pullback β b
    let p := pullback.snd β b
    ∀ [ConnectedSpace V] [IsIntegral W] (J : V ≅ W) (marking : TameGenericMarking k κ b),
    let Λ := SeparableClosure B.functionField
    let _ : Algebra W.functionField Λ := marking.fieldAlgebra
    ∀ (y : Spec (.of Λ) ⟶ V),
    let y₀ := y ≫ J.hom
    y₀ = (W : Scheme).genericExtensionMorphism Λ →
    ∀ (t : fiber (x ≫ pullback.fst f η) ≅ fiber (y ≫ pullback.fst f s))
      (P : pullback f η ⟶ pullback (Spec.algebraMap F K) a),
    let π := tameArithmeticProjection k κ c (𝟙 B) (y₀ ≫ p)
    let g := (tameProjection c (𝟙 B) (y₀ ≫ p)).comp
      ((fundamentalGroupHom p y₀).comp (fundamentalGroupHom J.hom y))
    ∀ (d : π₁ᵉᵗ(y) ≃ₜ* π.ker), (∀ z, (d z).val = g z) →
    (∀ σ : Gal(K/F), ∃ (A : C ≅ C) (Aη : pullback f η ≅ pullback f η) (Aₛ : V ≅ V),
        Aη.hom ≫ pullback.fst f η = pullback.fst f η ≫ A.hom ∧
        Aₛ.hom ≫ pullback.fst f s = pullback.fst f s ≫ A.hom ∧
        Aη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K a σ).hom ∧
        Aₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ b (ρ σ)).hom) →
    let hs : s = Spec.map (CommRingCat.ofHom (RingHom.id κ)) ≫
        Spec.map (CommRingCat.ofHom (residue R)) := by
      change _ = Spec.map (𝟙 (CommRingCat.of κ)) ≫ _
      rw [Spec.map_id, Category.id_comp]
    let sp := MixedAbelianProSigma.map sigma
      (properCompleteGeometricSpecializationHom R f s (RingHom.id κ) hs η x y t)
    ∀ δ : Gal(K/F), ∃ (Aη : pullback f η ≅ pullback f η)
      (r : fiber (x ≫ Aη.hom) ≅ fiber x),
      Aη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K a δ⁻¹).hom ∧
      let A := FullOuterEquiv.schemeIsoGroupEquiv x x Aη (pullbackFiberIso Aη.hom x ≪≫ r)
      Nonempty (ClosedMixedFibreArithmeticLift sigma π
        (ContinuousMonoidHom.id π₁ᵉᵗ(y)) g sp A (ρ δ)) := by
  intro κ s b β V W p hV hW J marking Λ hΛ y y₀ hy t P π g d hd hSquares hs sp δ
  obtain ⟨A, Aη, Aₛ, hη, hₛ, hP, hJ⟩ := hSquares δ⁻¹
  obtain ⟨r⟩ := nonempty_fiber_iso (x ≫ Aη.hom) x
  obtain ⟨rₛ⟩ := nonempty_fiber_iso (y ≫ Aₛ.hom) y
  refine ⟨Aη, r, hP, ?_⟩
  have hLift := nonempty_properClosedMixedFibreArithmeticLift_of_completedCoefficientSquare
    R k f c J marking y hy (ρ δ⁻¹) Aₛ hJ η x A Aη hη hₛ t r rₛ sigma d hd
  rw [map_inv, inv_inv] at hLift
  exact hLift

end AnabelianGeometry.WeightFiltration
