/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperCompleteSpecializationAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedResidueCoefficientSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization

/-! # Arithmetic lifts for the actual proper mixed specialization -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms IsLocalRing
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The coefficient lift on the original proper residue curve intertwines
the literal proper specialization on the complete family. Its label is
the inverse of the actual coefficient automorphism. -/
theorem nonempty_properClosedMixedFibreArithmeticLift_of_completedCoefficientSquare
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsSepClosed (ResidueField R)]
    (k : Type) [Field k] [Algebra k (ResidueField R)]
    [IsAlgClosure k (ResidueField R)] [IsSepClosure k (ResidueField R)]
    {C B : Scheme} [IsIntegral B] [CompactSpace B] [QuasiSeparatedSpace B]
    (f : C ⟶ Spec (.of R)) [IsProper f]
    (c : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] :
    let κ := ResidueField R
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let fₛ := (𝟙 B) ≫ c
    let V := pullback f s
    let W := pullback (Spec.algebraMap k κ) fₛ
    let bₛ := pullback.snd (Spec.algebraMap k κ) fₛ
    ∀ [ConnectedSpace V] [IsIntegral W] (J : V ≅ W) (M : TameGenericMarking k κ fₛ),
    let Λ := SeparableClosure B.functionField
    let _ : Algebra W.functionField Λ := M.fieldAlgebra
    ∀ (y : Spec (.of Λ) ⟶ V),
    let y₀ := y ≫ J.hom
    y₀ = (W : Scheme).genericExtensionMorphism Λ →
    ∀ (σ : Gal(κ/k)) (Fₛ : V ≅ V),
    Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ fₛ σ).hom →
    ∀ {L Ω : Type} [Field L] [Field Ω] [IsSepClosed Ω]
      (η : Spec (.of L) ⟶ Spec (.of R)) [ConnectedSpace (pullback f η : Scheme)]
      (x : Spec (.of Ω) ⟶ pullback f η)
      (F : C ≅ C) (Fη : pullback f η ≅ pullback f η),
    Fη.hom ≫ pullback.fst f η = pullback.fst f η ≫ F.hom →
    Fₛ.hom ≫ pullback.fst f s = pullback.fst f s ≫ F.hom →
    ∀ (t : fiber (x ≫ pullback.fst f η) ≅ fiber (y ≫ pullback.fst f s))
      (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (_tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y)
      (sigma : Set ℕ),
    let π := tameArithmeticProjection k κ c (𝟙 B) (y₀ ≫ bₛ)
    let g := (tameProjection c (𝟙 B) (y₀ ≫ bₛ)).comp
      ((fundamentalGroupHom bₛ y₀).comp (fundamentalGroupHom J.hom y))
    ∀ (d : π₁ᵉᵗ(y) ≃ₜ* π.ker), (∀ v, (d v).val = g v) →
    let hₛ : s = Spec.map (CommRingCat.ofHom (RingHom.id κ)) ≫
        Spec.map (CommRingCat.ofHom (residue R)) := by
      change _ = Spec.map (𝟙 (CommRingCat.of κ)) ≫ _
      rw [Spec.map_id, Category.id_comp]
    let sp := MixedAbelianProSigma.map sigma
      (properCompleteGeometricSpecializationHom R f s (RingHom.id κ) hₛ η x y t)
    let dη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
    Nonempty (ClosedMixedFibreArithmeticLift sigma π
      (ContinuousMonoidHom.id π₁ᵉᵗ(y)) g sp dη σ⁻¹) := by
  intro κ s fₛ V W bₛ hV hW J M Λ hAlg y y₀ hy σ Fₛ hFₛ L Ω hL hΩ hSep
    η hConn x F Fη hη hClosed t tη tₛ sigma π g d hd hₛ sp dη
  obtain ⟨z, hz, hZ⟩ :=
    exists_residue_tameArithmeticLift_of_markedCoefficientSquare k κ c (𝟙 B)
      J M y hy σ Fₛ hFₛ tₛ
  let ds := FullOuterEquiv.schemeIsoGroupEquiv y y Fₛ (pullbackFiberIso Fₛ.hom y ≪≫ tₛ)
  have hds (v : π₁ᵉᵗ(y)) : ds v = tₛ.conjAut (fundamentalGroupHom Fₛ.hom y v) := by
    change FullOuterEquiv.schemeIsoGroupEquiv y y Fₛ (pullbackFiberIso Fₛ.hom y ≪≫ tₛ) v = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  let q := ContinuousMonoidHom.id π₁ᵉᵗ(y)
  obtain ⟨e, he, hConj⟩ := exists_geometricConjugation_of_arithmeticKernel π d q g hd ds z
    (fun v => (congrArg g (hds v)).trans (hZ v)) sigma
  have hExact : e = ds := ContinuousMulEquiv.ext fun v => (he v).symm
  subst e
  obtain ⟨w, hw⟩ := properComplete_mixedSpecialization_equivariant_up_to_inner
    R f s (RingHom.id κ) hₛ η x y F Fη Fₛ hη hClosed t tη tₛ sigma
  let E := (MixedAbelianProSigma.congr sigma d).trans (arithmeticGeometricKernelEquiv sigma π)
  let z₀ := arithmeticMk sigma π.ker z
  let p := arithmeticProjection sigma π
  obtain ⟨z', hz', hAction⟩ := exists_arithmeticLift_of_specialized_conjugation
    p.toMonoidHom E.toMulEquiv sp.toMonoidHom (MixedAbelianProSigma.congr sigma dη).toMulEquiv
    (MixedAbelianProSigma.congr sigma ds).toMulEquiv z₀ w hConj hw
  exact ⟨⟨d, hd, z', hz'.trans hz, hAction⟩⟩

end AnabelianGeometry.WeightFiltration
