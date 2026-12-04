/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedResidueCoefficientSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.RelativeMixedPointedSurjective

/-! # Mixed specialization at a marked closed point in residue characteristic zero -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- When closed-fibre comparison is bijective, its inverse constructs the
mixed specialization and the marked residue lift intertwines the generic action. -/
theorem nonempty_closedMixedFibreArithmeticLift_of_bijective_markedClosedFibre
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    {B Y V : Scheme} [IsIntegral B] [IsIntegral Y] [ConnectedSpace V]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (i : Y ⟶ B) [IsOpenImmersion i] :
    let fₛ := i ≫ c
    let β := Spec.algebraMap k κ
    let W := pullback β fₛ
    let bₛ := pullback.snd β fₛ
    ∀ [IsIntegral W] (J : V ≅ W) (M : TameGenericMarking k κ fₛ),
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra W.functionField Λ := M.fieldAlgebra
    ∀ (y : Spec (.of Λ) ⟶ V),
    let yₛ := y ≫ J.hom
    yₛ = (W : Scheme).genericExtensionMorphism Λ →
    ∀ (σ : Gal(κ/k)) (Fₛ : V ≅ V),
    Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ fₛ σ).hom →
    let P := π₁ᵗ(c, i, yₛ ≫ bₛ)
    let π := tameArithmeticProjection k κ c i (yₛ ≫ bₛ)
    let g := (tameProjection c i (yₛ ≫ bₛ)).comp
      ((fundamentalGroupHom bₛ yₛ).comp (fundamentalGroupHom J.hom y))
    ∀ {U O : Scheme} [ConnectedSpace U] [ConnectedSpace O]
      (a : U ⟶ O) (b : V ⟶ O) (Fη : U ≅ U) (F₀ : O ≅ O),
      Fη.hom ≫ a = a ≫ F₀.hom → Fₛ.hom ≫ b = b ≫ F₀.hom →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
      (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
      (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (_tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y),
    ∀ {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G]
      (q : π₁ᵉᵗ(y) →ₜ* G) (d : G ≃ₜ* π.ker), (∀ v, (d (q v) : P) = g v) →
    ∀ (sigma : Set ℕ),
    let closedMap := MixedAbelianProSigma.map sigma (fundamentalGroupHom b y)
    ∀ (hClosed : Function.Bijective closedMap),
    let closedComparison := ContinuousMulEquiv.ofBijectiveCompactToT2
      closedMap.toMonoidHom closedMap.continuous hClosed
    let relativeLift := (MixedAbelianProSigma.map sigma q).comp
      (ContinuousMonoidHom.toContinuousMonoidHom closedComparison.symm)
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let sp := relativeLift.comp (MixedAbelianProSigma.map sigma α)
    let dη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
    Nonempty (ClosedMixedFibreArithmeticLift sigma π q g sp dη σ⁻¹) := by
  intro fₛ β W bₛ hW J M Λ hField y yₛ hy σ Fₛ hFₛ P π g
    U O hU hO a b Fη F₀ hη hs Ω hΩ hSepΩ x t tη tₛ
    G hG hTop hGroup hCompact q d hd sigma closedMap hClosed closedComparison
    relativeLift α sp dη
  obtain ⟨z, hz, hZ⟩ :=
    exists_residue_tameArithmeticLift_of_markedCoefficientSquare k κ c i J M y hy σ Fₛ hFₛ tₛ
  let dₛ := FullOuterEquiv.schemeIsoGroupEquiv y y Fₛ (pullbackFiberIso Fₛ.hom y ≪≫ tₛ)
  have hClosedAction (v : π₁ᵉᵗ(y)) : dₛ v = tₛ.conjAut (fundamentalGroupHom Fₛ.hom y v) := by
    change FullOuterEquiv.schemeIsoGroupEquiv y y Fₛ (pullbackFiberIso Fₛ.hom y ≪≫ tₛ) v = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  obtain ⟨e, he, hConj⟩ := exists_geometricConjugation_of_arithmeticKernel π d q g hd dₛ z
    (fun v => (congrArg g (hClosedAction v)).trans (hZ v)) sigma
  have hAction (v : π₁ᵉᵗ(y)) : e (q v) = q (tₛ.conjAut (fundamentalGroupHom Fₛ.hom y v)) :=
    (he v).symm.trans (congrArg q (hClosedAction v))
  have hRelativeLift : relativeLift.comp closedMap = MixedAbelianProSigma.map sigma q := by
    apply DFunLike.ext
    intro v
    change MixedAbelianProSigma.map sigma q (closedComparison.symm (closedMap v)) =
      MixedAbelianProSigma.map sigma q v
    have hComparison : closedComparison v = closedMap v :=
      ContinuousMulEquiv.ofBijectiveCompactToT2_apply
        closedMap.toMonoidHom closedMap.continuous hClosed v
    rw [← hComparison, closedComparison.symm_apply_apply]
  let u := relativeLift.comp (MixedAbelianProSigma.mk sigma)
  have hRelative := relativeMixedLift_equivariant_of_surjective_mixed_fibre
    b Fₛ F₀ hs y tₛ sigma q e hAction relativeLift hClosed.surjective hRelativeLift
  have hSp (v : π₁ᵉᵗ(x)) :
      sp (MixedAbelianProSigma.mk sigma v) = u (t.conjAut (fundamentalGroupHom a x v)) :=
    congrArg relativeLift (MixedAbelianProSigma.map_apply_mk sigma α v)
  obtain ⟨w, hw⟩ := genericMixedSpecialization_equivariant_up_to_inner
    a b Fη Fₛ F₀ hη hs x y t tη tₛ sigma e u hRelative sp hSp
  let E := (MixedAbelianProSigma.congr sigma d).trans (arithmeticGeometricKernelEquiv sigma π)
  let z₀ := arithmeticMk sigma π.ker z
  let p := arithmeticProjection sigma π
  obtain ⟨z', hz', hIntertwines⟩ := exists_arithmeticLift_of_specialized_conjugation
    p.toMonoidHom E.toMulEquiv sp.toMonoidHom (MixedAbelianProSigma.congr sigma dη).toMulEquiv
    (MixedAbelianProSigma.congr sigma e).toMulEquiv z₀ w hConj hw
  exact ⟨⟨d, hd, z', hz'.trans hz, hIntertwines⟩⟩

end AnabelianGeometry.WeightFiltration
