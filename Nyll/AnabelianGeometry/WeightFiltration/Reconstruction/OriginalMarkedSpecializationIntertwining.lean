/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ArithmeticSpecializationStep
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedFrobeniusPointedAction

/-! # The two arithmetic labels on the original and completed mixed fibres -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- Express compatible arithmetic actions in fixed geometric kernel
coordinates and transport the specialization map back to the kernels. -/
theorem intertwinesSpecializationLifts_of_kernelCoordinates
    {P Q U V Γ Γₛ Δ : Type*} [Group P] [Group Q] [Group U] [Group V]
    [Group Γ] [Group Γₛ] [Group Δ]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace U] [TopologicalSpace V]
    (p : P →* Γ) (q : Q →* Γₛ) (E : U ≃ₜ* p.ker) (F : V ≃ₜ* q.ker)
    (s : U →ₜ* V) (genericLabel : Δ →* Γ) (residueLabel : Δ →* Γₛ)
    (h : ∀ δ : Δ, ∃ (d : U → U) (a : P) (b : Q),
      p a = genericLabel δ ∧ q b = residueLabel δ ∧
      (∀ x, E (d x) = MulAut.conjNormal a (E x)) ∧
      ∀ x, F (s (d x)) = MulAut.conjNormal b (F (s x))) :
    let s₀ := (ContinuousMonoidHom.toContinuousMonoidHom F).comp
      (s.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm))
    IntertwinesSpecializationLifts p q s₀ genericLabel residueLabel := by
  intro s₀ δ
  obtain ⟨d, a, b, ha, hb, hA, hB⟩ := h δ
  refine ⟨a, b, ha, hb, ?_⟩
  intro x
  obtain ⟨u, rfl⟩ := E.surjective x
  rw [← hA u]
  change F (s (E.symm (E (d u)))) = MulAut.conjNormal b (F (s (E.symm (E u))))
  rw [E.symm_apply_apply, E.symm_apply_apply]
  exact hB u

/-- For each decomposition element, the actual completed coefficient square
and the native residue lift give the corresponding two original arithmetic
lifts for a single geometric specialization map. -/
theorem intertwinesSpecializationLifts_of_completedMarkedCoefficientActions
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (marking : TameGenericMarking k K f) (sigma : Set ℕ)
    {W : Scheme} [ConnectedSpace W] {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (w : Spec (.of Λ) ⟶ W)
    {G H P : Type 1} {Γ Δ : Type*} [Group Γ] [TopologicalSpace Γ] [Group Δ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    (πₛ : P →ₜ* Γ) [CompactSpace πₛ.ker]
    (q : H →ₜ* G) (g : H →ₜ* P) (hq : Function.Surjective q)
    (eₛ : G ≃ₜ* πₛ.ker) (heₛ : ∀ v, (eₛ (q v) : P) = g v)
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(w)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (genericLabel : Δ →* Gal(K/k)) (residueLabel : Δ →* Γ) :
    let V := pullback (Spec.algebraMap k K) f
    let Ω := SeparableClosure X.functionField
    let _ : Algebra V.functionField Ω := marking.fieldAlgebra
    let x := V.genericExtensionMorphism Ω
    ∀ (P₀ : W ⟶ V)
      (M : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(w)) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma),
    (∀ (a : W ⟶ W) (b : V ⟶ V), a ≫ P₀ = P₀ ≫ b →
      ∀ (r : fiber (w ≫ a) ≅ fiber w) (t : fiber (x ≫ b) ≅ fiber x),
      let A := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut r)).comp
        (fundamentalGroupHom a w)
      let B := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
        (fundamentalGroupHom b x)
      ∃ z, ∀ v, M (MixedAbelianProSigma.map sigma A v) =
        z * MixedAbelianProSigma.map sigma B (M v) * z⁻¹) →
    (∀ δ : Δ, ∃ (F : W ≅ W) (r : fiber (w ≫ F.hom) ≅ fiber w),
      F.hom ≫ P₀ = P₀ ≫ (coefficientBaseChangeIso k K f (genericLabel δ)⁻¹).hom ∧
      let d := FullOuterEquiv.schemeIsoGroupEquiv w w F (pullbackFiberIso F.hom w ≪≫ r)
      Nonempty (ClosedMixedFibreArithmeticLift sigma πₛ q g sp d (residueLabel δ))) →
    let π := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (Spec.algebraMap k K) f)
    let E := geometricMixedArithmeticKernelEquiv k K f x sigma
    let Eₛ := (MixedAbelianProSigma.congr sigma eₛ).trans (arithmeticGeometricKernelEquiv sigma πₛ)
    let s := (ContinuousMonoidHom.toContinuousMonoidHom Eₛ).comp
      (sp.comp ((ContinuousMonoidHom.toContinuousMonoidHom M.symm).comp
        (ContinuousMonoidHom.toContinuousMonoidHom E.symm)))
    IntertwinesSpecializationLifts (arithmeticProjection sigma π).toMonoidHom
      (arithmeticProjection sigma πₛ).toMonoidHom s genericLabel residueLabel := by
  intro V Ω hAlg x P₀ M hAction hFamily π E Eₛ s
  let S := sp.comp (ContinuousMonoidHom.toContinuousMonoidHom M.symm)
  refine intertwinesSpecializationLifts_of_kernelCoordinates
    (arithmeticProjection sigma π).toMonoidHom (arithmeticProjection sigma πₛ).toMonoidHom
    E Eₛ S genericLabel residueLabel ?_
  intro δ
  let σ := (genericLabel δ)⁻¹
  obtain ⟨F, r, hSquare, ⟨native⟩⟩ := hFamily δ
  have hMatch (t : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x) :=
    hAction F.hom (coefficientBaseChangeIso k K f σ).hom hSquare r t
  obtain ⟨t, _, hGeneric, hResidue⟩ :=
    exists_paired_originalFrobeniusLifts k K f marking σ sigma w F r πₛ q g sp
      (residueLabel δ) M native hMatch
  obtain ⟨a, ha, hA⟩ := hGeneric
  obtain ⟨b, hb, hB⟩ := hResidue
  have he : native.geometricEquiv = eₛ := by
    apply ContinuousMulEquiv.ext
    intro u
    obtain ⟨v, rfl⟩ := hq u
    exact Subtype.ext ((native.geometricEquiv_apply v).trans (heₛ v).symm)
  let B := coefficientBaseChangeIso k K f σ
  let D := FullOuterEquiv.schemeIsoGroupEquiv x x B (pullbackFiberIso B.hom x ≪≫ t)
  refine ⟨MixedAbelianProSigma.congr sigma D, a, b, ha.trans (inv_inv (genericLabel δ)),
    hb, hA, fun v => ?_⟩
  have hBv := hB v
  change ((MixedAbelianProSigma.congr sigma native.geometricEquiv).trans
      (arithmeticGeometricKernelEquiv sigma πₛ))
      (sp (M.symm (MixedAbelianProSigma.congr sigma D v))) =
    MulAut.conjNormal b (((MixedAbelianProSigma.congr sigma native.geometricEquiv).trans
      (arithmeticGeometricKernelEquiv sigma πₛ)) (sp (M.symm v))) at hBv
  rw [he] at hBv
  exact hBv

end AnabelianGeometry.WeightFiltration
