/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGaloisSplitGeometricBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.FiniteComparisonField

/-! # A common finite field for the split boundaries and comparison modulus -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- One finite Galois field splits the boundary of both original curves and
trivializes both geometric abelian actions modulo the chosen power. -/
theorem exists_common_finiteGalois_splitBoundary_and_trivial_modPower
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    [IsAlgClosed K] [IsGalois k K]
    {C D X Y : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ] :
    let b := Spec.algebraMap k K
    let f := j ≫ c
    let g := i ≫ d
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [ConnectedSpace U] [ConnectedSpace V]
      (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V) (n : ℕ),
    let A₁ := TopologicalAbelianization (Aut (fiber x))
    let A₂ := TopologicalAbelianization (Aut (fiber y))
    let P₁ := (powMonoidHom (α := A₁) n).range
    let P₂ := (powMonoidHom (α := A₂) n).range
    ∀ [Finite (A₁ ⧸ P₁)] [Finite (A₂ ⧸ P₂)],
    let B₁ := (Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))ᶜ
    let B₂ := (Set.range (coefficientModelMap b d i ≫ (pullbackSymmetry b d).hom))ᶜ
    Finite B₁ ∧ Finite B₂ ∧ ∃ E : FiniteGaloisIntermediateField k K,
      let a := Spec.algebraMap k E
      let Cₑ := pullback c a
      let Dₑ := pullback d a
      let cₑ := pullback.snd c a
      let dₑ := pullback.snd d a
      let jₑ := coefficientModelMap a c j ≫ (pullbackSymmetry a c).hom
      let iₑ := coefficientModelMap a d i ≫ (pullbackSymmetry a d).hom
      ∃ (s : B₁ → (Spec (.of E) ⟶ Cₑ)) (t : B₂ → (Spec (.of E) ⟶ Dₑ)),
        (∀ u, s u ≫ cₑ = 𝟙 _) ∧ (∀ v, t v ≫ dₑ = 𝟙 _) ∧
        Function.Injective (fun u => s u (IsLocalRing.closedPoint E)) ∧
        Function.Injective (fun v => t v (IsLocalRing.closedPoint E)) ∧
        (Set.range jₑ)ᶜ = ⋃ u, Set.range (s u) ∧
        (Set.range iₑ)ᶜ = ⋃ v, Set.range (t v) ∧
        ∀ σ : K ≃ₐ[E.toIntermediateField] K,
          (∀ u : A₁, QuotientGroup.mk' P₁
            (geometricAbelianGaloisAction k K X f x (σ.restrictScalars k) u) =
              QuotientGroup.mk' P₁ u) ∧
          (∀ v : A₂, QuotientGroup.mk' P₂
            (geometricAbelianGaloisAction k K Y g y (σ.restrictScalars k) v) =
              QuotientGroup.mk' P₂ v) := by
  intro b f g U V hU hV x y n A₁ A₂ P₁ P₂ hFin₁ hFin₂ B₁ B₂
  obtain ⟨hB₁, E₁, hE₁⟩ := exists_finiteGalois_split_geometricOpenBoundary_above k K c j
  obtain ⟨hB₂, E₂, hE₂⟩ := exists_finiteGalois_split_geometricOpenBoundary_above k K d i
  let E₀ := E₁ ⊔ E₂
  obtain ⟨E, hE, hAction⟩ :=
    exists_finiteGaloisField_above_trivial_geometricAbelianActions_modPower k K f g x y n E₀
  obtain ⟨s, hs, hsInj, hsRange⟩ := hE₁ E (le_sup_left.trans hE)
  obtain ⟨t, ht, htInj, htRange⟩ := hE₂ E (le_sup_right.trans hE)
  exact ⟨hB₁, hB₂, E, s, t, hs, ht, hsInj, htInj, hsRange, htRange, hAction⟩

end AnabelianGeometry.WeightFiltration
