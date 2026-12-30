/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldPrimeResidueModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.CommonFiniteGaloisBoundary
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions

/-! # Common split marked models over finitely generated fields of characteristic zero -/

public section

noncomputable section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The pullback symmetry preserves the literal complement of the open immersion. -/
def literalGeometricBoundarySymmetryEquiv
    {S T C X : Scheme} (b : T ⟶ S) (c : C ⟶ S) (j : X ⟶ C) :
    ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme)) ≃
      ((Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))ᶜ :
        Set ↥(pullback c b : Scheme)) := by
  let a := coefficientModelMap b c j
  let I := pullbackSymmetry b c
  let a' := a ≫ I.hom
  refine I.hom.homeomorph.toEquiv.subtypeEquiv (fun z => not_congr ?_)
  change z ∈ Set.range a ↔ I.hom z ∈ Set.range a'
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, congrArg I.hom hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, I.hom.homeomorph.injective hu⟩

section CharacteristicZero

variable (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K] [Algebra k K] {C D : Scheme}
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
  [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyConnected c] [GeometricallyConnected d]

/-- Literal split sections over the selected finite extension admit proper models over one
common coefficient ring in which the comparison modulus is a unit. -/
theorem exists_common_coefficient_ring_of_split_sections
    (E : FiniteGaloisIntermediateField k K) {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] :
    let a := Spec.algebraMap k E
    let Cₑ := pullback c a
    let Dₑ := pullback d a
    let cₑ := pullback.snd c a
    let dₑ := pullback.snd d a
    ∀ (s : ι₁ → (Spec (.of E) ⟶ Cₑ)) (t : ι₂ → (Spec (.of E) ⟶ Dₑ))
      (hs : ∀ u, s u ≫ cₑ = 𝟙 _) (ht : ∀ v, t v ≫ dₑ = 𝟙 _),
    Function.Injective (fun u => s u (IsLocalRing.closedPoint E)) →
    Function.Injective (fun v => t v (IsLocalRing.closedPoint E)) →
    ∀ n : ℕ, n ≠ 0 → ∃ R : Subalgebra ℤ E,
      R.FG ∧ IsFractionRing R E ∧ IsUnit (n : R) ∧
      HasSplitMarkedProperCurveModel (L := E) (R := R) cₑ s hs ∧
      HasSplitMarkedProperCurveModel (L := E) (R := R) dₑ t ht := by
  intro a Cₑ Dₑ cₑ dₑ s t hs ht hsinj htinj n hn
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Field.FG E := FieldTheory.fg_of_finiteDimensional k E inferInstance
  have : IsProper cₑ := inferInstanceAs (IsProper (pullback.snd c a))
  have : IsProper dₑ := inferInstanceAs (IsProper (pullback.snd d a))
  have : SmoothOfRelativeDimension 1 cₑ :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c a))
  have : SmoothOfRelativeDimension 1 dₑ :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd d a))
  have : GeometricallyConnected cₑ := inferInstanceAs (GeometricallyConnected (pullback.snd c a))
  have : GeometricallyConnected dₑ := inferInstanceAs (GeometricallyConnected (pullback.snd d a))
  have hpoint : IsLocalRing.closedPoint E = (⊥ : PrimeSpectrum E) := Subsingleton.elim _ _
  exact exists_common_splitMarkedCurveModels_coefficients E cₑ dₑ s t hs ht
    (by simpa only [hpoint] using hsinj) (by simpa only [hpoint] using htinj) n hn

end CharacteristicZero

end AnabelianGeometry.ArithmeticIsomorphisms
