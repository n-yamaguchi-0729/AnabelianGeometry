/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedPlaceScalarSetup
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianFixedCompletedCoefficientActions
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMarkedOpenMixedSpecialization

/-! # The finite mixed specialization criterion over a henselian DVR -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open IsLocalRing ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- For a punctured smooth proper marked pair over a henselian discrete
valuation ring with perfect residue field, the mixed specialization on the
original geometric fibres is surjective and satisfies the finite criterion. -/
theorem exists_henselianOriginalMarkedOpenMixedSpecialization
    {F K Γ : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
    (w : Valuation K Γ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [PerfectField (ResidueField v.valuationSubring)]
    {C : Scheme} (c : C ⟶ Spec (.of v.valuationSubring)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
    (r : ℕ) [CharP (ResidueField v.valuationSubring) r]
    (sigma : Set ℕ) (hr : r = 0 ∨ r ∉ sigma) :
    let A := v.valuationSubring
    let k := ResidueField A
    letI : Algebra A K := ((algebraMap F K).comp A.subtype).toAlgebra
    let f := I.supportComplement.ι ≫ c
    let η := Spec.algebraMap A K
    let s := Spec.map (CommRingCat.ofHom (residue A))
    let X := Limits.pullback η f
    let cₛ := Limits.pullback.fst s c
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (_ : IsAlgClosure k κ)
      (_ : IsSepClosure k κ),
      let β := Spec.algebraMap k κ
      let Z := Limits.pullback cₛ β
      let d := Limits.pullback.snd cₛ β
      let Y := Limits.pullback β (iₛ ≫ cₛ)
      let j := coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom
      ∃ (_ : IsIntegral Z) (_ : IsIntegral Y) (_ : IsOpenImmersion j)
        (Ω Λ : Type) (_ : Field Ω) (_ : IsSepClosed Ω)
        (_ : Field Λ) (_ : IsSepClosed Λ)
        (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
        (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
          MixedAbelianProSigma.Quotient (G := π₁ᵗ(d, j, y)) sigma),
        Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp := by
  intro A k f η s X cₛ iₛ
  let : Algebra A K := ((algebraMap F K).comp A.subtype).toAlgebra
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨E, hE, FC, i, hi, b, _, hb, _, hκ, hSepκ, L, hL, hEL, hCl, g, _, hg, _, _⟩ :=
    exists_henselianFixedCompletedCoefficientActions v w
  let : Field E := hE
  let : CharZero E := charZero_of_injective_ringHom b.injective
  let R := FC.valuation.valuationSubring
  let κ := ResidueField R
  let : IsLocalHom i := hi
  let : IsDiscreteValuationRing R := FC.valuationSubring_isDiscreteValuationRing
  let : HenselianLocalRing R := completedPlace_valuationSubring_henselianLocalRing FC
  let : HenselianRing R (maximalIdeal R) := FC.henselianRing
  let : IsAdicComplete (maximalIdeal R) R := FC.isAdicComplete
  let : Algebra k κ := (ResidueField.map i).toAlgebra
  let : IsAlgClosed κ := hκ
  let : IsSepClosure k κ := hSepκ
  let : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  let : Field L := hL
  let : Algebra E L := hEL
  let : IsAlgClosure E L := hCl
  let : IsAlgClosed L := hCl.isAlgClosed
  let : Algebra K L := g.toAlgebra
  let : Algebra R L := ((algebraMap E L).comp R.subtype).toAlgebra
  let : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq' rfl
  have hGeneric : (algebraMap R L).comp i = (algebraMap K L).comp (algebraMap A K) := by
    calc
      (algebraMap R L).comp i = (algebraMap E L).comp (R.subtype.comp i) := rfl
      _ = (algebraMap E L).comp (b.comp A.subtype) := congrArg (fun a => (algebraMap E L).comp a) hb
      _ = ((algebraMap E L).comp b).comp A.subtype := rfl
      _ = (g.comp (algebraMap F K)).comp A.subtype := congrArg (fun a => a.comp A.subtype) hg
      _ = (algebraMap K L).comp (algebraMap A K) := rfl
  exact ⟨κ, inferInstance, inferInstance, inferInstance, inferInstance,
    exists_originalMarkedOpenMixedSpecialization_of_completedCoefficients
      R i hGeneric rfl c I r sigma hr⟩

end AnabelianGeometry.WeightFiltration
