/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AuxiliarySectionModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.EmptyModelPrimeValuation

/-! # A prime-residue place with complete lifting for unmarked proper curves -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- Above a prescribed finite Galois extension, two proper hyperbolic
curves admit a common odd prime-residue valuation of good reduction
at which every special-fibre isomorphism lifts, with the prescribed
comparison modulus remaining invertible. -/
theorem exists_primeValuation_from_emptyBoundary
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    (E : FiniteGaloisIntermediateField k K)
    {C D X Y : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i] :
    let b := Spec.algebraMap k K
    let M₁ := (Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))ᶜ
    let M₂ := (Set.range (coefficientModelMap b d i ≫ (pullbackSymmetry b d).hom))ᶜ
    IsEmpty M₁ → IsEmpty M₂ →
    2 ≤ SmoothProperCurve.geometricGenus k c → 2 ≤ SmoothProperCurve.geometricGenus k d →
    ∀ (ℓ N : ℕ) (_hN : 0 < N) (_hℓN : ℓ ∣ N),
      ∃ (F : FiniteGaloisIntermediateField k K) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ) (_hp : p.Prime) (v : Valuation L (WithZero (Multiplicative ℤ))),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ¬ p ∣ N ∧ ℓ ≠ p ∧ p ≠ 2 ∧
        let A := v.valuationSubring
        let s := Spec.map (CommRingCat.ofHom (residue A))
        ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M₁)
          (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) M₂),
        MarkedResidueOpenIsomorphismsLift s left.base right.base
          left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
  intro b M₁ M₂ hM₁ hM₂ hC hD ℓ N hN hℓN
  have : IsIso j := isIso_of_empty_coefficient_boundary (K := K) c j hM₁
  have : IsIso i := isIso_of_empty_coefficient_boundary (K := K) d i hM₂
  obtain ⟨J, T, hEJ, hT, hfrac, U, V, f, g, u, v, m, hpf, hpg, hsf, hsg, hcf, hcg,
    hu, hv, hm⟩ := exists_auxiliary_section_models k K E c d
  let bad := insert 2 N.primeFactors
  obtain ⟨F, hJF, p, hp, hpBad, w, hw, he, hpair⟩ :=
    exists_primeValuation_of_empty_models k K J T hT c d j i M₁ M₂ f g hu hv m hm hC hD bad
  have hpN : ¬ p ∣ N :=
    fun h => hpBad (Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp, h, hN.ne'⟩))
  have hℓp : ℓ ≠ p := fun h => hpN (h ▸ hℓN)
  have hp₂ : p ≠ 2 := fun h => hpBad (Finset.mem_insert.mpr (Or.inl h))
  exact ⟨F, hEJ.trans hJF, p, hp, w, hw, he, hpN, hℓp, hp₂, hpair⟩

end AnabelianGeometry.WeightFiltration
