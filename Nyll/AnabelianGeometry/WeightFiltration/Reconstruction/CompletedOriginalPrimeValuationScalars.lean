/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedValuationScalarTowers

/-! # Scalar towers at the actual prime-residue valuation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open ValuationTheory ValuationTheory.DiscreteValuationField IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

/-- The same completed place supplies the original coefficient embedding and the
compatible actions of Frobenius and inertia, including the completed valuation
and its residue tower. -/
theorem exists_completedOriginalPrimeValuationScalars
    {k F K : Type} [Field k] [Field F] [CharZero F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsSepClosure k K] [IsAlgClosed K]
    (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
    (p : ℕ) [Fact p.Prime] (e : ResidueField v.valuationSubring ≃+* ZMod p) :
    let A := v.valuationSubring
    let kₛ := ResidueField A
    ∃ (_ : Fintype kₛ) (_ : CharP kₛ p) (V₀ : ValuationSubring K)
      (E : Type) (_ : Field E)
      (FC : CompleteDVF.{0, 0} E) (i : A →+* FC.valuationSubring)
      (_ : IsLocalHom i) (_ : Algebra F E)
      (t : FC.valuationSubring ≃+* FC.valuationSubring) (τ : E ≃+* E),
      let R := FC.valuation.valuationSubring
      let κ := ResidueField R
      ∃ (_ : CharZero E) (_ : Algebra kₛ κ) (_ : IsAlgClosed κ)
        (_ : CharP κ p) (_ : IsSepClosure kₛ κ) (_ : IsAlgClosure kₛ κ),
        algebraMap kₛ κ = ResidueField.map i ∧
        (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ).toRingEquiv =
          ResidueField.mapEquiv t ∧
        t.toRingHom.comp i = i ∧
        τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom ∧
        ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : IsAlgClosure E L)
          (_ : IsSepClosure E L) (_ : Algebra R L) (_ : IsScalarTower R E L)
          (_ : Algebra K L) (α : L ≃+* L) (σF : Gal(K/F))
          (μO : (V₀.inertiaSubgroup F) →* Gal(K/k)) (μL : (V₀.inertiaSubgroup F) ≃* Gal(L/E)),
          (algebraMap E L).comp (algebraMap F E) =
            (algebraMap K L).comp (algebraMap F K) ∧
          α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom ∧
          α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σF.toRingHom ∧
          (∀ a z, μL a (algebraMap K L z) = algebraMap K L (μO a z)) ∧
          Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
            Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F ∧
          Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E ∧
          ∃ (V : ValuationSubring L) (_ : Algebra R V) (_ : IsScalarTower R V L)
            (_ : IsLocalHom (algebraMap R V)) (_ : Algebra R (ResidueField V))
            (_ : IsScalarTower R V (ResidueField V)) (_ : Algebra κ (ResidueField V)),
            IsScalarTower R κ (ResidueField V) ∧
            Function.Surjective ((V.decompositionSubgroup E).subtype.comp
              (V.inertiaSubgroup E).subtype) := by
  intro A kₛ
  let _ : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := k) F
  obtain ⟨hFinite, hChar, V₀, σ, E, hE, FC, i, hi, b, t, τ, hb, ht, hτ,
    hk, hClosed, hAlgκ, hSepκ, hRes, hFrob, L, hL, hEL, hAlgL,
    g, α, hBase, hα, hσ, inertia, hInertia⟩ :=
    exists_primeValuation_completedFrobeniusComparison (K := K) v p e
  let _ : Fintype kₛ := hFinite
  let _ : CharP kₛ p := hChar
  let _ : Field E := hE
  let R := FC.valuation.valuationSubring
  let κ := ResidueField R
  let _ : IsLocalHom i := hi
  let _ : Algebra F E := b.toAlgebra
  let _ : CharZero E := charZero_of_injective_ringHom b.injective
  let _ : Algebra kₛ κ := hk
  let _ : IsAlgClosed κ := hClosed
  let _ : Algebra.IsAlgebraic kₛ κ := hAlgκ
  let _ : IsSepClosure kₛ κ := hSepκ
  let _ : IsAlgClosure kₛ κ := ⟨hClosed, hAlgκ⟩
  let _ : CharP κ p :=
    charP_of_injective_ringHom (f := algebraMap kₛ κ) (algebraMap kₛ κ).injective p
  let _ : Field L := hL
  let _ : Algebra E L := hEL
  let _ : IsAlgClosure E L := hAlgL
  let _ : IsAlgClosed L := hAlgL.isAlgClosed
  let _ : IsSepClosure E L := ⟨inferInstance, inferInstance⟩
  let _ : Algebra K L := g.toAlgebra
  let _ : Algebra R L := ((algebraMap E L).comp R.subtype).toAlgebra
  let _ : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : HenselianRing R (IsLocalRing.maximalIdeal R) := FC.henselianRing
  let _ : IsGalois E L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨V, hRV, hRVL, hLocal, hRκV, hTowerV, hκV, hTowerκ, hSurj⟩ :=
    exists_extensionValuation_with_scalarTowers (L := L) FC.valuation rfl
  let μF := (V₀.decompositionSubgroup F).subtype.comp (V₀.inertiaSubgroup F).subtype
  let μO := (AlgEquiv.restrictScalarsHom k : Gal(K/F) →* Gal(K/k)).comp μF
  have hGeneric := completedDVR_originalGenericCoefficientSquare i hb hBase
  have hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  exact ⟨hFinite, hChar, V₀, E, hE, FC, i, hi, inferInstance, t, τ, inferInstance,
    hk, hClosed, inferInstance, hSepκ, inferInstance, hRes, hFrob, ht, hτ,
    L, hL, hEL, hAlgL, inferInstance, inferInstance, inferInstance, inferInstance,
    α, σ.val, μO, inertia, hBase, hα, hσ, hInertia, hGeneric, hRL,
    V, hRV, hRVL, hLocal, hRκV, hTowerV, hκV, hTowerκ, hSurj⟩

end AnabelianGeometry.WeightFiltration
