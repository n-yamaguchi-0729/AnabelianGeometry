/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedPlaceScalarSetup
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedOriginalCoefficientActions
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedGenericSquareFields
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedValuationScalarTowers


/-! # Scalar towers and inertia on the original geometric coefficient field -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open ValuationTheory ValuationTheory.DiscreteValuationField IsLocalRing NumberField IsDedekindDomain
open ClassFieldTower.Martinet.Shafarevich
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

/-- The same completed place supplies the original coefficient embedding and the
compatible actions of Frobenius and inertia, including the completed valuation
and its residue tower. -/
theorem exists_completedOriginalPlaceScalars
    {k F K : Type} [Field k] [Field F] [NumberField F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsSepClosure k K] [IsAlgClosed K] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) [Fact p.Prime]
    (hOver : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hDegree : v.asIdeal.inertiaDeg ℤ = 1) :
    let A := (v.valuation F).valuationSubring
    let kₛ := decompositionResidueField F (finitePlaceAbsoluteValuationSubring F v)
    let e := finitePlaceBaseResidueEquivDecompositionResidue F v
    let Iabs := finitePlaceAbsoluteInertiaSubgroup F v
    ∃ (_ : Fintype kₛ) (_ : CharP kₛ p) (E : Type) (_ : Field E)
      (FC : CompleteDVF.{0, 0} E) (i : A →+* FC.valuationSubring)
      (_ : IsLocalHom i) (_ : Algebra F E)
      (t : FC.valuationSubring ≃+* FC.valuationSubring) (τ : E ≃+* E),
      let R := FC.valuation.valuationSubring
      let κ := ResidueField R
      ∃ (_ : CharZero E) (_ : Algebra kₛ κ) (_ : IsAlgClosed κ)
        (_ : CharP κ p) (_ : IsSepClosure kₛ κ) (_ : IsAlgClosure kₛ κ),
        (algebraMap kₛ κ).comp e.toRingHom = ResidueField.map i ∧
        (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ).toRingEquiv =
          ResidueField.mapEquiv t ∧
        t.toRingHom.comp i = i ∧
        τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom ∧
        ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : IsAlgClosure E L)
          (_ : IsSepClosure E L) (_ : Algebra R L) (_ : IsScalarTower R E L)
          (_ : Algebra K L) (α : L ≃+* L) (σF : Gal(K/F))
          (μO : Iabs →* Gal(K/k)) (μL : Iabs ≃* Gal(L/E)),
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
  intro A kₛ e Iabs
  obtain ⟨hFinite, hChar, σ, E, hE, FC, i, hLocal, hFE, t, τ,
    hCharE, hkκ, hClosedκ, hCharκ, hSepκ, hAlgκ, hRes, hFrob, _, hFixA, hτ, hCompA,
    L, hL, hEL, hAlgL, hSepL, hFL, hRAlgebra, hTower, α, hGeneric, hα, hσ, inertia, hInertia⟩ :=
    exists_originalDegreeOnePlace_completedScalarTowers F v p hOver hDegree
  let : Fintype kₛ := hFinite
  let : CharP kₛ p := hChar
  let : Field E := hE
  let R := FC.valuation.valuationSubring
  let κ := IsLocalRing.ResidueField R
  let : IsLocalHom i := hLocal
  let : Algebra F E := hFE
  let : CharZero E := hCharE
  let : Algebra kₛ κ := hkκ
  let : IsAlgClosed κ := hClosedκ
  let : CharP κ p := hCharκ
  let : IsSepClosure kₛ κ := hSepκ
  let : IsAlgClosure kₛ κ := hAlgκ
  let : Field L := hL
  let : Algebra E L := hEL
  let : IsAlgClosure E L := hAlgL
  let : IsSepClosure E L := hSepL
  let : IsAlgClosed L := hAlgL.isAlgClosed
  let : Algebra (AlgebraicClosure F) L := hFL
  let : Algebra R L := hRAlgebra
  let : IsScalarTower R E L := hTower
  let : HenselianRing R (IsLocalRing.maximalIdeal R) := FC.henselianRing
  have hRI : (algebraMap R L : R →+* L) = (algebraMap E L).comp R.subtype :=
    IsScalarTower.algebraMap_eq R E L
  obtain ⟨Vη, hRVη, hRVηL, hVηLocal, hVηResidue, hRVηResidue, hκVηResidue,
    hRκVηResidue, hValuationInertia⟩ :=
    exists_extensionValuation_with_scalarTowers (L := L) FC.valuation hRI
  let μA : Iabs →* Gal(AlgebraicClosure F/F) :=
    (finitePlaceAbsoluteDecompositionGroup F v).subtype.comp Iabs.subtype
  let μL : Iabs →* Gal(L/E) := inertia.toMonoidHom
  let : IsAlgClosure F K := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  let eFK := IsAlgClosure.equiv F K (AlgebraicClosure F)
  let : Algebra K L := ((algebraMap (AlgebraicClosure F) L).comp eFK.toRingHom).toAlgebra
  let jGal : Gal(AlgebraicClosure F/F) →* Gal(K/F) := (AlgEquiv.autCongr eFK.symm).toMonoidHom
  let σF := jGal σ.val
  let μO : Iabs →* Gal(K/k) := (AlgEquiv.restrictScalarsHom k : Gal(K/F) →* Gal(K/k)).comp
    (jGal.comp μA)
  have hField := completedDVR_coefficientFieldMap_eq_of_originalGenericSquare i hCompA hGeneric
  have hCoefficient := completedCoefficientActions_of_commonAlgebraicClosure (k := k) (K := K)
    (algebraMap F E) (algebraMap (AlgebraicClosure F) L) hField α σ.val hσ μA μL hInertia
  have hFieldK : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K) := hCoefficient.1
  have hσF : α.toRingHom.comp (algebraMap K L) =
      (algebraMap K L).comp σF.toRingHom := hCoefficient.2.1
  have hInertiaO a z : μL a (algebraMap K L z) = algebraMap K L (μO a z) := hCoefficient.2.2 a z
  have hGenericK := completedDVR_originalGenericCoefficientSquare i hCompA hFieldK
  let : Algebra R Vη := hRVη
  let : IsScalarTower R Vη L := hRVηL
  let : IsLocalHom (algebraMap R Vη) := hVηLocal
  let : Algebra R (IsLocalRing.ResidueField Vη) := hVηResidue
  let : IsScalarTower R Vη (IsLocalRing.ResidueField Vη) := hRVηResidue
  let : Algebra κ (IsLocalRing.ResidueField Vη) := hκVηResidue
  let : IsScalarTower R κ (IsLocalRing.ResidueField Vη) := hRκVηResidue
  have hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E := by
    change Spec.map (CommRingCat.ofHom (algebraMap R L)) =
      Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R E))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  refine ⟨hFinite, hChar, E, hE, FC, i, hLocal, hFE, t, τ, hCharE, hkκ, hClosedκ,
    hCharκ, hSepκ, hAlgκ, hRes, hFrob, hFixA, hτ, L, hL, hEL, hAlgL, hSepL,
    hRAlgebra, hTower, inferInstance, α, σF, μO, inertia, hFieldK, hα, hσF,
    hInertiaO, hGenericK, hRL, Vη, hRVη, hRVηL, hVηLocal, hVηResidue, hRVηResidue,
    hκVηResidue, hRκVηResidue, hValuationInertia⟩

end AnabelianGeometry.WeightFiltration
