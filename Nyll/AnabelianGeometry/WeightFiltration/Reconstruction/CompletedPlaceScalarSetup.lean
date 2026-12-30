/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedValuationScalarTowers
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldPrimeResidueModel

/-! # Complete valuation and residue scalar towers at a chosen place -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open ValuationTheory ValuationTheory.DiscreteValuationField IsLocalRing NumberField IsDedekindDomain
open ClassFieldTower.Martinet.Shafarevich
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

/-- The local henselian structure used for marked specialization is the
one on the same complete valuation ring. -/
theorem completedPlace_valuationSubring_henselianLocalRing
    {E : Type} [Field E] (C : CompleteDVF.{0, 0} E) :
    HenselianLocalRing C.valuationSubring := by
  let R := C.valuation.valuationSubring
  let _ : HenselianRing R (maximalIdeal R) := C.henselianRing
  refine { is_henselian := ?_ }
  intro f hf a ha hu
  exact HenselianRing.is_henselian f hf a ha (hu.map (Ideal.Quotient.mk (maximalIdeal R)))

/-- The prime from the original residue field lies in the maximal ideal of
the same completed valuation ring. -/
theorem completedPlace_prime_mem_maximalIdeal
    {E : Type} [Field E] (C : CompleteDVF.{0, 0} E) (p : ℕ)
    [CharP C.residueField p] :
    (p : C.valuationSubring) ∈ C.maximalIdeal := by
  apply (C.residue_eq_zero_iff (p : C.valuationSubring)).mp
  rw [map_natCast]
  exact CharP.cast_eq_zero C.residueField p

/-- At the exact selected degree-one place, the completion, its original
coefficient embedding and the completed algebraic closure give one scalar
tower with the original geometric generic fibre. The residue and inertia
actions are those of the same chosen Frobenius comparison. -/
theorem exists_originalDegreeOnePlace_completedScalarTowers
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) [Fact p.Prime]
    (hover : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hdegree : v.asIdeal.inertiaDeg ℤ = 1) :
    let A := (v.valuation F).valuationSubring
    let V := finitePlaceAbsoluteValuationSubring F v
    let k := decompositionResidueField F V
    let e := finitePlaceBaseResidueEquivDecompositionResidue F v
    ∃ (_ : Fintype k) (_ : CharP k p) (σ : finitePlaceAbsoluteDecompositionGroup F v)
      (E : Type) (_ : Field E) (C : CompleteDVF.{0, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (_ : Algebra F E)
      (t : C.valuationSubring ≃+* C.valuationSubring) (τ : E ≃+* E),
      let R := C.valuation.valuationSubring
      let κ := ResidueField R
      ∃ (_ : CharZero E) (_ : Algebra k κ) (_ : IsAlgClosed κ)
        (_ : CharP κ p) (_ : IsSepClosure k κ) (_ : IsAlgClosure k κ),
        (algebraMap k κ).comp e.toRingHom = ResidueField.map i ∧
        (FiniteField.frobeniusAlgEquivOfAlgebraic k κ).toRingEquiv = ResidueField.mapEquiv t ∧
        τ.toRingHom.comp (algebraMap F E) = algebraMap F E ∧
        t.toRingHom.comp i = i ∧
        τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom ∧
        (algebraMap R E).comp i = (algebraMap F E).comp (algebraMap A F) ∧
        ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : IsAlgClosure E L)
          (_ : IsSepClosure E L) (_ : Algebra (AlgebraicClosure F) L)
          (_ : Algebra R L) (_ : IsScalarTower R E L) (α : L ≃+* L),
          Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
            Spec.algebraMap (AlgebraicClosure F) L ≫ Spec.algebraMap F (AlgebraicClosure F) ≫
              Spec.algebraMap A F ∧
          α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom ∧
          α.toRingHom.comp (algebraMap (AlgebraicClosure F) L) =
            (algebraMap (AlgebraicClosure F) L).comp σ.val.toRingHom ∧
          ∃ I : finitePlaceAbsoluteInertiaSubgroup F v ≃* Gal(L/E),
            ∀ (s : finitePlaceAbsoluteInertiaSubgroup F v) (z : AlgebraicClosure F),
              I s (algebraMap (AlgebraicClosure F) L z) =
                algebraMap (AlgebraicClosure F) L (s.val.val z) := by
  intro A V k e
  have hprime : Nonempty (ResidueField A ≃+* ZMod p) :=
    residueField_originalValuation_equiv_zmod F p (Fact.out : p.Prime) v hover hdegree
  obtain ⟨ep⟩ := hprime
  let ek := ep.symm.trans e
  let _ : CharP k p := charP_of_injective_ringHom (f := ek.toRingHom) ek.injective p
  obtain ⟨hFinite, σ, E, hE, C, i, hi, b, t, τ, r, _, _, hτb, hib, ht, hτ,
    _, _, hK, hClosed, hAlg, hSep, hRes, hFrob, hGeneric⟩ :=
    exists_finitePlace_completedFrobeniusComparison F v p ⟨ep⟩
  let _ : Fintype k := hFinite
  let _ : Field E := hE
  let _ : IsLocalHom i := hi
  let _ : Algebra F E := b.toAlgebra
  let _ : CharZero E := charZero_of_injective_ringHom b.injective
  let R := C.valuation.valuationSubring
  let κ := ResidueField R
  let _ : Algebra k κ := hK
  let _ : IsAlgClosed κ := hClosed
  let _ : Algebra.IsAlgebraic k κ := hAlg
  let _ : IsSepClosure k κ := hSep
  let _ : IsAlgClosure k κ := ⟨hClosed, hAlg⟩
  let _ : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have hi' : (algebraMap R E).comp i = (algebraMap F E).comp (algebraMap A F) := hib
  have hτ' : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom := hτ
  obtain ⟨L, hL, hEL, hClosure, g, α, hField, hα, hCoeff, I, hI⟩ := hGeneric
  let _ : Field L := hL
  let _ : Algebra E L := hEL
  let _ : IsAlgClosure E L := hClosure
  let _ : IsAlgClosed L := hClosure.isAlgClosed
  let _ : IsSepClosure E L := ⟨inferInstance, inferInstance⟩
  let _ : Algebra (AlgebraicClosure F) L := g.toAlgebra
  let _ : Algebra R L := ((algebraMap E L).comp (algebraMap R E)).toAlgebra
  let _ : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq' rfl
  have hSquare := completedDVR_originalGenericCoefficientSquare
    (A := A) (R := R) (F := F) (E := E) (K := AlgebraicClosure F) (L := L) i hi' hField
  refine ⟨hFinite, inferInstance, σ, E, hE, C, i, hi, inferInstance, t, τ,
    inferInstance, hK, hClosed, inferInstance, hSep, inferInstance,
    hRes, hFrob, hτb, ht, hτ', hi', L, hL, hEL, hClosure, inferInstance,
    inferInstance, inferInstance, inferInstance, α, hSquare, hα, hCoeff, I, hI⟩

end AnabelianGeometry.WeightFiltration
