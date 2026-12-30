/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicField
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.HenselianResidueAction
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Actual integral and residue data at a p-adic place

Extend the standard DVR valuation to the specified algebraic closure.
Henselianity gives the full decomposition group, the geometric residue
field and a lift of the arithmetic Frobenius. All scalar maps agree with
the original map out of the p-adic integers.
-/

@[expose] public section

noncomputable section

open IsLocalRing LocalFieldTheory.DiscreteValuationField.Examples.Qp
open RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

variable (p : ℕ) [Fact p.Prime]
variable (Ω : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

local notation "k" => ResidueField (Valuation.valuationSubring (padicDVRValuation p))

/-- Integral towers and the residue Frobenius lift for the given
algebraic closure of the actual p-adic field. -/
theorem exists_padicArithmeticPlace [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ_[p] Ω] :
    ∃ (V : ValuationSubring Ω) (_ : Algebra ℤ_[p] V) (_ : IsLocalHom (algebraMap ℤ_[p] V))
      (_ : IsScalarTower ℤ_[p] V Ω) (_ : Algebra ℤ_[p] k)
      (_ : Algebra ℤ_[p] (ResidueField V)) (_ : IsScalarTower ℤ_[p] V (ResidueField V))
      (_ : Algebra k (ResidueField V)) (_ : IsScalarTower ℤ_[p] k (ResidueField V))
      (_ : IsAlgClosed (ResidueField V)) (_ : Algebra.IsAlgebraic k (ResidueField V))
      (_ : Fintype k) (d : V.decompositionSubgroup ℚ_[p]),
      V.decompositionSubgroup ℚ_[p] = ⊤ ∧ Fintype.card k = p ∧
        ∀ z : ResidueField V, d • z = FiniteField.frobeniusAlgEquivOfAlgebraic k
          (ResidueField V) z := by
  let v := padicDVRValuation p
  obtain ⟨Γ, hΓ, w, hw⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.chevalley_hasSomeExtensionTo (L := Ω) v
  let : LinearOrderedCommGroupWithZero Γ := hΓ
  let : v.HasExtension w := hw
  have : IsAlgClosure ℚ_[p] Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ_[p] Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have : HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring) :=
    (padicCompleteDVF p).henselianRing
  have : Finite k := padicCompleteDVF_residueField_finite p
  let : Fintype k := Fintype.ofFinite k
  have hk : Fintype.card k = p := by
    rw [← Nat.card_eq_fintype_card]
    exact padicCompleteDVF_residueField_card p
  let V := w.valuationSubring
  have hκ : IsAlgClosure k (ResidueField V) := henselianResidueExtension_isAlgClosure v w
  have : Algebra.IsAlgebraic k (ResidueField V) := hκ.isAlgebraic
  obtain ⟨a, ha⟩ := henselianResidueAction_surjective v w
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (ResidueField V))
  let d := henselianGalToDecomposition v w a
  have htop : V.decompositionSubgroup ℚ_[p] = ⊤ :=
    top_unique (fun g _ => (henselianGalToDecomposition v w g).property)
  let e := padicIntEquivValuationSubring p
  let i := (algebraMap v.valuationSubring V).comp e.toRingHom
  let : Algebra ℤ_[p] V := i.toAlgebra
  have : IsLocalHom e.toRingHom :=
    isLocalHom_of_leftInverse e.symm.toRingHom e.symm_apply_apply
  have hi : IsLocalHom (algebraMap ℤ_[p] V) :=
    RingHom.isLocalHom_comp (algebraMap v.valuationSubring V) e.toRingHom
  have hΩ : IsScalarTower ℤ_[p] V Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Ω]
    rfl
  let : Algebra ℤ_[p] k := ((residue v.valuationSubring).comp e.toRingHom).toAlgebra
  let : Algebra ℤ_[p] (ResidueField V) := ((residue V).comp i).toAlgebra
  have hV : IsScalarTower ℤ_[p] V (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hkV : IsScalarTower ℤ_[p] k (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨V, inferInstance, hi, hΩ, inferInstance, inferInstance, hV, inferInstance,
    hkV, hκ.isAlgClosed, hκ.isAlgebraic, inferInstance, d, htop, hk,
    fun z => DFunLike.congr_fun ha z⟩

end AnabelianGeometry.WeightFiltration
