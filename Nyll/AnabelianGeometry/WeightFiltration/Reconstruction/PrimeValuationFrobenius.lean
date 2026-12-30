/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.CompletionIntegers
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.LocalizationRamificationGroups
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ResidueExactSequence
public import Mathlib.Data.Int.WithZero
public import Mathlib.FieldTheory.Finite.Basic
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # Frobenius lifts at an original discrete prime-residue valuation -/

public section

noncomputable section

open IsLocalRing NNReal AlgebraicNumberTheory.Valuations
open RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

local notation "Γ" => WithZero (Multiplicative ℤ)

private theorem normalizedTwo : (1 : ℝ≥0) < 2 := by norm_num

private noncomputable def valuationAbsNNReal
    {F : Type} [Field F] (v : Valuation F Γ) (x : F) : ℝ≥0 :=
  WithZeroMulInt.toNNReal (ne_zero_of_lt normalizedTwo) (v x)

private theorem valuationAbsNNReal_isNonarchimedean {F : Type} [Field F] (v : Valuation F Γ) :
    IsNonarchimedean (valuationAbsNNReal v) := by
  intro x y
  unfold valuationAbsNNReal
  have h := (WithZeroMulInt.toNNReal_strictMono normalizedTwo).monotone
  rw [← h.map_max]
  exact h (v.map_add x y)

private noncomputable def valuationAbs
    {F : Type} [Field F] (v : Valuation F Γ) : AbsoluteValue F ℝ where
  toFun x := valuationAbsNNReal v x
  map_mul' x y := by
    unfold valuationAbsNNReal
    rw [map_mul, map_mul, NNReal.coe_mul]
  nonneg' _ := NNReal.zero_le_coe
  eq_zero' x := by
    unfold valuationAbsNNReal
    rw [NNReal.coe_eq_zero,
      map_eq_zero_iff _ (WithZeroMulInt.toNNReal_strictMono normalizedTwo).injective]
    exact v.zero_iff
  add_le' _ _ := (valuationAbsNNReal_isNonarchimedean v).add_le fun _ => bot_le

private theorem valuationAbs_isNontrivial {F : Type} [Field F] (v : Valuation F Γ)
    [v.IsRankOneDiscrete] : (valuationAbs v).IsNontrivial := by
  obtain ⟨π, hπ⟩ := Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial v
  refine ⟨π, hπ.ne_zero, ne_of_lt ?_⟩
  change ((valuationAbsNNReal v π : ℝ≥0) : ℝ) < 1
  exact NNReal.coe_lt_one.mpr ((WithZeroMulInt.toNNReal_lt_one_iff normalizedTwo).mpr hπ.val_lt_one)

private theorem valuationAbs_nonarchimedean {F : Type} [Field F] (v : Valuation F Γ) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue (valuationAbs v) :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat _).mp (valuationAbsNNReal_isNonarchimedean v)

/-- The additive Frobenius label at a prime-residue valuation lifts to the
original algebraic closure, preserving one valuation over it. -/
theorem exists_primeValuation_originalFrobenius
    {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosed K]
    [Algebra.IsAlgebraic F K] (v : Valuation F Γ) [v.IsRankOneDiscrete]
    (p : ℕ) [Fact p.Prime] (e : ResidueField v.valuationSubring ≃+* ZMod p) :
    let A := v.valuationSubring
    ∃ (V : ValuationSubring K) (h : A →+* V) (_ : IsLocalHom h)
      (_ : Fintype (ResidueField A)) (_ : CharP (ResidueField A) p)
      (_ : Algebra (ResidueField A) (ResidueField V))
      (_ : IsAlgClosed (ResidueField V))
      (_ : Algebra.IsAlgebraic (ResidueField A) (ResidueField V))
      (σ : decompositionGroup F V),
      V.subtype.comp h = (algebraMap F K).comp A.subtype ∧
      algebraMap (ResidueField A) (ResidueField V) = ResidueField.map h ∧
      ResidueField.mapEquiv (MulSemiringAction.toRingAut (decompositionGroup F V) V σ) =
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField A)
          (ResidueField V)).toRingEquiv := by
  let A := v.valuationSubring
  let a := valuationAbs v
  let ha := valuationAbs_nonarchimedean v
  let hn := valuationAbs_isNontrivial v
  let w : AbsoluteValueExtension a K := pullbackAbsoluteValueExtension a hn IsAlgClosed.lift
  let hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.val :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat _).mp
      (absoluteValueExtension_isNonarchimedean a
        ((AbsoluteValue.isNonarchimedean_iff_bounded_nat _).mpr ha) w)
  let V := absoluteValueValuationSubring w.val hw
  have hAV (z : F) : algebraMap F K z ∈ V ↔ z ∈ A := by
    rw [mem_absoluteValueValuationSubring_iff, w.property]
    change ((valuationAbsNNReal v z : ℝ≥0) : ℝ) ≤ 1 ↔ v z ≤ 1
    rw [NNReal.coe_le_one]
    exact WithZeroMulInt.toNNReal_le_one_iff normalizedTwo
  let h : A →+* V := ((algebraMap F K).comp A.subtype).codRestrict V.toSubring
    (fun z => (hAV z).mpr z.property)
  let _ : IsLocalHom h := by
    constructor
    intro x hx
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy : (algebraMap F K (x : F)) * (y : K) = 1 := congrArg Subtype.val hy
    have hx₀ : (x : F) ≠ 0 := by
      intro hz
      rw [hz, map_zero, zero_mul] at hxy
      exact zero_ne_one hxy
    have hy' : (y : K) = algebraMap F K ((x : F)⁻¹) := by
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right hxy
    have hmem : (x : F)⁻¹ ∈ A :=
      (hAV _).mp (hy' ▸ y.property)
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : F)⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ hx₀)⟩
  let _ : IsAlgClosure F K := ⟨inferInstance, inferInstance⟩
  let _ : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let Z := HilbertRamification.absoluteValueDecompositionField F w.val
  let Z' := decompositionField F V
  let equivD :=
    HilbertRamification.localizationRamificationGroups_absoluteValueDecompositionGroupEquiv
      a hn w hw
  have hZ : Z = Z' := by
    ext x
    rw [HilbertRamification.mem_absoluteValueDecompositionField_iff, mem_decompositionField_iff]
    constructor
    · intro h σ hσ
      let d : decompositionGroup F V := ⟨σ, hσ⟩
      have hδ : ((equivD.symm d : HilbertRamification.absoluteValueDecompositionGroup F w.val) :
          K ≃ₐ[F] K) = σ := rfl
      exact hδ ▸ h (equivD.symm d) (equivD.symm d).property
    · intro h σ hσ
      let d : HilbertRamification.absoluteValueDecompositionGroup F w.val := ⟨σ, hσ⟩
      have hδ : ((equivD d : decompositionGroup F V) : K ≃ₐ[F] K) = σ := rfl
      exact hδ ▸ h (equivD d) (equivD d).property
  let eZ := IntermediateField.equivOfEq hZ
  let C := HilbertRamification.decompositionField_baseValuationSubring a ha
  let C₁ := HilbertRamification.decompositionField_decompositionFieldValuationSubring a w ha
  let C₂ := decompositionFieldValuationSubring F V
  let eA : A ≃+* C := RingEquiv.restrict (RingEquiv.refl F) A C fun x => by
    change v x ≤ 1 ↔ x ∈ absoluteValueValuationSubring a ha
    rw [mem_absoluteValueValuationSubring_iff]
    change v x ≤ 1 ↔ ((valuationAbsNNReal v x : ℝ≥0) : ℝ) ≤ 1
    rw [NNReal.coe_le_one]
    exact (WithZeroMulInt.toNNReal_le_one_iff normalizedTwo).symm
  let eC : C₁ ≃+* C₂ := RingEquiv.restrict eZ.toRingEquiv C₁ C₂ fun x => by
    have heZ : (eZ x : K) = (x : K) := by
      change ((IntermediateField.equivOfEq hZ x : Z') : K) = (x : K)
      rfl
    change ((eZ x : Z') : K) ∈ V ↔ x ∈ C₁
    rw [heZ]
    change (x : K) ∈ absoluteValueValuationSubring w.val hw ↔ x ∈
      absoluteValueValuationSubring _ _
    rw [mem_absoluteValueValuationSubring_iff, mem_absoluteValueValuationSubring_iff]
    rfl
  let k₀ := decompositionResidueField F V
  let d : ResidueField A ≃+* k₀ := (ResidueField.mapEquiv eA).trans
    ((HilbertRamification.decompositionField_decompositionField_residueFieldEquiv a hn w ha).trans
      ((ResidueField.mapEquiv eC).trans (decompositionFieldResidueEquiv F V)))
  let _ : Finite (ResidueField A) := Finite.of_injective e e.injective
  let _ : Fintype (ResidueField A) := Fintype.ofFinite (ResidueField A)
  let _ : CharP (ResidueField A) p :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  let _ : Finite k₀ := Finite.of_injective (d.symm.trans e) (d.symm.trans e).injective
  let _ : Fintype k₀ := Fintype.ofFinite k₀
  let _ : IsAlgClosed (ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) K
  let _ : Algebra.IsAlgebraic k₀ (ResidueField V) :=
    (decompositionResidueExtension_normal (K := F) V).toIsAlgebraic
  let _ : Algebra (ResidueField A) (ResidueField V) := (ResidueField.map h).toAlgebra
  have hBase : (algebraMap k₀ (ResidueField V)).comp d.toRingHom = ResidueField.map h := by
    apply RingHom.ext
    intro a
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (e a)
    have hna : (n : ResidueField A) = a := e.injective ((map_natCast e n).trans hn)
    rw [← hna, map_natCast, map_natCast]
  let _ : Algebra.IsAlgebraic (ResidueField A) (ResidueField V) :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq d.toRingHom (RingHom.id (ResidueField V))
      d.surjective Function.injective_id (hBase.trans (RingHom.id_comp _).symm)
  obtain ⟨σ, hσ⟩ := decompositionGroupResidueAction_surjective F V
    (FiniteField.frobeniusAlgEquivOfAlgebraic k₀ (ResidueField V))
  refine ⟨V, h, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, σ, rfl, rfl, ?_⟩
  ext z
  obtain ⟨x, rfl⟩ := residue_surjective z
  change ResidueField.mapEquiv (MulSemiringAction.toRingAut (decompositionGroup F V) V σ)
      (residue V x) = residue V x ^ Fintype.card (ResidueField A)
  rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]
  change residue V (σ • x) = _
  rw [← decompositionGroupResidueAction_residue (K := F) V σ x, hσ]
  exact congrArg (residue V x ^ ·) (Fintype.card_congr d.toEquiv).symm

end AnabelianGeometry.WeightFiltration
