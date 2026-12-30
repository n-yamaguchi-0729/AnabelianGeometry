/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.MonogenicIntegralClosure
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Nyll.AlgebraicCurves.Places.Residue.ResidueFieldEqCompositum

/-!
# A valuation over a separable extension of constants is determined by its center

Work one simple constant extension at a time. The monogenic integral closure
lies in the prescribed test ring. Equality of centers on that closure therefore
identifies the two restrictions via the general DVR center theorem.
-/

public section

namespace AlgebraicCurves.Places.Proofs.Place_eq_of_comap_eq_of_forall_mem_nonunits_iff

open AlgebraicCurve ValuationSubring.DVR
open AlgebraicCurves.Places.Proofs.PlaceResidueFieldCompositum
open AlgebraicCurve.Place.ResidueCompositumAux

namespace AlgebraicCurve.ValLoc

variable {κ : Type*} [Field κ] {F : Type*} [Field F] [Algebra κ F]
  {κ' : Type*} [Field κ'] [Algebra κ κ']
  {F' : Type*} [Field F'] [Algebra κ' F'] [Algebra F F'] [Algebra κ F']
  [IsScalarTower κ F F'] [IsScalarTower κ κ' F']

section

variable [Algebra.IsAlgebraic κ κ'] [Algebra.IsSeparable κ κ']

theorem exists_mem_adjoin_simple (hgen : Algebra.adjoin F (Set.range (algebraMap κ' F')) = ⊤) (x :
  F') :
    ∃ c : F', c ∈ Set.range (algebraMap κ' F') ∧ IsIntegral κ c ∧ (minpoly κ c).Separable ∧
      x ∈ IntermediateField.adjoin F ({c} : Set F') := by
  obtain ⟨a, ha⟩ := exists_layer (K := κ) hgen x
  have sep : IsSeparable κ (algebraMap κ' F' a) :=
    IsSeparable.map (IsScalarTower.toAlgHom κ κ' F') (algebraMap κ' F').injective
      (Algebra.IsSeparable.isSeparable κ a)
  exact ⟨_, ⟨a, rfl⟩, sep.isIntegral, sep, ha⟩

end

omit [Algebra κ κ'] [Algebra κ F'] [IsScalarTower κ F F'] [IsScalarTower κ κ' F'] in
theorem isIntegral_map_of_comap_eq {P : Place κ F} {W : Place κ' F'}
    (hW : W.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring)
    {L : IntermediateField F F'} {z : L}
    (hz : @IsIntegral P.toValuationSubring L _ _ (((algebraMap F L).comp
      P.toValuationSubring.subtype).toAlgebra) z) :
    IsIntegral W.toValuationSubring ((z : F')) := by
  let B := P.toValuationSubring
  let : Algebra B L := ((algebraMap F L).comp B.subtype).toAlgebra
  have : IsScalarTower B L F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have dom := (over_iff_comap_eq B W.toValuationSubring).mpr hW
  let : Algebra B W.toValuationSubring := overAlgebra W.toValuationSubring dom.mem
  have : IsScalarTower B W.toValuationSubring F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have self : IsScalarTower B B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have self' : IsScalarTower B B F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have integral : IsIntegral B (z : F') :=
    (show IsIntegral B z from hz).map (IsScalarTower.toAlgHom B L F')
  exact integral.tower_top

omit [IsScalarTower κ κ' F'] in
theorem mem_iff_mem_of_mem_adjoin_simple [Algebra.IsAlgebraic κ κ'] [Algebra.IsSeparable κ κ']
    (P : Place κ F) (W₁ W₂ : Place κ' F')
    (h₁ : W₁.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring)
    (h₂ : W₂.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring)
    (hc : ∀ x ∈ Subring.closure
        ((algebraMap F F') '' (P.toValuationSubring : Set F) ∪ Set.range (algebraMap κ' F')),
      x ∈ W₁.toValuationSubring.nonunits ↔ x ∈ W₂.toValuationSubring.nonunits)
    (c : F') (hcR : c ∈ Set.range (algebraMap κ' F')) (hci : IsIntegral κ c) (hsep : (minpoly κ
      c).Separable)
    (x : F') (hx : x ∈ IntermediateField.adjoin F ({c} : Set F')) :
    x ∈ W₁.toValuationSubring ↔ x ∈ W₂.toValuationSubring := by
  let L := IntermediateField.adjoin F ({c} : Set F')
  let t : L := ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  let B := P.toValuationSubring
  let : Algebra B L := ((algebraMap F L).comp B.subtype).toAlgebra
  have : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional (show IsIntegral F c from hci.tower_top)
  have : Algebra.IsSeparable F L :=
    isSeparable_adjoin_simple (IsSeparable.tower_top F (show IsSeparable κ c from hsep))
  have : IsDedekindDomain (integralClosure B L) := integralClosure.isDedekindDomain B F L
  have : IsFractionRing (integralClosure B L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension B F L _
  let ι := L.val.toRingHom
  let R := Subring.closure
    ((algebraMap F F') '' (B : Set F) ∪ Set.range (algebraMap κ' F'))
  have test (z : integralClosure B L) : ι z.val ∈ R := by
    have sep : (minpoly κ t).Separable := by
      rw [← minpoly.algHom_eq (L.val.restrictScalars κ) Subtype.val_injective]
      exact hsep
    have inside := ValuationSubring.mem_adjoin_singleton_of_isIntegral_of_separable_minpoly B
      P.algebraMap_mem' t (isIntegral_gen_of_isIntegral (F := F) hci) sep
      (adjoin_gen_eq_top (F := F) c) z.val z.property
    change z.val ∈ R.comap ι
    let target : Subalgebra B L :=
      { (R.comap ι).toSubsemiring with
        algebraMap_mem' := fun b => Subring.subset_closure (Or.inl ⟨b, b.property, rfl⟩) }
    have included : Algebra.adjoin B ({t} : Set L) ≤ target :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Subring.subset_closure (Or.inr hcR)))
    exact included inside
  have a := ((over_iff_comap_eq B W₁.toValuationSubring).mpr h₁).comap ι (fun _ => rfl)
  have b := ((over_iff_comap_eq B W₂.toValuationSubring).mpr h₂).comap ι (fun _ => rfl)
  have eq : W₁.toValuationSubring.comap ι = W₂.toValuationSubring.comap ι := by
    apply (eq_iff_center_eq F _ _ a b).mpr
    apply Ideal.ext
    intro z
    rw [mem_center_iff, mem_center_iff, ValuationSubring.mem_nonunits_comap_iff,
      ValuationSubring.mem_nonunits_comap_iff]
    exact hc _ (test z)
  exact SetLike.ext_iff.mp eq (⟨x, hx⟩ : L)

end AlgebraicCurve.ValLoc

open AlgebraicCurve.ValLoc in
theorem _root_.AlgebraicCurve.Place.eq_of_comap_eq_of_forall_mem_nonunits_iff
    {κ : Type*} [Field κ] {F : Type*} [Field F] [Algebra κ F]
    {κ' : Type*} [Field κ'] [Algebra κ κ'] [Algebra.IsAlgebraic κ κ'] [Algebra.IsSeparable κ κ']
    {F' : Type*} [Field F'] [Algebra κ' F'] [Algebra F F'] [Algebra κ F']
    [IsScalarTower κ F F'] [IsScalarTower κ κ' F'] [Algebra.IsIntegral F F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap κ' F')) = ⊤)
    (P : Place κ F) (W₁ W₂ : Place κ' F')
    (h₁ : W₁.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring)
    (h₂ : W₂.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring)
    (hc : ∀ x ∈ Subring.closure
        ((algebraMap F F') '' (P.toValuationSubring : Set F) ∪ Set.range (algebraMap κ' F')),
      x ∈ W₁.toValuationSubring.nonunits ↔ x ∈ W₂.toValuationSubring.nonunits) :
    W₁ = W₂ := by
  apply Place.eq_of_toValuationSubring_le
  intro x hx
  obtain ⟨c, range, integral, sep, mem⟩ := exists_mem_adjoin_simple (κ := κ) hgen x
  exact (mem_iff_mem_of_mem_adjoin_simple P W₁ W₂ h₁ h₂ hc c range integral sep x mem).mp hx

end AlgebraicCurves.Places.Proofs.Place_eq_of_comap_eq_of_forall_mem_nonunits_iff
