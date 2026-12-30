/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonAffineCoefficientImage
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.RingHom.FiniteType

/-! # Common coefficient rings for nested pole localizations -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

/-- All the nested principal localizations used by a finite family of marked
pole presentations map into a single coefficient ring in the same fraction
field. The maps on both stages commute with the coefficients. -/
theorem exists_common_fg_coefficientRing_of_nestedPoleLocalizations
    (K : Type) [Field K] (T : Subalgebra ℤ K) (hT : T.FG)
    [IsFractionRing T K] {I : Type} [Finite I]
    (r : I → T) (hr : ∀ i, r i ≠ 0)
    (d : ∀ i, Localization.Away (r i)) (hd : ∀ i, d i ≠ 0) :
    let A (i : I) := Localization.Away (r i)
    let B (i : I) := Localization.Away (d i)
    let ι (i : I) : A i →+* B i :=
      algebraMap (Localization.Away (r i)) (Localization.Away (d i))
    let _ : ∀ i, Algebra T (B i) := fun i =>
      ((ι i).comp (algebraMap T (A i))).toAlgebra' (fun _ _ => mul_comm _ _)
    ∃ (S : Subalgebra ℤ K) (hTS : T ≤ S), S.FG ∧ IsFractionRing S K ∧
      let _ : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
      ∃ (e : ∀ i, B i →ₐ[T] S) (e₀ : ∀ i, A i →ₐ[T] S),
        ∀ (i : I) (a : A i), e i (ι i a) = e₀ i a := by
  intro A B ι algTB
  let algTA : ∀ i, Algebra T (A i) := fun i =>
    inferInstanceAs (Algebra T (Localization.Away (r i)))
  let algAB : ∀ i, Algebra (A i) (B i) := fun i =>
    inferInstanceAs (Algebra (Localization.Away (r i)) (Localization.Away (d i)))
  let toA (i : I) : A i →ₐ[T] K := IsLocalization.Away.liftAlgHom
    (S := A i) (f := Algebra.ofId T K) (r i)
    ((map_ne_zero_iff _ (IsFractionRing.injective T K)).mpr (hr i)).isUnit
  let : ∀ i, Algebra (A i) K := fun i => (toA i).toRingHom.toAlgebra
  let : ∀ i, IsScalarTower T (A i) K := fun i =>
    IsScalarTower.of_algebraMap_eq fun x => ((toA i).commutes x).symm
  let : ∀ i, IsFractionRing (A i) K := fun i =>
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (r i)) (A i) K
  let : ∀ i, @IsScalarTower T (A i) (B i)
      (algTA i).toSMul (algAB i).toSMul (algTB i).toSMul := fun i =>
    @IsScalarTower.of_algebraMap_eq' T (A i) (B i) _ _ _ (algTA i) (algAB i) (algTB i) rfl
  let toB (i : I) : B i →ₐ[T] K :=
    (IsLocalization.Away.liftAlgHom (S := B i) (f := Algebra.ofId (A i) K) (d i)
      ((map_ne_zero_iff _ (IsFractionRing.injective (A i) K)).mpr (hd i)).isUnit).restrictScalars T
  let : ∀ i, Algebra.FiniteType T (A i) := fun i =>
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (r i)) (A i)
  let : ∀ i, Algebra.FiniteType (A i) (B i) := fun i =>
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (d i)) (B i)
  let : ∀ i, Algebra.FiniteType T (B i) := fun i =>
    Algebra.FiniteType.trans (R := T) (S := A i) (A := B i) inferInstance inferInstance
  obtain ⟨S, hTS, hS, hFrac, e, _⟩ :=
    exists_fg_coefficientRing_containing_algebraImages K T hT B toB
  let : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
  let e₀ (i : I) : A i →ₐ[T] S := (e i).comp ((Algebra.ofId (A i) (B i)).restrictScalars T)
  exact ⟨S, hTS, hS, hFrac, e, e₀, fun _ _ => rfl⟩

end AnabelianGeometry.WeightFiltration
