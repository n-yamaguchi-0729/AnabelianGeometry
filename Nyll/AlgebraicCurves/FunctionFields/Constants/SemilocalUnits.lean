/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# The constant restriction of a semilocal-unit comparison

An isomorphism of the original semilocal-unit groups that preserves all the
original place orders carries precisely the original constant subgroup to the
original constant subgroup. Restriction therefore gives one multiplicative
equivalence of the constant fields' unit groups. The construction uses the
standard equivalence with the range of an injective homomorphism and the
standard restriction of a group equivalence to a subgroup.
-/

@[expose] public section

namespace AlgebraicCurve

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]

/-- All original orders determine the constant subgroup on both sides of a
semilocal-unit comparison. No constant map is assumed. -/
theorem semilocalUnits_mem_constants_iff
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (u : semilocalUnits S) :
    ((e u).val : F₂) ∈ Set.range (algebraMap K₂ F₂) ↔
      (u.val : F) ∈ Set.range (algebraMap K F) := by
  constructor
  · rintro ⟨a, ha⟩
    have hmem : (u.val : F) ∈ LSpace (0 : Divisor K F) := by
      apply mem_lSpace_iff_ord.mpr
      right
      intro P
      have hzero : P.ord (u.val : F) = 0 := by
        rw [← hord P u, ← ha, (v P).ord_algebraMap]
      simpa only [Finsupp.zero_apply, neg_zero, hzero] using (le_refl (0 : ℤ))
    rw [hC] at hmem
    exact hmem
  · rintro ⟨a, ha⟩
    have hmem : ((e u).val : F₂) ∈ LSpace (0 : Divisor K₂ F₂) := by
      apply mem_lSpace_iff_ord.mpr
      right
      intro Q
      obtain ⟨P, rfl⟩ := v.surjective Q
      have hzero : (v P).ord ((e u).val : F₂) = 0 := by
        rw [hord, ← ha, P.ord_algebraMap]
      simpa only [Finsupp.zero_apply, neg_zero, hzero] using (le_refl (0 : ℤ))
    rw [hC₂] at hmem
    exact hmem

/-- The group equivalence carries the actual image of the constant-unit
embedding to the actual image of the corresponding target embedding. -/
theorem constantSemilocalUnits_range_map
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) :
    (constantSemilocalUnits S).range.map e.toMonoidHom =
      (constantSemilocalUnits S₂).range := by
  apply Subgroup.ext
  intro u
  rw [Subgroup.mem_map_equiv, mem_range_constantSemilocalUnits_iff,
    mem_range_constantSemilocalUnits_iff]
  simpa only [e.apply_symm_apply] using
    (semilocalUnits_mem_constants_iff hC hC₂ S S₂ e v hord (e.symm u)).symm

/-- The unique multiplicative restriction of the original semilocal-unit
isomorphism to nonzero constants. It is constructed from the original orders,
not provided as additional comparison data. -/
noncomputable def semilocalConstantEquiv
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) : Kˣ ≃* K₂ˣ :=
  (MonoidHom.ofInjective (constantSemilocalUnits_injective S)).trans
    ((e.subgroupMap (constantSemilocalUnits S).range).trans
      ((MulEquiv.subgroupCongr (constantSemilocalUnits_range_map hC hC₂ S S₂ e v hord)).trans
        (MonoidHom.ofInjective (constantSemilocalUnits_injective S₂)).symm))

/-- Extend the original constant-unit equivalence by zero using the standard
`WithZero` equivalences. This is only a multiplicative equivalence; additivity
is not built into the construction. -/
noncomputable def semilocalConstantWithZeroEquiv
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) : K ≃* K₂ := by
  classical
  exact (WithZero.withZeroUnitsEquiv (G := K)).symm.trans
    ((MulEquiv.withZero (semilocalConstantEquiv hC hC₂ S S₂ e v hord)).trans
      (WithZero.withZeroUnitsEquiv (G := K₂)))

/-- The standard zero extension retains the same original map on every unit. -/
theorem semilocalConstantWithZeroEquiv_apply_unit
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) (a : Kˣ) :
    semilocalConstantWithZeroEquiv hC hC₂ S S₂ e v hord (a : K) =
      (semilocalConstantEquiv hC hC₂ S S₂ e v hord a : K₂) := by
  classical
  exact congrArg
    (fun z : WithZero Kˣ => WithZero.withZeroUnitsEquiv (G := K₂)
      (MulEquiv.withZero (semilocalConstantEquiv hC hC₂ S S₂ e v hord) z))
    (WithZero.withZeroUnitsEquiv_symm_apply_coe a)

/-- The constant restriction commutes with the two original unit embeddings. -/
theorem semilocalConstantEquiv_apply
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) (a : Kˣ) :
    constantSemilocalUnits S₂ (semilocalConstantEquiv hC hC₂ S S₂ e v hord a) =
      e (constantSemilocalUnits S a) := by
  let z : (constantSemilocalUnits S₂).range :=
    MulEquiv.subgroupCongr (constantSemilocalUnits_range_map hC hC₂ S S₂ e v hord)
      ((e.subgroupMap (constantSemilocalUnits S).range)
        ((MonoidHom.ofInjective (constantSemilocalUnits_injective S)) a))
  have hz : (z : semilocalUnits S₂) = e (constantSemilocalUnits S a) := rfl
  exact (MonoidHom.apply_ofInjective_symm (constantSemilocalUnits_injective S₂) z).trans hz

/-- The preceding square is equality of the original function-field values. -/
theorem semilocalConstantEquiv_value
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) (a : Kˣ) :
    algebraMap K₂ F₂ (semilocalConstantEquiv hC hC₂ S S₂ e v hord a : K₂) =
      ((e (constantSemilocalUnits S a)).val : F₂) :=
  congrArg (fun u : semilocalUnits S₂ => (u.val : F₂))
    (semilocalConstantEquiv_apply hC hC₂ S S₂ e v hord a)

/-- The original constant embeddings make this restriction unique. -/
theorem semilocalConstantEquiv_unique
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (θ : Kˣ ≃* K₂ˣ)
    (hθ : ∀ a, constantSemilocalUnits S₂ (θ a) = e (constantSemilocalUnits S a)) :
    θ = semilocalConstantEquiv hC hC₂ S S₂ e v hord := by
  apply MulEquiv.ext
  intro a
  apply constantSemilocalUnits_injective S₂
  exact (hθ a).trans (semilocalConstantEquiv_apply hC hC₂ S S₂ e v hord a).symm

/-- Preservation of principal units gives actual boundary-value comparison
with the internally constructed common constant map. Normalization uses only
elements of the original semilocal-unit groups. -/
theorem hasValue_semilocalUnits_map_of_principalUnits
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (P : Place K F)
    (hunit : ∀ u : semilocalUnits S,
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1)
    (u : semilocalUnits S) (a : Kˣ) (hu : P.HasValue (u.val : F) (a : K)) :
    (v P).HasValue ((e u).val : F₂)
      (semilocalConstantEquiv hC hC₂ S S₂ e v hord a : K₂) := by
  let aS : semilocalUnits S := constantSemilocalUnits S a
  let w : semilocalUnits S := u * aS⁻¹
  have hwValue : (w.val : F) = (u.val : F) * (algebraMap K F (a : K))⁻¹ := by
    calc
      (w.val : F) = (u.val : F) * ((aS.val⁻¹ : Fˣ) : F) := rfl
      _ = (u.val : F) * (aS.val : F)⁻¹ := by rw [Units.val_inv_eq_inv_val]
      _ = (u.val : F) * (algebraMap K F (a : K))⁻¹ := rfl
  have hw : P.HasValue (w.val : F) 1 := by
    rw [hwValue]
    simpa only [mul_inv_cancel₀ a.ne_zero] using
      hu.mul ((P.hasValue_algebraMap (a : K)).inv a.ne_zero)
  have hca : (v P).HasValue ((e aS).val : F₂)
      (semilocalConstantEquiv hC hC₂ S S₂ e v hord a : K₂) := by
    rw [← semilocalConstantEquiv_value hC hC₂ S S₂ e v hord a]
    exact (v P).hasValue_algebraMap _
  have hprod : e w * e aS = e u := by
    rw [← map_mul]
    dsimp only [w]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hprodValue : ((e w).val : F₂) * ((e aS).val : F₂) = ((e u).val : F₂) :=
    congrArg (fun t : semilocalUnits S₂ => (t.val : F₂)) hprod
  simpa only [hprodValue, one_mul] using (hunit w hw).mul hca

end AlgebraicCurve
