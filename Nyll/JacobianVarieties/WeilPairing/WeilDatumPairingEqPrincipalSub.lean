/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.WeilPairing.Shift

/-! # Descent of the pairing using one common moved representative -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.WeilDatum

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}
    [NeZero n] [HasPrincipalDivisors K F]

/-- Evaluation of the witness depends only on its orders when the
opposite divisor is fixed. -/
private theorem witness_independent
    (constants : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → ∃ c : K, u = algebraMap K F c)
    (d e : WeilDatum K F n) (left : e.D₁ = d.D₁) (right : e.right = d.right) :
    e.pairing = d.pairing := by
  have ratio := div_ne_zero e.f₁_ne_zero d.f₁_ne_zero
  have ord (v : Place K F) : v.ord (e.f₁ / d.f₁) = 0 := by
    rw [div_eq_mul_inv, v.ord_mul e.f₁_ne_zero (inv_ne_zero d.f₁_ne_zero), Place.ord_inv,
      e.ord_f₁, d.ord_f₁, left, add_neg_cancel]
  obtain ⟨c, hc⟩ := constants _ ratio ord
  have nz : c ≠ 0 := (_root_.map_ne_zero (algebraMap K F)).mp (by rw [← hc]; exact ratio)
  have sameD : e.D₂ = d.D₂ := congrArg WeilRepresentative.divisor right
  have sameF : e.f₂ = d.f₂ := congrArg (fun a : WeilRepresentative K F n => (a.witness : F)) right
  rw [pairing, pairing, sameD, sameF, left, (div_eq_iff d.f₁_ne_zero).mp hc,
    Divisor.evalFun_mul_of_forall_mem d.right.split (fun v _ => v.algebraMap_mem' c)
      (fun v hv => v.mem_of_ord_nonneg d.f₁_ne_zero (d.ord_f₁_eq_zero_of_mem_support hv).ge),
    Divisor.evalFun_constants _ d.right.split nz, d.degree_D₂_eq_zero (NeZero.ne n),
    zpow_zero, one_mul]

private theorem changeLeft (recip : WeilReciprocity K F)
    (constants : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → ∃ c : K, u = algebraMap K F c)
    (d e : WeilDatum K F n) (right : e.right = d.right)
    (principal : (e.D₁ - d.D₁).IsPrincipal) : e.pairing = d.pairing := by
  obtain ⟨g, hg, ord⟩ := principal
  have avoid : Disjoint e.D₁.support d.D₂.support := by
    change Disjoint e.D₁.support d.right.divisor.support
    rw [← right]
    exact e.apart
  exact (witness_independent constants (d.shift e.D₁ g hg ord e.left.split avoid) e rfl right).trans
    (d.shift_pairing recip e.D₁ g hg ord e.left.split avoid)

omit [HasPrincipalDivisors K F] in
private theorem difference {A B : Divisor.degZero (K := K) (F := F)}
    (h : Pic0.mk A = Pic0.mk B) : (A.val - B.val).IsPrincipal :=
  (Pic0.mk_eq_zero_iff (A - B)).mp (show Pic0.mk A - Pic0.mk B = 0 from sub_eq_zero.mpr h)

/-- Principal changes to the two divisor representatives preserve the pairing. -/
theorem pairing_eq_of_isPrincipal_sub
    (hrec : WeilReciprocity K F)
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → ∃ c : K, u = algebraMap K F c)
    (hmove : ∀ (x : Pic0.torsion K F n) (S : Finset (Place K F)),
      ∃ D : Divisor.degZero (K := K) (F := F),
        Pic0.mk D = (x : Pic0 K F) ∧
        (∀ v ∈ (D : Divisor K F).support, Place.IsRational v) ∧
        (∀ v ∈ (D : Divisor K F).support, v ∉ S))
    (d d' : WeilDatum K F n)
    (hL : Divisor.IsPrincipal (d'.D₁ - d.D₁)) (hR : Divisor.IsPrincipal (d'.D₂ - d.D₂)) :
    d'.pairing = d.pairing := by
  classical
  obtain ⟨A, eqA, split, avoid⟩ := hmove d.classLeft (d.D₂.support ∪ d'.D₂.support)
  obtain ⟨g, hg, ord⟩ := Pic0.torsion.exists_forall_ord_eq_mul d.classLeft A eqA
  let a : WeilRepresentative K F n := ⟨A, Units.mk0 g hg, ord, split⟩
  have sep : Disjoint a.divisor.support (d.D₂.support ∪ d'.D₂.support) :=
    Finset.disjoint_left.mpr fun {v} hv => avoid v hv
  let b : WeilDatum K F n :=
    ⟨a, d.right, Disjoint.mono_right Finset.subset_union_left sep⟩
  let c : WeilDatum K F n :=
    ⟨a, d'.right, Disjoint.mono_right Finset.subset_union_right sep⟩
  have db : (a.divisor - d.D₁).IsPrincipal := difference (A := A) (B := d.degZeroLeft) eqA
  have dc : (a.divisor - d'.D₁).IsPrincipal := by
    rw [← sub_sub_sub_cancel_right a.divisor d'.D₁ d.D₁]
    exact (Divisor.principal (K := K) (F := F)).sub_mem db hL
  have swap := changeLeft hrec hconst b.symm c.symm rfl hR
  rw [symm_pairing, symm_pairing] at swap
  exact (changeLeft hrec hconst d' c rfl dc).symm.trans
    ((inv_inj.mp swap).trans (changeLeft hrec hconst d b rfl db))

/-- The Weil pairing depends only on the two torsion divisor classes of its datum. -/
theorem pairing_eq_of_classes_eq
    (hrec : WeilReciprocity K F)
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → ∃ c : K, u = algebraMap K F c)
    (hmove : ∀ (x : Pic0.torsion K F n) (S : Finset (Place K F)),
      ∃ D : Divisor.degZero (K := K) (F := F),
        Pic0.mk D = (x : Pic0 K F) ∧
        (∀ v ∈ (D : Divisor K F).support, Place.IsRational v) ∧
        (∀ v ∈ (D : Divisor K F).support, v ∉ S))
    (d d' : WeilDatum K F n) (hL : d'.classLeft = d.classLeft) (hR : d'.classRight = d.classRight) :
    d'.pairing = d.pairing :=
  pairing_eq_of_isPrincipal_sub hrec hconst hmove d d'
    (difference (A := d'.degZeroLeft) (B := d.degZeroLeft) (congrArg Subtype.val hL))
    (difference (A := d'.degZeroRight) (B := d.degZeroRight) (congrArg Subtype.val hR))

end AlgebraicCurve.WeilDatum

namespace AlgebraicCurve.DivisorialWeilPairingData

/-- Pairing data from reciprocity and rational representatives avoiding any finite set. -/
theorem nonempty_of_moving {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}
    [NeZero n] [HasPrincipalDivisors K F]
    (hrec : WeilReciprocity K F)
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → ∃ c : K, u = algebraMap K F c)
    (move : ∀ (x : Pic0.torsion K F n) (S : Finset (Place K F)),
      ∃ D : Divisor.degZero (K := K) (F := F),
        Pic0.mk D = (x : Pic0 K F) ∧
        (∀ v ∈ (D : Divisor K F).support, Place.IsRational v) ∧
        (∀ v ∈ (D : Divisor K F).support, v ∉ S)) :
    Nonempty (DivisorialWeilPairingData K F n) := by
  exact ⟨⟨move, fun a b left right =>
    WeilDatum.pairing_eq_of_classes_eq hrec hconst move b a left right⟩⟩

end AlgebraicCurve.DivisorialWeilPairingData
