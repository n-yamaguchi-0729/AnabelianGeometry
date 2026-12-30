/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.WeilPairing.RepresentativeClass
public import Nyll.JacobianVarieties.Autoduality.Cohomology

/-! # Descent of the divisorial pairing

The inputs are existence of representatives avoiding finite sets and
independence of evaluation in each fibre of the class map. These give
a canonical character pairing and its action under semilinear maps.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

section OrdinaryAction

open SemilinearAut
open IsLocalRing

variable (σ : F ≃ₐ[K] F)

namespace Place

variable (v : Place K F)

theorem mem_smul_toValuationSubring_iff (f : F) :
    σ f ∈ (σ • v).toValuationSubring ↔ f ∈ v.toValuationSubring :=
  mem_aut_image σ v.toValuationSubring f

theorem isRational_smul (hv : v.IsRational) : (σ • v).IsRational :=
  (isRational_iff_deg_eq_one _).mpr ((Place.deg_smul σ v).trans (deg_eq_one_of_isRational hv))

theorem residue_smul {f : F} (hf : f ∈ v.toValuationSubring) :
    residue (σ • v).toValuationSubring
        (⟨σ f, (mem_smul_toValuationSubring_iff σ v f).mpr hf⟩ : (σ • v).toValuationSubring) =
      smulResidueAlgEquiv σ v (residue v.toValuationSubring ⟨f, hf⟩) :=
  by
    change _ = IsLocalRing.ResidueField.mapEquiv (smulRingEquiv σ v.toValuationSubring)
      (residue _ (⟨f, hf⟩ : v.toValuationSubring))
    erw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    rfl

theorem evalAt_smul (hv : v.IsRational) {f : F} (_hf : f ∈ v.toValuationSubring) :
    (σ • v).evalAt (σ f) = v.evalAt f := by
  rw [← ofAlgAut_smul_place]
  exact evalAt_smul_smul_eq_baseAut_evalAt (ofAlgAut σ) v hv
    (by rw [ofAlgAut_smul_place]; exact isRational_smul σ v hv) f

end Place

theorem Divisor.evalFun_smul {f : F} (D : Divisor K F)
    (hrat : ∀ v ∈ D.support, v.IsRational) (hmem : ∀ v ∈ D.support, f ∈ v.toValuationSubring) :
    Divisor.evalFun (σ f) (σ • D) = Divisor.evalFun f D := by
  rw [← Divisor.ofAlgAut_action]
  exact SemilinearAut.evalFun_smul (ofAlgAut σ) D hrat hmem

theorem Pic0.smul_mem_torsion {x : Pic0 K F} (hx : x ∈ Pic0.torsion K F n) :
    σ • x ∈ Pic0.torsion K F n := by
  change Pic0.actionHom σ x ∈ Pic0.torsion K F n
  rw [Pic0.mem_torsion, ← map_zsmul, Pic0.mem_torsion.mp hx, map_zero]

theorem Pic0.ofAlgAut_action (x : Pic0 K F) : ofAlgAut σ • x = σ • x := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [SemilinearAut.pic0_smul_mk, Pic0.smul_mk]
  exact congrArg Pic0.mk (Subtype.ext (Divisor.ofAlgAut_action σ D.val))

namespace WeilDatum

/-- Transport of divisorial data by a field automorphism. -/
abbrev galSmul (d : WeilDatum K F n) := d.transport (ofAlgAut σ)

theorem galSmul_pairing (d : WeilDatum K F n) : (d.galSmul σ).pairing = d.pairing :=
  d.transport_pairing (ofAlgAut σ)

variable [NeZero n] [HasPrincipalDivisors K F]

theorem coe_classLeft_galSmul (d : WeilDatum K F n) :
    (d.galSmul σ).classLeft.val = σ • d.classLeft.val :=
  Pic0.ofAlgAut_action σ d.classLeft.val

theorem coe_classRight_galSmul (d : WeilDatum K F n) :
    (d.galSmul σ).classRight.val = σ • d.classRight.val :=
  Pic0.ofAlgAut_action σ d.classRight.val

end WeilDatum

end OrdinaryAction

theorem Divisor.evalFun_one (D : Divisor K F) : Divisor.evalFun (1 : F) D = 1 := by
  simp only [Divisor.evalFun_def, Place.evalAt_one, one_zpow, Finset.prod_const_one]

namespace WeilDatum

/-- The quotient of the opposite evaluations is the evaluation on
the difference, which reciprocity identifies with the correction factor. -/
theorem pairing_eq_of_addPrincipalLeft (hrec : WeilReciprocity K F)
    (d d' : WeilDatum K F n) {E : Divisor K F} {h : F} (hh : h ≠ 0)
    (hE : ∀ v : Place K F, E v = v.ord h)
    (hD₁ : d'.D₁ = d.D₁ + E) (hD₂ : d'.D₂ = d.D₂)
    (hf₁ : d'.f₁ = d.f₁ * h ^ (n : ℤ)) (hf₂ : d'.f₂ = d.f₂) :
    d'.pairing = d.pairing := by
  classical
  have delta : E = d'.D₁ - d.D₁ := by rw [hD₁, add_sub_cancel_left]
  have split (v : Place K F) (hv : v ∈ E.support) : v.IsRational := by
    rw [delta] at hv
    exact (Finset.mem_union.mp (Finsupp.support_sub hv)).elim (d'.left.split v) (d.left.split v)
  have regular (v : Place K F) (hv : v ∈ d.D₂.support) : v.ord h = 0 := by
    have old := Finset.disjoint_left.mp d.apart.symm hv
    have new := Finset.disjoint_left.mp d'.apart.symm (show v ∈ d'.D₂.support by rwa [hD₂])
    rw [← hE, delta, sub_apply, Finsupp.notMem_support_iff.mp new,
      Finsupp.notMem_support_iff.mp old, sub_self]
  have recip : Divisor.evalFun h d.D₂ ^ (n : ℤ) = Divisor.evalFun d.f₂ E := by
    rw [← Divisor.evalFun_zsmul_divisor]
    refine hrec h d.f₂ E ((n : ℤ) • d.D₂) hh d.f₂_ne_zero hE
      (fun v => by rw [smul_apply, smul_eq_mul, d.ord_f₂]) ?_ split
      (fun v hv => d.right.split v (Divisor.support_smul_subset _ _ hv))
    intro v
    by_cases hv : v ∈ d.D₂.support
    · exact Or.inl (regular v hv)
    exact Or.inr (d.right.regular v hv)
  have fresh (v : Place K F) (hv : v ∈ d'.D₁.support) : v.evalAt d.f₂ ≠ 0 := by
    rw [← hf₂]
    exact d'.evalAt_f₂_ne_zero hv
  have factor : Divisor.evalFun d.f₂ E =
      Divisor.evalFun d.f₂ d'.D₁ / Divisor.evalFun d.f₂ d.D₁ := by
    rw [delta]
    exact Divisor.evalFun_sub_of_forall_ne_zero _ fresh (fun _ hv => d.evalAt_f₂_ne_zero hv)
  have mem (v : Place K F) (hv : v ∈ d.D₂.support) : h ^ (n : ℤ) ∈ v.toValuationSubring :=
    v.mem_of_ord_nonneg (zpow_ne_zero _ hh) (by rw [Place.ord_zpow, regular v hv, mul_zero])
  rw [pairing, pairing, hf₁, hf₂, hD₂,
    Divisor.evalFun_mul_of_forall_mem d.right.split d.regularLeft mem,
    Divisor.evalFun_zpow_left_of_ord_eq_zero hh _ d.right.split regular, recip, factor,
    ← mul_div_assoc, mul_comm (Divisor.evalFun d.f₁ d.D₂), mul_div_assoc,
    mul_div_cancel_left₀ _ (Divisor.evalFun_ne_zero fresh)]

end WeilDatum

variable (K F) in
/-- A torsion class can be represented by a split divisor off a finite set. -/
abbrev MovesTorsion (n : ℕ) : Prop :=
  ∀ (x : Pic0.torsion K F n) (S : Finset (Place K F)),
    ∃ D : Divisor.degZero (K := K) (F := F),
      Pic0.mk D = x.val ∧ (∀ v ∈ D.val.support, v.IsRational) ∧
      ∀ v ∈ D.val.support, v ∉ S

variable [NeZero n] [HasPrincipalDivisors K F]

variable (K F) in
/-- Moving and independence of representatives for the Weil pairing. -/
structure DivisorialWeilPairingData (n : ℕ) [NeZero n] [HasPrincipalDivisors K F] where
  /-- Torsion classes admit representatives with disjoint support. -/
  move : MovesTorsion K F n
  /-- The pairing depends only on the two divisor classes. -/
  descends : ∀ a b : WeilDatum K F n, a.classLeft = b.classLeft →
    a.classRight = b.classRight → a.pairing = b.pairing

namespace DivisorialWeilPairingData

private theorem representative (move : MovesTorsion K F n) (x : Pic0.torsion K F n)
    (S : Finset (Place K F)) :
    ∃ a : WeilRepresentative K F n, a.point = x ∧ Disjoint a.divisor.support S := by
  obtain ⟨D, hx, split, avoid⟩ := move x S
  obtain ⟨f, hf, ord⟩ := Pic0.torsion.exists_forall_ord_eq_mul x D hx
  exact ⟨⟨D.val, Units.mk0 f hf, ord, split⟩, Subtype.ext hx,
    Finset.disjoint_left.mpr fun {v} => avoid v⟩

theorem exists_datum_of_moving (move : MovesTorsion K F n) (x y : Pic0.torsion K F n) :
    ∃ d : WeilDatum K F n, d.classLeft = x ∧ d.classRight = y := by
  obtain ⟨b, hb, _⟩ := representative move y ∅
  obtain ⟨a, ha, sep⟩ := representative move x b.divisor.support
  exact ⟨⟨a, b, sep⟩, ha, hb⟩

variable (e : DivisorialWeilPairingData K F n)

include e in
theorem exists_datum (x y : Pic0.torsion K F n) :
    ∃ d : WeilDatum K F n, d.classLeft = x ∧ d.classRight = y :=
  exists_datum_of_moving e.move x y

/-- The Weil pairing evaluated using disjoint representatives. -/
def pair (x y : Pic0.torsion K F n) : K :=
  (e.exists_datum x y).choose.pairing

theorem compatible (d : WeilDatum K F n) : e.pair d.classLeft d.classRight = d.pairing :=
  let spec := (e.exists_datum d.classLeft d.classRight).choose_spec
  e.descends _ d spec.1 spec.2

theorem pair_ne_zero (x y : Pic0.torsion K F n) : e.pair x y ≠ 0 :=
  (e.exists_datum x y).choose.pairing_ne_zero

theorem pair_semilinearSmul (g : SemilinearAut K F) (x y : Pic0.torsion K F n) :
    e.pair (g • x) (g • y) = SemilinearAut.baseAut g (e.pair x y) := by
  obtain ⟨d, rfl, rfl⟩ := e.exists_datum x y
  have natural : e.pair (g • d.classLeft) (g • d.classRight) =
      e.pair (d.transport g).classLeft (d.transport g).classRight :=
    congrArg₂ e.pair (d.left.point_transport g).symm (d.right.point_transport g).symm
  rw [natural, e.compatible, e.compatible, d.transport_pairing]

theorem pair_smul (σ : F ≃ₐ[K] F) (x y : Pic0.torsion K F n) :
    e.pair ⟨σ • x.val, Pic0.smul_mem_torsion σ x.property⟩
      ⟨σ • y.val, Pic0.smul_mem_torsion σ y.property⟩ = e.pair x y := by
  have eq (z : Pic0.torsion K F n) :
      (⟨σ • z.val, Pic0.smul_mem_torsion σ z.property⟩ : Pic0.torsion K F n) =
        SemilinearAut.ofAlgAut σ • z := Subtype.ext (Pic0.ofAlgAut_action σ z.val).symm
  rw [eq, eq]
  exact e.pair_semilinearSmul (SemilinearAut.ofAlgAut σ) x y

include e in
theorem exists_datum_pair (x x' y : Pic0.torsion K F n) :
    ∃ d d' : WeilDatum K F n, d.D₂ = d'.D₂ ∧ d.f₂ = d'.f₂ ∧
      d.classLeft = x ∧ d'.classLeft = x' ∧ d.classRight = y ∧ d'.classRight = y := by
  obtain ⟨b, hb, _⟩ := representative e.move y ∅
  obtain ⟨a, ha, h⟩ := representative e.move x b.divisor.support
  obtain ⟨c, hc, k⟩ := representative e.move x' b.divisor.support
  exact ⟨⟨a, b, h⟩, ⟨c, b, k⟩, rfl, rfl, ha, hc, hb, hb⟩

theorem pair_add_left (x x' y : Pic0.torsion K F n) :
    e.pair (x + x') y = e.pair x y * e.pair x' y := by
  obtain ⟨d, b, h, k, rfl, rfl, rfl, same⟩ := e.exists_datum_pair x x' y
  calc
    _ = (d.addLeft b h k).pairing := by
      rw [← e.compatible, WeilDatum.classLeft_addLeft, WeilDatum.classRight_addLeft]
    _ = _ := (d.addLeft_pairing b h k).trans (congrArg₂ (· * ·)
      (e.compatible d).symm ((e.compatible b).symm.trans (congrArg (e.pair b.classLeft) same)))

theorem pair_swap_eq_inv (x y : Pic0.torsion K F n) : e.pair y x = (e.pair x y)⁻¹ := by
  obtain ⟨d, rfl, rfl⟩ := e.exists_datum x y
  exact (e.compatible d.symm).trans (d.symm_pairing.trans (congrArg Inv.inv (e.compatible d).symm))

theorem pair_mul_pair_swap (x y : Pic0.torsion K F n) : e.pair x y * e.pair y x = 1 := by
  rw [e.pair_swap_eq_inv x y, mul_inv_cancel₀ (e.pair_ne_zero x y)]

theorem pair_zero_left (y : Pic0.torsion K F n) : e.pair 0 y = 1 := by
  apply mul_left_cancel₀ (e.pair_ne_zero 0 y)
  rw [← e.pair_add_left, zero_add, mul_one]

theorem pair_zero_right (x : Pic0.torsion K F n) : e.pair x 0 = 1 := by
  rw [e.pair_swap_eq_inv 0 x, e.pair_zero_left, inv_one]

theorem pair_add_right (x y z : Pic0.torsion K F n) :
    e.pair x (y + z) = e.pair x y * e.pair x z := by
  rw [e.pair_swap_eq_inv (y + z) x, e.pair_add_left, mul_inv,
    ← e.pair_swap_eq_inv y x, ← e.pair_swap_eq_inv z x]

/-- The character obtained by fixing the left argument. -/
def toChar (x : Pic0.torsion K F n) : HomPic0Gm K F n :=
  ⟨e.pair x, e.pair_zero_right x, e.pair_add_right x⟩

@[simp] theorem toChar_apply (x y : Pic0.torsion K F n) : e.toChar x y = e.pair x y := rfl

theorem pair_pow_eq_one (x y : Pic0.torsion K F n) : e.pair x y ^ n = 1 :=
  HomPic0Gm.apply_pow_eq_one (e.toChar x) y

theorem pair_self_eq_one (hodd : Odd n) (x : Pic0.torsion K F n) : e.pair x x = 1 := by
  obtain ⟨k, hk⟩ := hodd
  have onDiagonal := e.pair_pow_eq_one x x
  rw [show e.pair x x ^ n = _ from congrArg (e.pair x x ^ ·) hk] at onDiagonal
  rwa [pow_succ, pow_mul, pow_two, e.pair_mul_pair_swap, one_pow, one_mul] at onDiagonal

/-- The homomorphism into the character group. -/
def toHom : Pic0.torsion K F n →+ Additive (HomPic0Gm K F n) where
  toFun x := Additive.ofMul (e.toChar x)
  map_zero' := by
    apply Additive.toMul.injective
    ext y
    exact e.pair_zero_left y
  map_add' x y := by
    apply Additive.toMul.injective
    ext z
    exact e.pair_add_left x y z

@[simp] theorem toHom_apply_apply (x y : Pic0.torsion K F n) :
    (Additive.toMul (e.toHom x)) y = e.pair x y := rfl

/-- The pairing identifies torsion with its character group. -/
def Perfect : Prop := Function.Bijective e.toHom

/-- The perfect pairing induced by these divisorial data. -/
def toWeilPairingData (h : e.Perfect) : WeilPairingData K F n := ⟨e.toHom, h⟩

theorem toWeilPairingData_eval (h : e.Perfect) (x y : Pic0.torsion K F n) :
    (e.toWeilPairingData h).eval x y = e.pair x y := rfl

end DivisorialWeilPairingData

variable (K F) in
/-- Existence of a perfect pairing arising from divisors. -/
def ExistsPerfectDivisorialWeilPairing (n : ℕ) [NeZero n] : Prop :=
  ∃ e : DivisorialWeilPairingData K F n, e.Perfect

theorem nonempty_weilPairingData_of_existsPerfectDivisorialWeilPairing
    (h : ExistsPerfectDivisorialWeilPairing K F n) : Nonempty (WeilPairingData K F n) :=
  h.elim fun e he => ⟨e.toWeilPairingData he⟩

end AlgebraicCurve

end
