/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.WeilPairing.Datum
public import Nyll.JacobianVarieties.Pic0.TorsionOrdEqMul
public import Nyll.JacobianVarieties.Pic0.BaseChange
public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearEvaluation
public import Nyll.AlgebraicCurves.Divisors.Evaluation

/-! # Torsion classes and evaluation of a single representative -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

namespace WeilRepresentative

variable (a : WeilRepresentative K F n)

theorem principal : Divisor.IsPrincipal ((n : ℤ) • a.divisor) := by
  refine ⟨a.witness, a.witness.ne_zero, fun v => ?_⟩
  rw [a.orders, smul_apply, smul_eq_mul]

theorem degree [HasPrincipalDivisors K F] (hn : n ≠ 0) :
    Divisor.degree a.divisor = 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : ℤ) ≠ 0)
  rw [mul_zero, ← smul_eq_mul, ← map_zsmul]
  exact Divisor.degree_eq_zero_of_isPrincipal a.principal

/-- The degree-zero divisor of the representative. -/
def asDivisor [NeZero n] [HasPrincipalDivisors K F] : Divisor.degZero (K := K) (F := F) :=
  ⟨a.divisor, Divisor.mem_degZero.mpr (a.degree (NeZero.ne n))⟩

/-- The torsion class represented by this divisor. -/
def point [NeZero n] [HasPrincipalDivisors K F] : Pic0.torsion K F n :=
  ⟨Pic0.mk a.asDivisor, Pic0.mem_torsion.mpr (by
    rw [Pic0.zsmul_mk, Pic0.mk_eq_zero_iff]
    exact a.principal)⟩

/-- Transport the data along a semilinear automorphism. -/
def transport (g : SemilinearAut K F) : WeilRepresentative K F n where
  divisor := g • a.divisor
  witness := Units.mk0 (g • (a.witness : F))
    ((_root_.map_ne_zero (SemilinearAut.toRingAut g)).mpr a.witness.ne_zero)
  orders w := by
    obtain ⟨v, rfl⟩ := MulAction.surjective g w
    change (g • v).ord (g • (a.witness : F)) = _
    rw [SemilinearAut.ord_smul, SemilinearAut.divisor_smul_apply_smul, a.orders]
  split := SemilinearAut.isRational_support_smul g a.divisor a.split

theorem point_transport [NeZero n] [HasPrincipalDivisors K F] (g : SemilinearAut K F) :
    (a.transport g).point = g • a.point := Subtype.ext rfl

end WeilRepresentative

namespace WeilDatum

variable (d : WeilDatum K F n)

theorem isPrincipal_smul_right : Divisor.IsPrincipal ((n : ℤ) • d.D₂) := d.right.principal

theorem degree_D₁_eq_zero [HasPrincipalDivisors K F] (hn : n ≠ 0) :
    Divisor.degree d.D₁ = 0 := d.left.degree hn

theorem degree_D₂_eq_zero [HasPrincipalDivisors K F] (hn : n ≠ 0) :
    Divisor.degree d.D₂ = 0 := d.right.degree hn

theorem mk_mem_torsion (D : Divisor.degZero (K := K) (F := F))
    (h : Divisor.IsPrincipal ((n : ℤ) • D.val)) : Pic0.mk D ∈ Pic0.torsion K F n := by
  rw [Pic0.mem_torsion, Pic0.zsmul_mk, Pic0.mk_eq_zero_iff]
  exact h

section Classes

variable [NeZero n] [HasPrincipalDivisors K F]

/-- The left degree-zero divisor. -/
abbrev degZeroLeft := d.left.asDivisor
/-- The right degree-zero divisor. -/
abbrev degZeroRight := d.right.asDivisor
/-- The left torsion class. -/
abbrev classLeft := d.left.point
/-- The right torsion class. -/
abbrev classRight := d.right.point

@[simp] theorem coe_degZeroLeft : d.degZeroLeft.val = d.D₁ := rfl
@[simp] theorem coe_degZeroRight : d.degZeroRight.val = d.D₂ := rfl
@[simp] theorem coe_classLeft : d.classLeft.val = Pic0.mk d.degZeroLeft := rfl
@[simp] theorem coe_classRight : d.classRight.val = Pic0.mk d.degZeroRight := rfl

theorem classLeft_symm : d.symm.classLeft = d.classRight := rfl
theorem classLeft_addLeft (b : WeilDatum K F n) (h : d.D₂ = b.D₂) (k : d.f₂ = b.f₂) :
    (d.addLeft b h k).classLeft = d.classLeft + b.classLeft :=
  Subtype.ext (Pic0.mk_add d.degZeroLeft b.degZeroLeft)

theorem classRight_addLeft (b : WeilDatum K F n) (h : d.D₂ = b.D₂) (k : d.f₂ = b.f₂) :
    (d.addLeft b h k).classRight = d.classRight := rfl

end Classes

theorem ord_f₁_eq_zero_of_mem_support {v : Place K F} (hv : v ∈ d.D₂.support) :
    v.ord d.f₁ = 0 := d.left.regular v (Finset.disjoint_left.mp d.apart.symm hv)

theorem ord_f₂_eq_zero_of_mem_support {v : Place K F} (hv : v ∈ d.D₁.support) :
    v.ord d.f₂ = 0 := d.symm.ord_f₁_eq_zero_of_mem_support hv

theorem rational_of_mem_support_left {v : Place K F} (hv : v ∈ d.D₁.support) :
    v.IsRational := d.left.split v hv

theorem rational_of_mem_support_right {v : Place K F} (hv : v ∈ d.D₂.support) :
    v.IsRational := d.right.split v hv

theorem evalAt_f₁_ne_zero {v : Place K F} (hv : v ∈ d.D₂.support) :
    v.evalAt d.f₁ ≠ 0 :=
  v.evalAt_ne_zero (d.right.split v hv) d.f₁_ne_zero (d.ord_f₁_eq_zero_of_mem_support hv)

theorem evalAt_f₂_ne_zero {v : Place K F} (hv : v ∈ d.D₁.support) :
    v.evalAt d.f₂ ≠ 0 := d.symm.evalAt_f₁_ne_zero hv

theorem evalFun_f₁_ne_zero : Divisor.evalFun d.f₁ d.D₂ ≠ 0 := d.cross.ne_zero

theorem evalFun_f₂_ne_zero : Divisor.evalFun d.f₂ d.D₁ ≠ 0 := d.symm.cross.ne_zero

theorem evalFun_f₁_pow :
    Divisor.evalFun d.f₁ d.D₂ ^ n = Divisor.evalFun d.f₁ ((n : ℤ) • d.D₂) :=
  (Divisor.evalFun_natCast_smul_divisor d.f₁ d.D₂ n).symm

theorem evalFun_f₂_pow :
    Divisor.evalFun d.f₂ d.D₁ ^ n = Divisor.evalFun d.f₂ ((n : ℤ) • d.D₁) :=
  d.symm.evalFun_f₁_pow

theorem pairing_mul_symm_pairing : d.pairing * d.symm.pairing = 1 :=
  by rw [d.symm_pairing, mul_inv_cancel₀ d.pairing_ne_zero]

theorem regularLeft (v : Place K F) (hv : v ∈ d.D₂.support) : d.f₁ ∈ v.toValuationSubring :=
  v.mem_of_ord_nonneg d.f₁_ne_zero (d.ord_f₁_eq_zero_of_mem_support hv).ge

theorem addLeft_pairing (b : WeilDatum K F n) (h : d.D₂ = b.D₂) (k : d.f₂ = b.f₂) :
    (d.addLeft b h k).pairing = d.pairing * b.pairing := by
  have onRight (v : Place K F) (hv : v ∈ d.D₂.support) : b.f₁ ∈ v.toValuationSubring :=
    b.regularLeft v (h ▸ hv)
  have onLeft (v : Place K F) (hv : v ∈ b.D₁.support) : v.evalAt d.f₂ ≠ 0 :=
    k.symm ▸ b.evalAt_f₂_ne_zero hv
  change Divisor.evalFun (d.f₁ * b.f₁) d.D₂ / Divisor.evalFun d.f₂ (d.D₁ + b.D₁) = _
  rw [Divisor.evalFun_mul_of_forall_mem d.right.split d.regularLeft onRight,
    Divisor.evalFun_add_of_forall_ne_zero _ (fun _ hv => d.evalAt_f₂_ne_zero hv) onLeft,
    ← div_mul_div_comm]
  exact congrArg (d.pairing * ·) (by
    change Divisor.evalFun b.f₁ d.D₂ / Divisor.evalFun d.f₂ b.D₁ = _
    rw [h, k]
    rfl)

/-- Transport the data along a semilinear automorphism. -/
def transport (g : SemilinearAut K F) : WeilDatum K F n := by
  refine ⟨d.left.transport g, d.right.transport g, Finset.disjoint_left.mpr ?_⟩
  intro w
  change w ∈ (g • d.D₁).support → w ∉ (g • d.D₂).support
  simp only [Finsupp.mem_support_iff, SemilinearAut.divisor_smul_apply]
  exact fun h h' => Finset.disjoint_left.mp d.apart (Finsupp.mem_support_iff.mpr h)
    (Finsupp.mem_support_iff.mpr h')

theorem transport_cross (g : SemilinearAut K F) :
    ((d.transport g).cross : K) = SemilinearAut.baseAut g (d.cross : K) :=
  SemilinearAut.evalFun_smul g d.D₂ d.right.split d.regularLeft

theorem transport_pairing (g : SemilinearAut K F) :
    (d.transport g).pairing = SemilinearAut.baseAut g d.pairing :=
  (congrArg₂ (· / ·) (d.transport_cross g) (d.symm.transport_cross g)).trans
    (map_div₀ _ _ _).symm

end WeilDatum

end AlgebraicCurve

end
