/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.Algebra.Group.Action.Units

/-!
# The principal divisor homomorphism and its constant kernel

The actual orders of a nonzero function define an equivariant homomorphism.
Its image is precisely the principal divisors; when constants are the base,
its kernel consists precisely of the base-field units.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F]

/-- The unique degree-zero representative of all orders, including those of zero. -/
noncomputable def divOf (f : F) : Divisor K F :=
  (HasPrincipalDivisors.existsUnique_orderDivisor (K := K) f).exists.choose.val

theorem divOf_coeff (f : F) (v : Place K F) : divOf f v = v.ord f :=
  (HasPrincipalDivisors.existsUnique_orderDivisor (K := K) f).exists.choose_spec v

theorem degree_divOf (f : F) :
    Divisor.degree (divOf (K := K) f) = 0 :=
  mem_degZero.mp (HasPrincipalDivisors.existsUnique_orderDivisor (K := K) f).exists.choose.property

@[simp] theorem divOf_zero : divOf (K := K) (0 : F) = 0 :=
  Finsupp.ext fun v => (divOf_coeff 0 v).trans v.ord_zero

theorem divOf_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    divOf (K := K) (f * g) = divOf f + divOf g := by
  apply Finsupp.ext
  intro v
  rw [add_apply, divOf_coeff, divOf_coeff, divOf_coeff, v.ord_mul hf hg]

/-- Restrict the total order divisor to units to obtain an additive map. -/
def principalHom : Additive Fˣ →+ Divisor K F where
  toFun x := divOf (x.toMul : F)
  map_zero' := Finsupp.ext fun v => (divOf_coeff (1 : F) v).trans v.ord_one
  map_add' x y := divOf_mul x.toMul.ne_zero y.toMul.ne_zero

theorem principalHom_apply (x : Additive Fˣ) (v : Place K F) :
    principalHom (K := K) x v = v.ord (x.toMul : F) :=
  divOf_coeff (x.toMul : F) v

theorem degree_principalHom (x : Additive Fˣ) :
    degree (principalHom (K := K) x) = 0 :=
  degree_divOf (x.toMul : F)

theorem divOf_apply {f : F} (hf : f ≠ 0) (v : Place K F) :
    divOf f v = v.ord f :=
  principalHom_apply (Additive.ofMul (Units.mk0 f hf)) v

theorem divOf_mem_principal {f : F} (hf : f ≠ 0) :
    divOf (K := K) f ∈ Divisor.principal :=
  mem_principal.mpr ⟨f, hf, divOf_coeff f⟩

theorem isPrincipal_iff_eq_divOf {D : Divisor K F} :
    D.IsPrincipal ↔ ∃ f : F, f ≠ 0 ∧ D = divOf f := by
  unfold IsPrincipal
  refine exists_congr fun f => and_congr_right fun _ => ?_
  exact ⟨fun h => Finsupp.ext fun v => (h v).trans (divOf_coeff f v).symm,
    fun h v => by rw [h, divOf_coeff]⟩

theorem mem_principal_iff_eq_divOf {D : Divisor K F} :
    D ∈ Divisor.principal ↔ ∃ f : F, f ≠ 0 ∧ D = divOf f :=
  mem_principal.trans isPrincipal_iff_eq_divOf

theorem divOf_zpow (f : F) (n : ℤ) : divOf (K := K) (f ^ n) = n • divOf f := by
  apply Finsupp.ext
  intro v
  rw [show (n • divOf (K := K) f) v = n • divOf (K := K) f v from rfl,
    divOf_coeff, divOf_coeff, v.ord_zpow, smul_eq_mul]

theorem divOf_inv (f : F) :
    divOf (K := K) f⁻¹ = -divOf f := by
  simpa only [zpow_neg_one, neg_one_smul] using divOf_zpow (K := K) f (-1)

theorem divOf_pow (f : F) (n : ℕ) :
    divOf (K := K) (f ^ n) = (n : ℤ) • divOf f := by
  simpa only [zpow_natCast, natCast_zsmul] using divOf_zpow (K := K) f (n : ℤ)

theorem divOf_smul_const {c : K} (hc : c ≠ 0) (f : F) :
    divOf (K := K) (c • f) = divOf f := by
  apply Finsupp.ext
  intro v
  rw [divOf_coeff, divOf_coeff, v.ord_smul_of_ne_zero hc]

theorem divOf_algebraMap (c : K) :
    divOf (K := K) (algebraMap K F c) = 0 :=
  Finsupp.ext fun v => (divOf_coeff (algebraMap K F c) v).trans (v.ord_algebraMap c)

/-- The range of the principal divisor homomorphism is the actual principal subgroup. -/
theorem range_principalHom : (principalHom (K := K) (F := F)).range = principal := by
  ext D
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.toMul : F), x.toMul.ne_zero, principalHom_apply x⟩
  · rintro ⟨f, hf, hD⟩
    refine ⟨Additive.ofMul (Units.mk0 f hf), ?_⟩
    ext v
    exact (principalHom_apply _ v).trans (hD v).symm

/-- Base-field units have zero principal divisor. -/
theorem principalHom_algebraMap (c : Kˣ) :
    principalHom (K := K) (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom c)) = 0 := by
  ext v
  rw [principalHom_apply]
  exact v.ord_algebraMap (c : K)

/-- When constants are the base, zero principal divisor means a constant unit. -/
theorem principalHom_eq_zero_iff (hC : ConstantsAreBase K F) (x : Additive Fˣ) :
    principalHom (K := K) x = 0 ↔
      ∃ c : Kˣ, Units.map (algebraMap K F).toMonoidHom c = x.toMul := by
  constructor
  · intro hx
    have hmem : (x.toMul : F) ∈ LSpace (0 : Divisor K F) := by
      apply mem_lSpace_iff_ord.mpr
      right
      intro v
      have hv := congrArg (fun D : Divisor K F => D v) hx
      rw [principalHom_apply] at hv
      change v.ord (x.toMul : F) = 0 at hv
      rw [hv, zero_apply, neg_zero]
    rw [hC] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := by
      intro hzero
      apply x.toMul.ne_zero
      rw [← hc, hzero, map_zero]
    refine ⟨Units.mk0 c hc0, ?_⟩
    apply Units.ext
    exact hc
  · rintro ⟨c, hc⟩
    exact congrArg (fun u : Fˣ => principalHom (K := K) (Additive.ofMul u)) hc ▸
      principalHom_algebraMap c

attribute [local instance] Units.mulDistribMulActionRight
  SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor

/-- The principal divisor homomorphism respects actual semilinear automorphisms. -/
theorem principalHom_smul (g : SemilinearAut K F) (x : Additive Fˣ) :
    principalHom (K := K) (Additive.ofMul (g • x.toMul)) = g • principalHom x := by
  ext w
  rw [principalHom_apply, SemilinearAut.divisor_smul_apply, principalHom_apply]
  have h := SemilinearAut.ord_smul g (g⁻¹ • w) (x.toMul : F)
  rw [smul_inv_smul] at h
  exact h

end AlgebraicCurve.Divisor
