/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NormSamples
public import Nyll.NeukirchUchida.Horizontal.NormValue
public import Nyll.NeukirchUchida.Horizontal.NormClasses

/-!
# Norms of systems of power classes

Each conjugate can use a different representative that is a unit at the
chosen place. Their product and the prescribed norm representative differ
by a power in one common finite extension. This also works at ramified
places.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Module IsLocalRing KummerMap

variable (R : Type*) {F E : Type*} [Field R] [Field F] [Field E]

variable [Algebra R F] [Algebra R E] {I : Type*} [Fintype I] (σ : I → F →+* E)
    (hσ : ∀ x : F, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x)

include hσ in
private theorem prod_classes {n : ℕ} {q : Classes n F} {y : I → Fˣ} {r : Rˣ}
    (hy : ∀ i, q = classOf n (y i)) (hr : classNorm R n q = classOf n r) :
    ∃ b : E, b ^ n = (∏ i, σ i (y i)) / algebraMap R E r := by
  obtain ⟨x, rfl⟩ := classOf_surjective n q
  rw [classNorm_classOf] at hr
  obtain ⟨c, hc⟩ := QuotientGroup.eq_iff_div_mem.mp hr
  have he (i : I) : ∃ a : F, (y i : F) = a ^ n * (x : F) := by
    obtain ⟨a, ha⟩ := QuotientGroup.eq_iff_div_mem.mp (hy i).symm
    refine ⟨a, ?_⟩
    rw [← Units.val_pow_eq_pow_val, show a ^ n = _ from ha, Units.val_div_eq_div_val,
      div_mul_cancel₀ _ x.ne_zero]
  choose a ha using he
  have hc' : (c : R) ^ n = Algebra.norm R (x : F) / (r : R) := by
    rw [← Units.val_pow_eq_pow_val, show c ^ n = _ from hc, Units.val_div_eq_div_val]
    rfl
  refine ⟨(∏ i, σ i (a i)) * algebraMap R E c, ?_⟩
  simp_rw [ha, map_mul, map_pow]
  rw [Finset.prod_mul_distrib, ← hσ, Finset.prod_pow, mul_pow, ← map_pow, hc', map_div₀,
    mul_div_assoc]

include hσ in
/-- The prescribed residue of a norm is the product over every embedding,
including repeated specializations. -/
theorem evaluatesAt_norm {p : ∀ n : ℕ, n ≠ 0 → Classes n F}
    {V : ValuationSubring E} {z : I → ResidueField V} (hz : ∀ i, UnitValue p (σ i) V (z i)) :
    EvaluatesAt (normClasses R p) V (∏ i, z i) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hz i).1, ?_⟩
  intro n hn r b hb hu hr
  choose y hy a ha hunit w hw using fun i ↦ (hz i).2 n hn
  obtain ⟨u, hu'⟩ := prod_classes R σ hσ hy hr
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hc' : (c : E) = (b : E)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (congrArg V.subtype hc)).symm
  have hc'' : residue V c = (residue V b)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← map_mul, hc, map_one])).symm
  have he : u ^ n = V.subtype ((∏ i, a i) * c) := by
    rw [map_mul, map_prod, hu', div_eq_mul_inv]
    change _ = (∏ i, (a i : E)) * (c : E)
    simp_rw [ha, hc', hb]
  obtain ⟨v, hv⟩ := residue_pow (V := V) (a := (∏ i, a i) * c) hn he
  refine ⟨(∏ i, w i) * v, ?_⟩
  rw [mul_pow, ← Finset.prod_pow, hv, map_mul, map_prod, hc'']
  simp_rw [hw, Finset.prod_div_distrib]
  have hne : (∏ i, residue V (a i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun i _ ↦ (residue_ne_zero_iff_isUnit _).mpr (hunit i)
  rw [← mul_assoc, div_mul_cancel₀ _ hne, div_eq_mul_inv]

end Nyll.NeukirchUchida.Horizontal
