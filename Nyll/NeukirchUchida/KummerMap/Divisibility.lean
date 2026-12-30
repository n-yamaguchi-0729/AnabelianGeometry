/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Equiv

/-!
# Changing the exponent of a Kummer class

For `m ∣ n`, the coefficient isomorphism restricts to the smaller group of
roots of unity. The corresponding Kummer isomorphisms commute with the
canonical maps from classes modulo `n`-th powers to classes modulo `m`-th powers.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {F K L A B : Type*} [Field F] [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {m n : ℕ}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

/-- Reduce a power class to a divisor of the exponent. -/
def reduce (d : m ∣ n) : Classes n F →* Classes m F :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨k, hk⟩ := d
    refine ⟨a ^ k, ?_⟩
    change (a ^ k) ^ m = a ^ n
    rw [← pow_mul, mul_comm, hk])

@[simp]
theorem reduce_classOf (d : m ∣ n) (a : Fˣ) :
    reduce d (classOf n a) = classOf m a := rfl

/-- The inclusion of roots of unity for a divisor of the exponent. -/
def incl (d : m ∣ n) : rootsOfUnity m F →* rootsOfUnity n F :=
  Subgroup.inclusion (rootsOfUnity_le_of_dvd d)

/-- The restriction of the coefficient map to the smaller roots of unity. -/
def cutHom (d : m ∣ n) (χ : rootsOfUnity n B ≃* rootsOfUnity n A) :
    rootsOfUnity m B →* rootsOfUnity m A where
  toFun ζ := ⟨(χ (incl d ζ)).val, by
    rw [mem_rootsOfUnity, ← Subgroup.coe_pow, ← map_pow]
    have h : (incl d ζ) ^ m = 1 := Subtype.ext ((mem_rootsOfUnity _ _).mp ζ.property)
    rw [h, map_one]
    rfl⟩
  map_one' := Subtype.ext (congrArg (fun z : rootsOfUnity n A ↦ z.val) (map_one χ))
  map_mul' a b := by
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity n A ↦ z.val) (map_mul χ (incl d a) (incl d b))

/-- Restrict a coefficient isomorphism to roots of smaller order. -/
def cut (d : m ∣ n) (χ : rootsOfUnity n B ≃* rootsOfUnity n A) :
    rootsOfUnity m B ≃* rootsOfUnity m A where
  toFun := cutHom d χ
  invFun := cutHom d χ.symm
  left_inv ζ := by
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity n B ↦ z.val) (χ.symm_apply_apply (incl d ζ))
  right_inv ζ := by
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity n A ↦ z.val) (χ.apply_symm_apply (incl d ζ))
  map_mul' := map_mul _

/-- Equivariance descends along divisibility without another choice of coefficients. -/
theorem Equivariant.cut (hχ : Equivariant φ H χ) (d : m ∣ n) :
    Equivariant φ H (cut d χ) := by
  intro g hg ζ
  exact Subtype.ext (congrArg (fun z : rootsOfUnity n A ↦ z.val) (hχ g hg (incl d ζ)))

/-- Taking the `n/m`-th powers of the radicals witnesses the lower correspondence. -/
theorem Rel.cut {x : B} {y : A} (h : Rel φ H χ x y) (d : m ∣ n) :
    Rel φ H (cut d χ) x y := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  obtain ⟨k, hk⟩ := d
  have hkm : k * m = n := (mul_comm k m).trans hk.symm
  refine ⟨u ^ k, v ^ k, by rw [← pow_mul, hkm, hu], by rw [← pow_mul, hkm, hv],
    fun g hg ↦ ?_⟩
  obtain ⟨ζ, h₁, h₂⟩ := hp g hg
  let ξ : rootsOfUnity m B := ⟨ζ.val ^ k, by
    rw [mem_rootsOfUnity, ← pow_mul, hkm]
    exact ζ.property⟩
  refine ⟨ξ, ?_, ?_⟩
  · change φ g _ = (ζ ^ k).val.val * _
    rw [map_pow, h₁, mul_pow, rootsOfUnity.coe_pow]
  · change g _ = (χ (ζ ^ k)).val.val * _
    rw [map_pow, h₂, mul_pow, map_pow, rootsOfUnity.coe_pow]

/-- The power-class isomorphism commutes with reduction of the exponent. -/
theorem Equivariant.reduce_equiv [IsGalois K A] [IsGalois L B]
    [IsAlgClosure K A] [IsAlgClosure L B]
    [NeZero m] [NeZero n] (hχ : Equivariant φ H χ) (d : m ∣ n)
    (x : Classes n (imageFixedField φ H)) :
    reduce d (hχ.equiv x) = (hχ.cut d).equiv (reduce d x) := by
  obtain ⟨a, rfl⟩ := classOf_surjective n x
  obtain ⟨b, h⟩ := hχ.exists_unit a
  rw [(hχ.equiv_apply_iff a b).mpr h, reduce_classOf, reduce_classOf]
  exact ((hχ.cut d).equiv_apply_iff a b).mpr (h.cut d) |>.symm

end Nyll.NeukirchUchida.KummerMap
