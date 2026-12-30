/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorMatch
public import Nyll.NeukirchUchida.Horizontal.EvenAt
public import Nyll.NeukirchUchida.KummerMap.Squares

/-! # Transport and specialization of square classes on the ground fields -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A}

/-- Matching square classes at the whole group. The representatives live
in the ground fields. -/
def SquarePair (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A)
    (x : Kˣ) (y : Lˣ) : Prop :=
  Rel φ ⊤ χ (algebraMap L B y) (algebraMap K A x)

variable {x x' : Kˣ} {y y' : Lˣ}

theorem SquarePair.symm (h : SquarePair φ χ x y) : SquarePair φ.symm χ.symm y x := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  refine ⟨v, u, hv, hu, fun g _ ↦ ?_⟩
  obtain ⟨ζ, hf, hg⟩ := hp (φ.symm g) (by exact Subgroup.mem_top _)
  rw [φ.apply_symm_apply] at hf
  exact ⟨χ ζ, hg, by rw [χ.symm_apply_apply]; exact hf⟩

theorem SquarePair.div (h : SquarePair φ χ x y) (h' : SquarePair φ χ x' y') :
    SquarePair φ χ (x / x') (y / y') := by
  simp only [SquarePair, Units.val_div_eq_div_val, map_div₀]
  exact Rel.div h h'

theorem SquarePair.mul_sq (h : SquarePair φ χ x y) (a : Lˣ) :
    SquarePair φ χ x (y * a ^ 2) := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  refine ⟨u * algebraMap L B a, v, ?_, hv, fun g hg ↦ ?_⟩
  · rw [mul_pow, hu, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  obtain ⟨ζ, hf, he⟩ := hp g hg
  exact ⟨ζ, by rw [map_mul, (φ g).commutes, hf, mul_assoc], he⟩

theorem exists_squarePair_left [IsGalois K A] [IsGalois L B] [IsAlgClosure L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A) (y : Lˣ) :
    ∃ x : Kˣ, SquarePair φ χ x y := by
  have h : algebraMap L B y ∈ imageFixedField φ ⊤ :=
    (imageFixedField φ ⊤).algebraMap_mem _
  obtain ⟨a, ha, ha₀, he⟩ := (equivariant_two φ ⊤ χ).exists_rel h
    ((map_ne_zero _).mpr y.ne_zero)
  have hb : a ∈ (⊥ : IntermediateField K A) := by
    rw [← InfiniteGalois.fixedField_bot]
    exact ha
  obtain ⟨b, rfl⟩ := mem_bot.mp hb
  exact ⟨Units.mk0 b ((map_ne_zero _).mp ha₀), he⟩

theorem exists_squarePair_right [IsGalois K A] [IsGalois L B] [IsAlgClosure K A]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A) (x : Kˣ) :
    ∃ y : Lˣ, SquarePair φ χ x y := by
  obtain ⟨y, h⟩ := exists_squarePair_left φ.symm χ.symm x
  exact ⟨y, h.symm⟩

variable {U : ValuationSubring A} {W : ValuationSubring B}

/-- The reverse transport of inertia detects even values of the target
at every unit of the source. -/
theorem SquarePair.even [IsGalois K A] [IsGalois L B] [CharZero A]
    [CharZero (ResidueField U)] [CharZero (ResidueField W)]
    (h : SquarePair φ χ x y) (hi : SendsInertia φ.symm W U)
    (hx : x ∈ (U.comap (algebraMap K A)).unitGroup) :
    EvenAt (W.comap (algebraMap L B)) y := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  have hu₀ : u ≠ 0 := fun e ↦ (map_ne_zero _).mpr y.ne_zero
    (by rw [← hu, e, zero_pow two_ne_zero])
  have hv₀ : v ≠ 0 := fun e ↦ (map_ne_zero _).mpr x.ne_zero
    (by rw [← hv, e, zero_pow two_ne_zero])
  have hf := (inertia_fixes_iff_unit_rep K U x hv).mpr ⟨1, by rw [one_pow, mul_one]; exact hx⟩
  apply unit_rep_of_inertia L W y hu
  intro g hg
  obtain ⟨t, ht, he⟩ := hi _ hg
  have h' := (hp.fixed_iff hu₀ hv₀ (show t.val ∈ (⊤ : OpenSubgroup Gal(A/K)) from
    Subgroup.mem_top _)).mpr (hf _ ht)
  rwa [he, φ.apply_symm_apply] at h'

end Nyll.NeukirchUchida.Horizontal
