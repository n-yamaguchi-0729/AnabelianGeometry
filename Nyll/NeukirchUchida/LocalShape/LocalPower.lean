/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Approximation
public import Nyll.NeukirchUchida.Splitting.Restrict
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Integral Kummer radicals at a decomposition subgroup

A radical fixed by the decomposition subgroup is approximable to any
order by integers from the base field. Thus its radicand must become a
power in every finite residue ring.
-/

public section

open Ideal MulAction NumberField IntermediateField
open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

variable {A : Type*} [Field A] [CharZero A] [IsGalois ℚ A]
    {P : Ideal (𝓞 A)} [P.IsPrime] {U : OpenSubgroup Gal(A/ℚ)}
    {F : IntermediateField ℚ A} [NumberField F] [IsGalois ℚ F] {p : ℕ}

omit [NumberField F] in
private theorem fixed_at_level (hU : F.fixingSubgroup ≤ U.toSubgroup)
    (y : 𝓞 F) (hy : ∀ g ∈ U, g ∈ stabilizer Gal(A/ℚ) P → g (y : A) = (y : A)) :
    ∀ g ∈ stabilizer (U.toSubgroup.map (AlgEquiv.restrictNormalHom F))
      (P.under (𝓞 F)), g • y = y := by
  let ρ : Gal(A/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F
  rintro ⟨_, g, hg, rfl⟩ h
  have hd : ρ g ∈ stabilizer Gal(F/ℚ) (P.under (𝓞 F)) := h
  rw [← Splitting.map_stabilizer] at hd
  obtain ⟨t, ht, he⟩ := hd
  have htg : t * g⁻¹ ∈ F.fixingSubgroup := by
    rw [← F.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  have htU : t ∈ U := by simpa using U.mul_mem (hU htg) hg
  apply RingOfIntegers.ext
  change ρ g (y : F) = (y : F)
  rw [← he]
  exact Subtype.ext ((t.restrictNormal_commutes F (y : F)).trans (hy t htU ht))

private theorem approximate_subgroup {R G : Type*} [CommRing R] [Group G]
    [MulSemiringAction G R] (D : Subgroup G) [Finite D] (Q : Ideal R) [Q.IsMaximal]
    (y : R) (k : ℕ) (h : ∀ g ∈ stabilizer D Q, g • y = y) :
    ∃ a : R, (∀ g ∈ D, g • a = a) ∧ y - a ∈ Q ^ k := by
  obtain ⟨a, ha, hd⟩ := approx_invariant (P := Q) (G := D) (x := y) k h
  exact ⟨a, fun g hg => ha ⟨g, hg⟩, hd⟩

private theorem approximate_integer [(P.under (𝓞 F)).IsMaximal]
    (hU : F.fixingSubgroup ≤ U.toSubgroup) (y : 𝓞 F)
    (hy : ∀ g ∈ U, g ∈ stabilizer Gal(A/ℚ) P → g (y : A) = (y : A)) (k : ℕ) :
    ∃ a : 𝓞 F, (a : A) ∈ fixedField U.toSubgroup ∧ y - a ∈ (P.under (𝓞 F)) ^ k := by
  let D := U.toSubgroup.map (AlgEquiv.restrictNormalHom F)
  let Q := P.under (𝓞 F)
  have hfix : ∀ g ∈ stabilizer D Q, g • y = y := fixed_at_level (P := P) hU y hy
  obtain ⟨a, ha, hd⟩ := approximate_subgroup D Q y k hfix
  refine ⟨a, (mem_fixedField_iff _ _).mpr fun g hg ↦ ?_, hd⟩
  have h := ha _ ⟨g, hg, rfl⟩
  exact (g.restrictNormal_commutes F (a : F)).symm.trans
    (congrArg (fun z : 𝓞 F ↦ (z : A)) h)

private theorem approximate_at_level (hp : P.under ℤ ≠ ⊥)
    [NumberField (fixedField U.toSubgroup)] (hU : F.fixingSubgroup ≤ U.toSubgroup)
    (x : 𝓞 (fixedField U.toSubgroup)) (y : 𝓞 F) (he : (y : A) ^ p = (x : A))
    (hy : ∀ g ∈ U, g ∈ stabilizer Gal(A/ℚ) P → g (y : A) = (y : A)) (n : ℕ) :
    ∃ z : 𝓞 (fixedField U.toSubgroup),
      x - z ^ p ∈ (P.under (𝓞 (fixedField U.toSubgroup))) ^ n := by
  let E := fixedField U.toSubgroup
  have hEF : E ≤ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    intro a ha
    exact (mem_fixedField_iff _ _).mpr fun g hg ↦ (mem_fixedField_iff _ _).mp ha g (hU hg)
  let _ := (inclusion hEF).toAlgebra
  have : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 A) := IsScalarTower.of_algebraMap_eq' rfl
  let Q := P.under (𝓞 F)
  have hQ : Q ≠ ⊥ := by
    intro h
    apply hp
    rw [← Ideal.under_under (B := 𝓞 F)]
    change Q.under ℤ = ⊥
    rw [h, under_bot]
  have : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ
  let f := algebraMap (𝓞 E) (𝓞 F)
  have hf : Function.Injective f := fun a b h ↦ RingOfIntegers.ext
    ((algebraMap E F).injective (congrArg RingOfIntegers.val h))
  have hq : Q.comap f ≠ ⊥ := Ideal.under_ne_bot (𝓞 E) hQ
  obtain ⟨k, hk⟩ := exists_comap_power hf hq n
  obtain ⟨a, hmem, hd⟩ := approximate_integer hU y hy k
  let z : 𝓞 E := ⟨⟨a, hmem⟩, IsIntegral.tower_bot (algebraMap E A).injective
    ((isIntegral_algebraMap_iff (A := F) (B := A)).mpr a.property)⟩
  have hx : f x = y ^ p := RingOfIntegers.ext (Subtype.ext he.symm)
  refine ⟨z, ?_⟩
  rw [← Ideal.under_under (B := 𝓞 F)]
  apply hk
  rw [Ideal.mem_comap, map_sub, map_pow, hx, show f z = a from rfl,
    ← Ideal.Quotient.eq, map_pow, map_pow, Ideal.Quotient.eq.mpr hd]

/-- If a p-th root is fixed by the decomposition subgroup, its p-th power is
a p-th power modulo every power of the prime of the base field. -/
theorem local_power_of_fixed (hp : P.under ℤ ≠ ⊥) (hp' : 0 < p)
    [NumberField (fixedField U.toSubgroup)]
    (x : 𝓞 (fixedField U.toSubgroup)) {y : A} (he : y ^ p = (x : A))
    (hy : ∀ g ∈ U, g ∈ stabilizer Gal(A/ℚ) P → g y = y) (n : ℕ) :
    ∃ z : 𝓞 (fixedField U.toSubgroup),
      x - z ^ p ∈ (P.under (𝓞 (fixedField U.toSubgroup))) ^ n := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U.isOpen.inter (stabilizer_isOpen_of_isIntegral (K := ℚ) y))
    ⟨U.one_mem, Subgroup.one_mem _⟩
  let L := fixedField N.toSubgroup
  have hL : L.fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.isClosed⟩
  have hf := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [hL]; exact ⟨N.isOpen, N.isNormal'⟩)
  have : NumberField L := { to_finiteDimensional := hf.1 }
  have : IsGalois ℚ L := hf.2
  have hmem : y ∈ L := (mem_fixedField_iff _ _).mpr fun _ hg ↦ (hN hg).2
  have hi : IsIntegral ℤ y := IsIntegral.of_pow hp' (by
    rw [he]
    exact (isIntegral_algebraMap_iff (A := fixedField U.toSubgroup) (B := A)).mpr x.property)
  let z : 𝓞 L := ⟨⟨y, hmem⟩, IsIntegral.tower_bot (algebraMap L A).injective hi⟩
  exact approximate_at_level hp (by rw [hL]; exact fun _ hg ↦ (hN hg).1) x z he hy n

end Nyll.NeukirchUchida.LocalShape
