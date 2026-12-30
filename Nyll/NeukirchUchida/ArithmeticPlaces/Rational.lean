/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.Compactness
public import Nyll.NeukirchUchida.ArithmeticPlaces.SquareClasses
public import Nyll.NeukirchUchida.ArithmeticPlaces.QuadraticSeparation
public import Nyll.NeukirchUchida.FixedField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Conjugacy in the absolute Galois group of the rationals

Quadratic extensions of a finite Galois field provide the two regular families
needed to test conjugacy by membership in small open normal subgroups.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open IntermediateField
open scoped Topology

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]

section Pair

variable (N : OpenNormalSubgroup Gal(A/ℚ))

local notation "Q" => Gal(A/ℚ) ⧸ N.toSubgroup
local notation "π" => QuotientGroup.mk' N.toSubgroup

private theorem pair_of_roots (α : Bool × Q → A)
    (hfix : ∀ σ ∈ N, ∀ i, σ (α i ^ 2) = α i ^ 2)
    (hact : ∀ (g : Gal(A/ℚ)) b t, (g⁻¹) (α (b, t) ^ 2) = α (b, (π g)⁻¹ * t) ^ 2)
    (hmove : ∀ i, ∃ σ ∈ N, σ (α i) ≠ α i ∧ ∀ j, j ≠ i → σ (α j) = α j) :
    Nonempty (RegularPair N) := by
  classical
  let row (b : Bool) (σ : Gal(A/ℚ)) (t : Q) := sign σ (α (b, t))
  refine ⟨⟨row false, row true, ?_, ?_, ?_, ?_⟩⟩
  · intro σ hσ τ hτ
    exact ⟨funext fun t ↦ sign_mul σ τ _ (hfix σ hσ (false, t)) (hfix τ hτ _),
      funext fun t ↦ sign_mul σ τ _ (hfix σ hσ (true, t)) (hfix τ hτ _)⟩
  · intro σ _ g
    exact ⟨funext fun t ↦ sign_conj σ g _ _ (hact g false t),
      funext fun t ↦ sign_conj σ g _ _ (hact g true t)⟩
  · let L := adjoin ℚ (Set.range α)
    have : Finite (Set.range α) := (Set.finite_range α).to_subtype
    have : FiniteDimensional ℚ L :=
      finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
    filter_upwards [N.isOpen.mem_nhds (one_mem N),
      (fixingSubgroup_isOpen L).mem_nhds (one_mem L.fixingSubgroup)] with σ hσ hL
    have hz (b : Bool) : row b σ = 0 :=
      funext fun t ↦ (sign_eq_zero_iff _ _).mpr ((mem_fixingSubgroup_iff L σ).mp hL _
        (subset_adjoin _ _ ⟨(b, t), rfl⟩))
    exact ⟨hσ, hz false, hz true⟩
  · obtain ⟨x, hx, hxn, hxf⟩ := hmove (false, 1)
    obtain ⟨y, hy, hyn, hyf⟩ := hmove (true, 1)
    refine ⟨x, hx, y, hy, ?_, ?_, ?_, ?_⟩
    · funext t
      by_cases ht : t = 1
      · subst t
        simp only [sign, hxn, ↓reduceIte, deltaOne, row]
      have e := hxf (false, t) (fun h ↦ ht (congrArg Prod.snd h))
      simp only [row, sign, e, deltaOne, ht, ↓reduceIte]
    · exact funext fun t ↦ (sign_eq_zero_iff _ _).mpr (hxf (true, t) (by nofun))
    · exact funext fun t ↦ (sign_eq_zero_iff _ _).mpr (hyf (false, t) (by nofun))
    · funext t
      by_cases ht : t = 1
      · subst t
        simp only [sign, hyn, ↓reduceIte, deltaOne, row]
      have e := hyf (true, t) (fun h ↦ ht (congrArg Prod.snd h))
      simp only [row, sign, e, deltaOne, ht, ↓reduceIte]

/-- Every open normal subgroup over the rationals carries two independent
regular families of quadratic characters. -/
theorem regularPair_rational : Nonempty (RegularPair N) := by
  let H : ClosedSubgroup Gal(A/ℚ) := ⟨N.toSubgroup, N.isClosed⟩
  let K := fixedField N.toSubgroup
  have : H.toSubgroup.Normal := N.isNormal'
  have : NumberField K := {
    to_finiteDimensional := finiteDimensional_fixedField_of_isOpen N.toSubgroup N.isOpen }
  let e : Q ≃* Gal(K/ℚ) := InfiniteGalois.normalAutEquivQuotient H
  obtain ⟨u, hind⟩ := independent_square_orbits K e
  let d : Bool × Q → K := fun i ↦ e i.2 (u i.1)
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  choose α hα using fun i ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap K A (d i)) (by decide : 0 < 2)
  refine pair_of_roots N α ?_ ?_ ?_
  · intro σ hσ i
    rw [hα]
    exact (mem_fixedField_iff N.toSubgroup _).mp (d i).property σ hσ
  · intro g b t
    rw [hα, hα]
    change (g⁻¹) (algebraMap K A (e t (u b))) = algebraMap K A (e ((π g)⁻¹ * t) (u b))
    rw [← map_inv π, map_mul e, AlgEquiv.mul_apply]
    exact (AlgEquiv.restrictNormal_commutes (g⁻¹) K (e t (u b))).symm
  · intro i
    obtain ⟨σ, hσ, hrest⟩ := exists_move_only d α hα hind i
    refine ⟨σ.restrictScalars ℚ, ?_, hσ, hrest⟩
    change σ.restrictScalars ℚ ∈ H.toSubgroup
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    exact fun z hz ↦ σ.commutes (⟨z, hz⟩ : K)

end Pair

/-- Agreement on small open normal subgroups of the ambient absolute Galois
group of the rationals forces simultaneous conjugacy if the first image is open. -/
theorem conjugate_of_normal_membership {H : Type*} [Group H]
    (i j : H →* Gal(A/ℚ)) (N : OpenNormalSubgroup Gal(A/ℚ))
    (hi : N.toSubgroup ≤ i.range)
    (h : ∀ M : OpenNormalSubgroup Gal(A/ℚ), M ≤ N → ∀ x, i x ∈ M ↔ j x ∈ M) :
    ∃ g : Gal(A/ℚ), ∀ x, j x = g * i x * g⁻¹ :=
  conjugate_of_openNormal i j N hi h (fun M _ ↦ regularPair_rational M)

end Nyll.NeukirchUchida.ArithmeticPlaces
