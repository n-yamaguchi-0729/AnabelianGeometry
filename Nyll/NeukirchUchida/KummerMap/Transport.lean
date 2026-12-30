/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Hilbert90

/-!
# Transporting Kummer cocycles between two finite levels

At exponent `n` the coefficient datum is an identification of the two groups of
roots of unity compatible with the open subgroup action. At exponent two this
datum is automatic in characteristic zero.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n : ℕ}

/-- An identification of the two coefficient groups compatible with the action. -/
def Equivariant (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K))
    (χ : rootsOfUnity n B ≃* rootsOfUnity n A) : Prop :=
  ∀ g ∈ H, ∀ ζ, χ (restrictRootsOfUnity (φ g) n ζ) = restrictRootsOfUnity g n (χ ζ)

/-- The two radicals have the same cocycle after identifying the coefficients. -/
def Pair (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K))
    (χ : rootsOfUnity n B ≃* rootsOfUnity n A) (u : B) (v : A) : Prop :=
  ∀ g ∈ H, ∃ ζ : rootsOfUnity n B,
    φ g u = ζ.val.val * u ∧ g v = (χ ζ).val.val * v

/-- The two elements represent corresponding Kummer classes. -/
def Rel (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K))
    (χ : rootsOfUnity n B ≃* rootsOfUnity n A) (x : B) (y : A) : Prop :=
  ∃ u v, u ^ n = x ∧ v ^ n = y ∧ Pair φ H χ u v

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

private theorem restrict_two (g : Gal(A/K)) (ζ : rootsOfUnity 2 A) :
    restrictRootsOfUnity g 2 ζ = ζ := by
  apply rootsOfUnity.coe_injective
  change g ζ.val.val = ζ.val.val
  rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' _ _).mp ζ.property) with h | h <;> simp only [h,
    map_one, map_neg]

/-- Automorphisms act trivially on the two square roots of unity. -/
theorem equivariant_two (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K))
    (χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A) : Equivariant φ H χ := by
  intro g _ ζ
  rw [restrict_two, restrict_two]

/-- The group of square roots of unity has order two on both sides. -/
noncomputable def squareRoots (B A : Type*) [Field B] [Field A] [CharZero B] [CharZero A] :
    rootsOfUnity 2 B ≃* rootsOfUnity 2 A :=
  mulEquivOfPrimeCardEq (IsPrimitiveRoot.neg_one (R := B) 0 two_ne_zero.symm).card_rootsOfUnity
    (IsPrimitiveRoot.neg_one (R := A) 0 two_ne_zero.symm).card_rootsOfUnity

/-- Hilbert 90 realizes the transported cocycle of a chosen radical. -/
theorem Equivariant.exists_pair [IsGalois K A] [IsGalois L B] [NeZero n]
    (hχ : Equivariant φ H χ) (u : B) (hu : u ≠ 0)
    (hfix : ∀ g ∈ H, φ g (u ^ n) = u ^ n) :
    ∃ v : A, v ≠ 0 ∧ Pair φ H χ u v := by
  let r (g : H) : rootsOfUnity n B := rootsOfUnity.mkOfPowEq (φ g.val u / u) (by
    rw [div_pow, ← map_pow, hfix _ g.property, div_self (pow_ne_zero _ hu)])
  let c (g : H) := (χ (r g)).val.val
  have hmul (g t : H) : c (g * t) = c g * g.val (c t) := by
    have hr : r (g * t) = r g * restrictRootsOfUnity (φ g.val) n (r t) := by
      apply rootsOfUnity.coe_injective
      change φ (g.val * t.val) u / u = φ g.val u / u * φ g.val (φ t.val u / u)
      rw [map_mul, AlgEquiv.mul_apply, map_div₀, div_mul_div_comm, mul_comm u,
        mul_div_mul_left _ _ ((map_ne_zero _).mpr hu)]
    unfold c
    rw [hr, map_mul, hχ _ g.property]
    rfl
  have hres (g t : H) (h : φ g.val u = φ t.val u) : c g = c t := by
    have hr : r g = r t := rootsOfUnity.coe_injective (congrArg (· / u) h)
    unfold c
    rw [hr]
  obtain ⟨v, hv, h⟩ := hilbert90_of_orbit φ u c (fun g ↦ (χ (r g)).val.ne_zero) hmul hres
  refine ⟨v, hv, fun g hg ↦ ⟨r ⟨g, hg⟩, ?_, h ⟨g, hg⟩⟩⟩
  exact (div_mul_cancel₀ _ hu).symm

/-- The power of a matching radical descends to the target finite level. -/
theorem Pair.pow_mem {u : B} {v : A} (h : Pair φ H χ u v) :
    v ^ n ∈ fixedField H.toSubgroup := by
  rw [mem_fixedField_iff]
  intro g hg
  obtain ⟨ζ, -, hv⟩ := h g hg
  rw [map_pow, hv, mul_pow, (mem_rootsOfUnity' _ _).mp (χ ζ).property, one_mul]

/-- Every nonzero input at the source finite level has a nonzero image at the
target finite level, with matching action on the `n`-th roots. -/
theorem Equivariant.exists_rel [IsGalois K A] [IsGalois L B] [IsAlgClosure L B] [NeZero n]
    (hχ : Equivariant φ H χ) {x : B} (hx : x ∈ imageFixedField φ H) (hx₀ : x ≠ 0) :
    ∃ y : A, y ∈ fixedField H.toSubgroup ∧ y ≠ 0 ∧ Rel φ H χ x y := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x (NeZero.pos n)
  have hu₀ : u ≠ 0 := by
    rintro rfl
    exact hx₀ (hu.symm.trans (zero_pow (NeZero.ne n)))
  obtain ⟨v, hv, h⟩ := hχ.exists_pair u hu₀ (fun g hg ↦ by
    rw [hu]
    exact (mem_fixedField_iff _ _).mp hx (φ g) ⟨g, hg, rfl⟩)
  exact ⟨v ^ n, h.pow_mem, pow_ne_zero _ hv, u, v, hu, rfl, h⟩

end Nyll.NeukirchUchida.KummerMap
