/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Outer

/-! # The Isom problem in positive characteristic -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p : ℕ} [Fact p.Prime]

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

/-- The ambiguity in the isomorphism of perfections is precisely the action
of the integral powers of Frobenius. Only `K` needs to be finitely generated. -/
theorem toOuter_eq_iff_frobenius {k : Type*} [Field k] [Finite k] [CharP k p] [Algebra k K]
    [Algebra.EssFiniteType k K] [Infinite K] (τ υ : Q ≃+* P) :
    toOuter τ = toOuter υ ↔ (frobeniusSetoid p Q P).r τ υ := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  refine ⟨fun h ↦ ?_, toOuter_frobenius⟩
  have := closure_perfection K A
  have := closure_perfection L B
  let e := IsAlgClosure.equivOfEquiv B A τ
  have he (x : Q) : e x = (τ x : A) := IsAlgClosure.equivOfEquiv_algebraMap B A τ x
  let φ := transport τ e he
  obtain ⟨f, hf, hφ⟩ := (toOuter_eq_iff υ φ).mp (h.symm.trans (toOuter_eq τ e he))
  obtain ⟨i, j, hij⟩ := (realization_iff_frobenius (k := k) (p := p)
    (e := e) (f := f) φ (fun _ _ ↦ rfl)).mp hφ
  refine ⟨i, j, fun x ↦ Subtype.ext ?_⟩
  change (τ x : A) ^ p ^ i = (υ x : A) ^ p ^ j
  rw [← he, ← hf, hij]

variable [CharP K p]

/-- The contravariant map from isomorphisms of perfections modulo Frobenius
to outer isomorphisms of the full absolute Galois groups. -/
def outerMap (p : ℕ) [Fact p.Prime] [CharP K p] :
    Quotient (frobeniusSetoid p Q P) → Quotient (outerSetoid Gal(A/K) Gal(B/L)) :=
  Quotient.lift toOuter (fun _ _ h ↦ toOuter_frobenius h)

/-- The injective half of the positive-characteristic Isom correspondence. -/
theorem outerMap_injective {k : Type*} [Field k] [Finite k] [CharP k p] [Algebra k K]
    [Algebra.EssFiniteType k K] [Infinite K] :
    Function.Injective (outerMap (K := K) (L := L) (A := A) (B := B) p) := by
  rintro ⟨τ⟩ ⟨υ⟩ h
  exact Quotient.sound ((toOuter_eq_iff_frobenius (k := k) τ υ).mp h)

/-- The image of the injection consists exactly of the realizable classes.
Here the formula on the right is for the specified representative itself. -/
theorem mem_range_outerMap_iff (p : ℕ) [Fact p.Prime] [CharP K p]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    Quotient.mk (outerSetoid _ _) φ ∈ Set.range (outerMap (K := K) (L := L) (A := A) (B := B) p) ↔
      ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)) := by
  constructor
  · rintro ⟨⟨τ⟩, hτ⟩
    obtain ⟨e, -, he⟩ := (toOuter_eq_iff τ φ).mp hτ
    exact ⟨e, he⟩
  rintro ⟨e, he⟩
  exact ⟨Quotient.mk _ (base φ e he), (toOuter_eq_iff _ _).mpr ⟨e, fun _ ↦ rfl, he⟩⟩

/-- Surjectivity is equivalent to the existence of a realization for each
specified isomorphism. No choice of a normalization of Frobenius is required. -/
theorem surjective_iff_realization (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Surjective (outerMap (K := K) (L := L) (A := A) (B := B) p) ↔
      ∀ φ : Gal(A/K) ≃ₜ* Gal(B/L), ∃ e : B ≃+* A,
        ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)) := by
  refine ⟨fun h φ ↦ (mem_range_outerMap_iff p φ).mp (h _), ?_⟩
  rintro h ⟨φ⟩
  exact (mem_range_outerMap_iff p φ).mpr (h φ)

end Nyll.NeukirchUchida.Positive
