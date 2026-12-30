/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.LocalTransport
public import Nyll.NeukirchUchida.Detection.Transport
public import Nyll.NeukirchUchida.LocalShape.Large
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Finite-level arithmetic criteria for locating decomposition groups

After adjoining the fourth and the p-th roots of unity, all fixed fields
are totally complex and have constant coefficients. The finite support at
the original level bounds all smaller levels by restriction.
-/

@[expose] public section

universe u

namespace Nyll.NeukirchUchida.Detection

open NumberField IsDedekindDomain IntermediateField Ideal MulAction ArithmeticPlaces
open Nyll.NeukirchUchida.Cyclotomic
open scoped Pointwise

/-- Local-global detection and finite support at the finite places of a
number field. The support is independent of the embeddings used to define
restriction. -/
def NumberDetection (p : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  let S := SeparableClosure K
  ∀ c : Gal(S/K) → Gal(S/K) → ZMod p, Cocycle c →
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)), (¬ Boundary c → s.Nonempty) ∧
      ∀ v : HeightOneSpectrum (𝓞 K),
        let F := v.adicCompletion K
        let T := SeparableClosure F
        ∀ (j : S →+* T) (r : Gal(T/F) →ₜ* Gal(S/K)),
          (∀ x : K, j (algebraMap K S x) = algebraMap F T (algebraMap K F x)) →
          (∀ σ x, j (r σ x) = σ (j x)) →
          (v ∈ s ↔ ¬ Boundary (fun x y ↦ c (r x) (r y)))

attribute [local instance] numberField_fixedField isAlgClosure_fixedField

variable {A : Type u} [Field A] [CharZero A] [IsAlgClosure ℚ A]
    {p : ℕ}

section Level

variable (U : OpenSubgroup Gal(A/ℚ))

local notation "K" => fixedField U.toSubgroup

private theorem primitive_at_level {n : ℕ} [NeZero n] (h : U ≤ rootStabilizer ℚ A n) :
    ∃ ζ : (K)ˣ, IsPrimitiveRoot ζ n := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
  have hm : ζ ∈ K := (mem_fixedField_iff _ _).mpr fun g hg ↦
    mem_rootStabilizer.mp (h hg) _ hζ.pow_eq_one
  have hz : IsPrimitiveRoot (⟨ζ, hm⟩ : K) n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  exact ⟨_, hz.isUnit_unit (NeZero.ne n)⟩

private theorem complex_at_level (h : U ≤ rootStabilizer ℚ A 4) : IsTotallyComplex K := by
  obtain ⟨ζ, hζ⟩ := primitive_at_level U h
  exact nrRealPlaces_eq_zero_iff.mp (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 4) (IsPrimitiveRoot.coe_units_iff.mpr hζ))

private theorem support_at_level (h : NumberDetection p K)
    (C : Gal(A/ℚ) → Gal(A/ℚ) → ZMod p) (hC : Cocycle (fun x y : U ↦ C x y)) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)),
      (¬ Boundary (fun x y : U ↦ C x y) → s.Nonempty) ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) (P : Ideal (𝓞 A)), P.IsPrime →
        P.under (𝓞 K) = v.asIdeal →
        (v ∈ s ↔ ¬ Boundary (fun x y : ↥(U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P) ↦ C x y)) := by
  let e := finiteStageEquiv U
  obtain ⟨s, hs, H⟩ := h _ (hC.pull e.toMonoidHom e.continuous)
  refine ⟨s, fun hn ↦ hs (mt (boundary_iff_pull e (fun x y : U ↦ C x y)).mpr hn), ?_⟩
  intro v P hP hp
  obtain ⟨j, r, hj, hr, he⟩ := exists_local_transport U P v hp C
  exact (H v j r hj hr).trans he.symm

private theorem hasLocalClass_at_level
    (h : ∀ v : HeightOneSpectrum (𝓞 K),
      HasLocalClass p Gal(SeparableClosure (v.adicCompletion K)/v.adicCompletion K))
    (P : Ideal (𝓞 A)) [P.IsPrime] (hp : P ≠ ⊥) :
    HasLocalClass p ↥(U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P) := by
  let v : HeightOneSpectrum (𝓞 K) := ⟨P.under _, inferInstance, under_ne_bot _ hp⟩
  let F := v.adicCompletion K
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, e, _⟩ := exists_local_stage_equiv U P v rfl (SeparableClosure F)
  exact (h v).transfer e.symm

end Level

private theorem finiteDetection_of_support (B : OpenSubgroup Gal(A/ℚ))
    (h : ∀ V : OpenSubgroup Gal(A/ℚ), V ≤ B → NumberDetection p (fixedField V.toSubgroup)) :
    FiniteDetection p B.toSubgroup := by
  intro U hU C hC
  obtain ⟨s, _, hs⟩ := support_at_level U (h U hU) C hC
  let norm (v : HeightOneSpectrum (𝓞 (fixedField U.toSubgroup))) :=
    (absNorm (v.asIdeal.under ℤ) : ℤ)
  refine ⟨∏ v ∈ s, norm v, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro v _
    exact Nat.cast_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr (under_ne_bot ℤ v.ne_bot))
  intro V hV hn
  have hc : Cocycle (fun x y : V ↦ C x y) :=
    hC.pull (Subgroup.inclusion (show V.toSubgroup ≤ U.toSubgroup from hV))
      (continuous_subtypeVal.subtype_mk _)
  obtain ⟨_, hs', ht⟩ := support_at_level V (h V (hV.trans hU)) C hc
  obtain ⟨v, hv⟩ := hs' hn
  obtain ⟨P, _, hP, hp⟩ := exists_ideal_over_prime_of_isIntegral v.asIdeal
    (⊥ : Ideal (𝓞 A)) (by rw [under_bot]; exact bot_le)
  have hd := (ht v P hP hp).mp hv
  have hp₀ : P ≠ ⊥ := fun he ↦ v.ne_bot (by rw [← hp, he, under_bot])
  let w : HeightOneSpectrum (𝓞 (fixedField U.toSubgroup)) :=
    ⟨P.under _, inferInstance, under_ne_bot _ hp₀⟩
  have hw : w ∈ s := (hs w P hP rfl).mpr fun hb ↦
    hd (Boundary.restrict (c := C) hb (fun _ hg ↦ ⟨hV hg.1, hg.2⟩))
  refine ⟨P, hP, (P.under ℤ).mem_of_dvd (Finset.dvd_prod_of_mem norm hw) ?_, hd⟩
  change (absNorm ((P.under (𝓞 (fixedField U.toSubgroup))).under ℤ) : ℤ) ∈ P.under ℤ
  rw [under_under]
  exact absNorm_mem _

/-- Global detection with finite support and a class of local invariant
of order `p` give the two criteria at a common open subgroup. -/
theorem localCriteria_of_arithmetic (A : Type u) [Field A] [CharZero A] [IsAlgClosure ℚ A]
    (p : ℕ) [Fact p.Prime]
    (h : ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K],
      (∃ ζ : Kˣ, IsPrimitiveRoot ζ p) → NumberDetection p K)
    (hlocal : ∀ (K : Type u) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
      (∃ ζ : Kˣ, IsPrimitiveRoot ζ p) →
        HasLocalClass p Gal(SeparableClosure (v.adicCompletion K)/v.adicCompletion K)) :
    LocalCriteria A p := by
  let B := rootStabilizer ℚ A p ⊓ rootStabilizer ℚ A 4
  refine ⟨B, finiteDetection_of_support B ?_, ?_⟩
  · intro U hU
    have := complex_at_level U (hU.trans inf_le_right)
    exact h _ (primitive_at_level U (hU.trans inf_le_left))
  intro P hP hp U hU
  have hu : U ≤ rootStabilizer ℚ A p := hU.trans inf_le_left
  have hp₀ : P ≠ ⊥ := fun he ↦ (Fact.out : p.Prime).ne_zero
    (by rw [← hp, he, under_bot, absNorm_bot])
  refine ⟨LocalShape.large_at_level P hp.symm U
    (fun _ hg ↦ mem_rootStabilizer.mp (hu hg)) inf_le_left le_rfl, ?_⟩
  exact hasLocalClass_at_level U (fun v ↦ hlocal _ v (primitive_at_level U hu)) P hp₀

end Nyll.NeukirchUchida.Detection
