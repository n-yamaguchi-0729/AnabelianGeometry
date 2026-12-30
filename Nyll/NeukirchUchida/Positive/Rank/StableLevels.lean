/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.UnitNormalizer
public import Nyll.NeukirchUchida.Positive.Rank.Dimension

/-! # Stable valuations over arbitrary matched finite levels -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise
open Horizontal IsLocalRing GaloisLevel

universe u

variable {K L B : Type*} {A : Type u} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]

variable {U : ValuationSubring A} {d : ℕ} {x : Fin d → Kˣ}

/-- Integral independence survives passage to any overfield, whether
or not the value lattice gets a larger denominator. -/
theorem independent_comap {D : Type*} [Field D] {V : ValuationSubring D} {f : K →+* D}
    (h : ValueIndependent (V.comap f) x) :
    ValueIndependent V (fun i ↦ Units.map f.toMonoidHom (x i)) := by
  intro e he
  apply h
  rw [ValuationSubring.mem_unitGroup_iff]
  apply (V.valuation_comap_isEquiv f).eq_one_iff_eq_one.mp
  change V.valuation ((Units.map f.toMonoidHom (∏ i, x i ^ e i) : Dˣ) : D) = 1
  rw [map_prod]
  simp only [map_zpow]
  exact he

variable {p q ℓ : ℕ} [hp : Fact p.Prime] [Fact q.Prime] [hℓ : Fact ℓ.Prime]
    [CharP K p] [CharP L q] {ζ : K} {ξ : L}

private theorem stable_at_level (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ)
    (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q) (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (hx : ValueIndependent (U.comap (algebraMap K A)) x)
    (hd : Algebra.trdeg k K = d) (he : Algebra.trdeg l L = d)
    {D : Type u} {C : Type*} [Field D] [Field C] [Algebra K D] [Algebra L C]
    [FiniteDimensional K D] [FiniteDimensional L C] [Normal K D] [Normal L C]
    (i : D →+* A) (j : C →+* B)
    (hi : ∀ z, algebraMap K A z = i (algebraMap K D z))
    (hj : ∀ z, algebraMap L B z = j (algebraMap L C z))
    (h : ∀ g : Gal(A/K), (∀ z, g (i z) = i z) ↔ ∀ y, φ g (j y) = j y) :
    ∃ W : ValuationSubring C, Finite (ResidueField W) ∧
      ∀ (g : U.decompositionSubgroup K) (a b : C), j b = φ g.val (j a) → (a ∈ W ↔ b ∈ W) := by
  let _ : Algebra D A := i.toAlgebra
  let _ : Algebra C B := j.toAlgebra
  have : IsScalarTower K D A := IsScalarTower.of_algebraMap_eq hi
  have : IsScalarTower L C B := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure D A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) D⟩
  have : IsAlgClosure C B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) C⟩
  obtain ⟨η, hη⟩ := restrict_absolute (D := D) (C := C) φ h
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  let _ : Algebra l C := ((algebraMap L C).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower l L C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : CharP D p := charP_of_injective_ringHom (algebraMap K D).injective p
  have : CharP C q := charP_of_injective_ringHom (algebraMap L C).injective q
  have : Algebra.EssFiniteType l C := Algebra.EssFiniteType.comp l L C
  have := neZero_cast D ((Nat.coprime_primes hp.out hℓ.out).mpr h₁.symm)
  have hx' : ValueIndependent ((U.comap i).comap (algebraMap K D)) x := by
    rw [ValuationSubring.comap_comap, ← show algebraMap K A = i.comp (algebraMap K D) from
      RingHom.ext hi]
    exact hx
  have hy := independent_comap hx'
  have hd' := trdeg_finite_level (D := D) k hd
  have he' := trdeg_finite_level (D := C) l he
  have : Finite (ResidueField (U.comap i)) := finite_residue_of_full_values k hy hd'.le
  obtain ⟨b⟩ := full_value_basis k hy hd'.le
  obtain ⟨z, hz⟩ := basis_values b
  have hζ' := hζ.map_of_injective (algebraMap K D).injective
  have hξ' := hξ.map_of_injective (algebraMap L C).injective
  obtain ⟨W, hw, _⟩ := existsUnique_unit_valuation (U := U) η l ho h₁ h₂ hζ' hξ' (hz ℓ) he'.le
  refine ⟨W, (hw.full_rank l hζ' hξ' (hz ℓ) he'.le).1, fun g a b hb ↦ ?_⟩
  let σ := (φ g.val).restrictNormal C
  have heq : b = σ a := j.injective (hb.trans ((φ g.val).restrictNormal_commutes C a).symm)
  have hs : σ ∈ W.decompositionSubgroup L :=
    hw.decomposition φ hη l hζ' hξ' (hz ℓ) he'.le g
  have hs' : σ • W = W := hs
  rw [heq]
  exact ValuationSubring.smul_mem_pointwise_smul_iff.symm.trans
    (iff_of_eq (congrArg (fun R : ValuationSubring C ↦ σ a ∈ R) hs'))

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B

include l in
/-- At every finite Galois level there is a valuation with finite
residue field, preserved by the image of the original decomposition
group. No compatibility of the chosen valuations is required. -/
theorem stable_full_level (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ)
    (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q) (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (hx : ValueIndependent (U.comap (algebraMap K A)) x)
    (hd : Algebra.trdeg k K = d) (C : FiniteGaloisIntermediateField L T) :
    ∃ W : ValuationSubring C, Finite (ResidueField W) ∧
      ∀ g : U.decompositionSubgroup K,
        (separableGalois L B (φ g.val)).restrictNormal C ∈ W.decompositionSubgroup L := by
  obtain ⟨D, m⟩ := exists_match (K := L) (L := K) (A := T) (B := S) (onSeparables φ).symm C
  have he : Algebra.trdeg l L = d := by
    have h := trdeg_eq_of_iso k l φ
    rw [hd, Cardinal.lift_natCast] at h
    exact Cardinal.lift_inj.mp (h.symm.trans (Cardinal.lift_natCast d).symm)
  obtain ⟨W, hw, hm⟩ := stable_at_level (U := U) k l φ ho h₁ h₂ hζ hξ hx hd he
    (sepLevelMap D) (sepLevelMap C) (fun _ ↦ rfl) (fun _ ↦ rfl) (fixes_level m.symm)
  refine ⟨W, hw, fun g ↦ ?_⟩
  let σ := (separableGalois L B (φ g.val)).restrictNormal C
  apply (W.decompositionSubgroup L).inv_mem_iff.mp
  change σ⁻¹ • W = W
  apply SetLike.ext
  intro z
  rw [ValuationSubring.mem_inv_pointwise_smul_iff]
  refine (hm g z (σ z) ?_).symm
  change ((σ z : T) : B) = φ g.val ((z : T) : B)
  rw [show (σ z : T) = separableGalois L B (φ g.val) z from
    AlgEquiv.restrictNormal_commutes _ C.toIntermediateField z, separableGalois_apply]

end Nyll.NeukirchUchida.Positive
