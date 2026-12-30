/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Inertia

/-! # Transport of full inertia under an arbitrary group isomorphism -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {U : ValuationSubring A} {W : ValuationSubring B}

include k l in
/-- Transport any power of absolute Frobenius on the residue field,
with no choice of a residue-field isomorphism. -/
theorem curve_frobenius {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    (hu : U ≠ ⊤) (hw : W ≠ ⊤)
    (hd : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (a : U.decompositionSubgroup K) (b : W.decompositionSubgroup L) (hb : b.val = φ a.val)
    {i : ℕ} (ha : ∀ z : ResidueField U, residueAction K U a z = z ^ p ^ i) :
    ∀ z : ResidueField W, residueAction L W b z = z ^ p ^ i := by
  apply (curve_frobenius_iff l (p := p) hw b i).mpr
  intro ℓ hℓ ho hne s t q h
  let u : U.decompositionSubgroup K :=
    ⟨φ.symm t.val, (hd _).mpr (by rw [φ.apply_symm_apply]; exact t.property)⟩
  have he := (curve_frobenius_iff k (p := p) hu a i).mp ha ℓ hℓ ho hne (φ.symm s) u q
    (h.map φ.symm)
  have e : φ u.val = t.val := φ.apply_symm_apply _
  simpa only [map_mul, map_inv, map_pow, e, hb] using he.map φ

include k l in
private theorem transfer_inertia (hu : U ≠ ⊤) (hw : W ≠ ⊤)
    (hd : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    {g : Gal(A/K)} (hg : g ∈ U.inertiaSubgroupIn K) : φ g ∈ W.inertiaSubgroupIn L := by
  obtain ⟨p, hp, hK, hL⟩ := curve_characteristic k l φ
  obtain ⟨a, ha, rfl⟩ := (U.mem_inertiaSubgroupIn_iff K).mp hg
  let b : W.decompositionSubgroup L := ⟨φ a.val, (hd a.val).mp a.property⟩
  refine (W.mem_inertiaSubgroupIn_iff L).mpr ⟨b, ?_, rfl⟩
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff] at ha ⊢
  have he := curve_frobenius k l φ (p := p) hu hw hd a b rfl (i := 0) (fun z ↦ by
    rw [pow_zero, pow_one]
    exact ha z)
  simp only [pow_zero, pow_one] at he
  exact he

include k l in
/-- Matching decomposition groups automatically matches their full
inertia groups, without any condition on wild ramification. -/
theorem curve_inertia (hu : U ≠ ⊤) (hw : W ≠ ⊤)
    (hd : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (g : Gal(A/K)) : g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L := by
  refine ⟨transfer_inertia k l φ hu hw hd, fun h ↦ ?_⟩
  have hd' (s : Gal(B/L)) : s ∈ W.decompositionSubgroup L ↔ φ.symm s ∈ U.decompositionSubgroup K :=
    by rw [hd, φ.apply_symm_apply]
  simpa only [φ.symm_apply_apply] using transfer_inertia l k φ.symm hw hu hd' h

end Nyll.NeukirchUchida.Positive
