/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusLevel
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Stable representatives of Frobenius orbits along an ultrafilter -/

public section

namespace GaloisCohomology

open Filter

variable {ι C D J : Type*} [Field C] [Field D] {p : ℕ} {l : Ultrafilter ι}

/-- A specialization supported on finitely many Frobenius orbits
admits a single representative along the ultrafilter. The two
Frobenius exponents need not be bounded. -/
theorem exists_eventual_frobenius_orbit (S : Set (C ≃+* D)) (hS : S.Finite)
    (ρ : ι → C ≃+* D) (h : ∀ᶠ i in l, ∃ s ∈ S, SameFrobeniusOrbit p s (ρ i)) :
    ∃ e : C ≃+* D, ∀ᶠ i in l, SameFrobeniusOrbit p (ρ i) e := by
  obtain ⟨e, _, he⟩ := (Ultrafilter.eventually_exists_mem_iff hS).mp h
  refine ⟨e, he.mono fun i hi ↦ ?_⟩
  obtain ⟨a, b, h⟩ := hi
  exact ⟨b, a, fun x ↦ (h x).symm⟩

open scoped Classical in
/-- For a finite family of conjugates the subset corresponding to
a given representative is eventually constant. The chosen index
belongs to this subset whenever its orbit is prescribed. -/
theorem exists_eventual_orbit_indices [Fintype J] (ρ : ι → J → C ≃+* D)
    (q : J) (e : C ≃+* D) (h : ∀ᶠ i in l, SameFrobeniusOrbit p (ρ i q) e) :
    ∃ s : Finset J, q ∈ s ∧ ∀ᶠ i in l,
      Finset.univ.filter (fun j ↦ SameFrobeniusOrbit p (ρ i j) e) = s := by
  let T (i : ι) := Finset.univ.filter (fun j ↦ SameFrobeniusOrbit p (ρ i j) e)
  have ht : ∀ᶠ i in l, ∃ s : Finset J, T i = s := Eventually.of_forall fun i ↦ ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := Ultrafilter.eventually_exists_iff.mp ht
  obtain ⟨i, he, hi⟩ := (hs.and h).exists
  exact ⟨s, he ▸ (show q ∈ T i from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), hs⟩

end GaloisCohomology
