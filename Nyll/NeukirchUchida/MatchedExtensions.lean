/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FiniteRealization

/-! # Common finite Galois levels above prescribed subextensions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- One matched pair of finite Galois levels can be made large enough
on both sides, even if the prescribed subfields are not normal. -/
theorem exists_match_above [IsGalois K A] [IsGalois L B] (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (X : IntermediateField K A) (Y : IntermediateField L B)
    [FiniteDimensional K X] [FiniteDimensional L Y] :
    ∃ (D : FiniteGaloisIntermediateField K A) (C : FiniteGaloisIntermediateField L B),
      Matches φ D C ∧ X ≤ D.toIntermediateField ∧ Y ≤ C.toIntermediateField := by
  let H : OpenSubgroup Gal(A/K) := ⟨X.fixingSubgroup, X.fixingSubgroup_isOpen⟩
  let J : OpenSubgroup Gal(B/L) := ⟨Y.fixingSubgroup, Y.fixingSubgroup_isOpen⟩
  let U := H ⊓ J.comap φ.toMulEquiv.toMonoidHom φ.continuous
  obtain ⟨D, hd⟩ := exists_level_le U
  obtain ⟨C, m⟩ := exists_match φ D
  have hx : D.fixingSubgroup ≤ X.fixingSubgroup := fun g hg ↦ (hd hg).1
  have hy : C.fixingSubgroup ≤ Y.fixingSubgroup := by
    rintro g hg
    obtain ⟨a, rfl⟩ := φ.surjective g
    exact (hd ((m.mem a).mpr hg)).2
  refine ⟨D, C, m, ?_, ?_⟩
  · simpa only [InfiniteGalois.fixedField_fixingSubgroup] using fixedField_le hx
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using fixedField_le hy

variable {E : IntermediateField K A} {F : IntermediateField L B}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

/-- A finite Galois level containing `E` as a finite Galois extension of `E`. -/
def over (h : E ≤ D.toIntermediateField) : FiniteGaloisIntermediateField E A := by
  let X := extendScalars h
  have : FiniteDimensional K X := D.finiteDimensional
  have : IsGalois K X := D.isGalois
  have := FiniteDimensional.right K E X
  have := IsGalois.tower_top_of_isGalois K E X
  exact ⟨X⟩

variable (ψ : Gal(A/E) ≃ₜ* Gal(B/F))
    (hψ : ∀ (g : Gal(A/E)) (x : B), ψ g x = φ (g.restrictScalars K) x)

include hψ in
/-- Matching descends to changed bases whenever the two maps of Galois
groups agree on the underlying field automorphisms. -/
theorem Matches.over (m : Matches φ D C) (hE : E ≤ D.toIntermediateField)
    (hF : F ≤ C.toIntermediateField) : Matches ψ (over hE) (over hF) := by
  unfold Matches
  ext g
  obtain ⟨a, rfl⟩ := ψ.surjective g
  rw [Subgroup.mem_map_equiv]
  change ψ.symm (ψ a) ∈ (GaloisLevel.over hE).toIntermediateField.fixingSubgroup ↔
    ψ a ∈ (GaloisLevel.over hF).toIntermediateField.fixingSubgroup
  rw [ψ.symm_apply_apply, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  simp_rw [hψ]
  have h := m.mem (a.restrictScalars K)
  change a.restrictScalars K ∈ D.toIntermediateField.fixingSubgroup ↔
    φ (a.restrictScalars K) ∈ C.toIntermediateField.fixingSubgroup at h
  rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff] at h
  exact h

end Nyll.NeukirchUchida.GaloisLevel
