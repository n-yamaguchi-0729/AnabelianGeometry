/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticKernel
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuotientDescent

/-!
# Transport of the geometric kernel and arithmetic quotient

An isomorphism of total groups needs no prior compatibility with either
projection when the kernels are detected by quadratic characters.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups

variable {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]

/-- The intrinsic description using characters is invariant under
topological isomorphism. -/
theorem map_eq_of_isGreatest_quadratic (e : G ≃ₜ* H) {N : Subgroup G} {M : Subgroup H}
    (hN : IsGreatest (closedNormalsWithFiniteQuadraticCharacters G) N)
    (hM : IsGreatest (closedNormalsWithFiniteQuadraticCharacters H) M) :
    N.map e.toMulEquiv.toMonoidHom = M := by
  apply le_antisymm (hM.2 (map_mem_closedNormalsWithFiniteQuadraticCharacters
    e.toContinuousMonoidHom e.surjective hN.1))
  have he := hN.2 (map_mem_closedNormalsWithFiniteQuadraticCharacters
    e.symm.toContinuousMonoidHom e.symm.surjective hM.1)
  intro y hy
  exact ⟨e.symm y, he ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- Every automorphism preserves the subgroup detected by characters. -/
theorem topologicallyCharacteristic_of_isGreatest_quadratic [IsTopologicalGroup G]
    {N : Subgroup G} (hN : IsGreatest (closedNormalsWithFiniteQuadraticCharacters G) N) :
    N.TopologicallyCharacteristic :=
  Subgroup.topologicallyCharacteristic_iff_map_eq.mpr fun e =>
    map_eq_of_isGreatest_quadratic e hN hN

/-- Determination of the quotient by the total group for quadratic
character recognition, with uniqueness on the specified square. -/
theorem existsUnique_equiv_of_isGreatest_quadratic
    {Q R : Type*} [Group Q] [TopologicalSpace Q] [T2Space Q]
    [Group R] [TopologicalSpace R] [T2Space R]
    (π : G →ₜ* Q) (ρ : H →ₜ* R) (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (hN : IsGreatest (closedNormalsWithFiniteQuadraticCharacters G) π.toMonoidHom.ker)
    (hM : IsGreatest (closedNormalsWithFiniteQuadraticCharacters H) ρ.toMonoidHom.ker)
    (e : G ≃ₜ* H) : ∃! φ : Q ≃ₜ* R, ∀ x, φ (π x) = ρ (e x) :=
  existsUnique_equiv_of_map_ker_eq π ρ hπ hρ e (map_eq_of_isGreatest_quadratic e hN hM)

end HilbertianFields
