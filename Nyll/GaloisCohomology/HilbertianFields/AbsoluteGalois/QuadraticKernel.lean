/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticObstruction
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.SmallSubgroups

/-!
# Recognizing the geometric kernel by quadratic characters

This criterion needs only first cohomology with constant coefficients
of order two on finite Galois covers. In particular, it does not need
finite generation or smallness of the geometric kernel.
-/

@[expose] public section

namespace HilbertianFields

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- The closed normal subgroups distinguished by the quadratic character
condition on their own open normal subgroups. -/
def closedNormalsWithFiniteQuadraticCharacters (G : Type*) [Group G] [TopologicalSpace G] :
    Set (Subgroup G) :=
  {N | N.Normal ∧ IsClosed (N : Set G) ∧ HasFiniteQuadraticCharactersOnOpenNormals N}

/-- Continuous surjections of compact groups carry the distinguished
closed normal subgroups to distinguished closed normal subgroups. -/
theorem map_mem_closedNormalsWithFiniteQuadraticCharacters [CompactSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    {N : Subgroup G} (hN : N ∈ closedNormalsWithFiniteQuadraticCharacters G) :
    N.map f.toMonoidHom ∈ closedNormalsWithFiniteQuadraticCharacters H :=
  ⟨hN.1.map _ hf, (hN.2.1.isCompact.image f.continuous).isClosed,
    hN.2.2.of_surjective (subgroupImage f N) (subgroupImage_surjective f N)⟩

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [CompactSpace G] (π : G →ₜ* Gal(Ω/K)) (hπ : Function.Surjective π)

include hπ

/-- The arithmetic projection annihilates all closed normal subgroups
with finite quadratic character groups on their open normal subgroups. -/
theorem IsHilbertian.le_ker_of_finite_quadraticCharacters (hK : IsHilbertian K)
    {N : Subgroup G} (hN : N ∈ closedNormalsWithFiniteQuadraticCharacters G) :
    N ≤ π.toMonoidHom.ker := by
  obtain ⟨hn, hc, hq⟩ := map_mem_closedNormalsWithFiniteQuadraticCharacters π hπ hN
  have he := hK.normal_eq_bot_of_le_finite_quadraticCharacters le_rfl hc hq
  intro x hx
  exact Subgroup.mem_bot.mp (he.le ⟨x, hx, rfl⟩)

/-- The geometric kernel can be recognized from the total group by the
quadratic characters of its open normal subgroups. -/
theorem IsHilbertian.isGreatest_ker_of_finite_quadraticCharacters (hK : IsHilbertian K)
    (h : HasFiniteQuadraticCharactersOnOpenNormals π.toMonoidHom.ker) :
    IsGreatest (closedNormalsWithFiniteQuadraticCharacters G) π.toMonoidHom.ker :=
  ⟨⟨inferInstance, isClosed_singleton.preimage π.continuous, h⟩,
    fun _ hn => hK.le_ker_of_finite_quadraticCharacters π hπ hn⟩

end HilbertianFields
