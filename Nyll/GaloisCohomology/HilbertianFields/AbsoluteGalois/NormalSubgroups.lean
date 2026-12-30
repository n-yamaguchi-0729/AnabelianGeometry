/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticSpecialization
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Slimness
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Consequences.Weissauer
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Normal subgroups of the absolute Galois group of a Hilbertian field

A small subgroup fixes a field whose normal closure must exhaust the
separable closure. Indeed, otherwise Weissauer's theorem supplies a
Hilbertian finite extension of that fixed field. Its Galois group would
then be both small and non-small. This is the smallness assertion of
Fried–Jarden, Proposition 19.2.6.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients

universe u v

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- A subfield of a separable closure with small absolute Galois
group lies in no proper Galois intermediate extension of a Hilbertian base. -/
theorem IsHilbertian.eq_top_of_small (hK : IsHilbertian K) {M N : IntermediateField K Ω}
    [IsGalois K N] (hle : M ≤ N) (hs : HasFiniteOpenSubgroupsOfIndex Gal(Ω/M)) : N = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  have hf := hK.weissauer_adjoin M N hle hx
  have : IsSepClosure M⟮x⟯ Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable M M⟮x⟯ Ω⟩
  have : FiniteDimensional M M⟮x⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact hf.not_small Ω (small_over_finite hs M⟮x⟯)

/-- If the absolute Galois group of a separable algebraic extension
of a Hilbertian field is small, its normal closure is the separable closure. -/
theorem IsHilbertian.normalClosure_eq_top_of_small (hK : IsHilbertian K)
    {M : IntermediateField K Ω} (hs : HasFiniteOpenSubgroupsOfIndex Gal(Ω/M)) :
    normalClosure K M Ω = ⊤ :=
  hK.eq_top_of_small M.le_normalClosure hs

/-- No nontrivial normal subgroup of the absolute Galois group of
a Hilbertian field is contained in any small subgroup. Neither subgroup
needs to be closed. See Fried–Jarden, §19.2. -/
theorem IsHilbertian.normal_eq_bot_of_le_small (hK : IsHilbertian K)
    {N H : Subgroup Gal(Ω/K)} [N.Normal] (hle : N ≤ H)
    (hs : HasFiniteOpenSubgroupsOfIndex H) : N = ⊥ := by
  have he : fixedField N = ⊤ :=
    hK.eq_top_of_small (fixedField_le hle) (small_over_fixedField hs)
  apply bot_unique
  rw [← fixingSubgroup_top, ← le_fixedField_iff_le_fixingSubgroup, he]

/-- A small subgroup of the absolute Galois group of a Hilbertian
field has trivial normal core. -/
theorem IsHilbertian.normalCore_eq_bot_of_small (hK : IsHilbertian K)
    {H : Subgroup Gal(Ω/K)} (hs : HasFiniteOpenSubgroupsOfIndex H) : H.normalCore = ⊥ :=
  hK.normal_eq_bot_of_le_small H.normalCore_le hs

/-- Every small normal subgroup of the absolute Galois group of
a Hilbertian field is trivial. -/
theorem IsHilbertian.normal_eq_bot_of_small (hK : IsHilbertian K)
    {N : Subgroup Gal(Ω/K)} [N.Normal] (hs : HasFiniteOpenSubgroupsOfIndex N) : N = ⊥ :=
  hK.normal_eq_bot_of_le_small le_rfl hs

/-- A topologically finitely generated subgroup of the absolute
Galois group of a Hilbertian field contains no nontrivial normal subgroup. -/
theorem IsHilbertian.normal_eq_bot_of_le_finitelyGenerated (hK : IsHilbertian K)
    {N H : Subgroup Gal(Ω/K)} [N.Normal] (hle : N ≤ H)
    (hg : TopologicallyFinitelyGenerated H) : N = ⊥ := by
  have : CompactSpace H.topologicalClosure :=
    H.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.compactSpace
  exact hK.normal_eq_bot_of_le_small (hle.trans H.le_topologicalClosure)
    (hasFiniteOpenSubgroupsOfIndex_of_topologicallyFinitelyGenerated
      (finitelyGenerated_topologicalClosure hg))

/-- Every topologically finitely generated normal subgroup of
the absolute Galois group of a Hilbertian field is trivial. -/
theorem IsHilbertian.normal_eq_bot_of_finitelyGenerated (hK : IsHilbertian K)
    {N : Subgroup Gal(Ω/K)} [N.Normal] (hg : TopologicallyFinitelyGenerated N) : N = ⊥ :=
  hK.normal_eq_bot_of_le_finitelyGenerated le_rfl hg

/-- Absolute Galois groups of Hilbertian fields are slim. -/
theorem IsHilbertian.isSlim (hK : IsHilbertian K) (Ω : Type v)
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] : IsSlim Gal(Ω/K) := by
  apply isSlim_of_no_finitelyGeneratedClosedNormals
  intro N hN
  have : N.Normal := hN.1
  exact hK.normal_eq_bot_of_finitelyGenerated hN.2.2

/-- The center of the absolute Galois group of a Hilbertian field is trivial. -/
theorem IsHilbertian.center_eq_bot (hK : IsHilbertian K) (Ω : Type v)
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] : Subgroup.center Gal(Ω/K) = ⊥ :=
  center_eq_bot_of_isSlim (hK.isSlim Ω)

end HilbertianFields
