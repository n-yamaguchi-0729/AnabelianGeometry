/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticCharacters
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.NormalSubgroups
import StacksFrontier.FieldTheory.Galois.SeparableClosureGaloisGroup

/-!
# Quadratic obstruction to normality over a Hilbertian field

Weissauer's theorem produces a finite Galois extension with infinitely
many quadratic characters whenever a nontrivial normal subgroup fixes
the ground extension.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The character finiteness hypothesis tests every finite Galois extension
of the base field inside its separable closure. -/
theorem finite_quadraticCharacters_of_finite_galois [IsGalois K Ω]
    (h : HasFiniteQuadraticCharactersOnOpenNormals Gal(Ω/K))
    (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L] :
    Finite (Gal(Ω/L) →ₜ* Multiplicative (ZMod 2)) := by
  let U : OpenNormalSubgroup Gal(Ω/K) :=
    { toSubgroup := L.fixingSubgroup
      isOpen' := L.fixingSubgroup_isOpen }
  have : Finite (L.fixingSubgroup →ₜ* Multiplicative (ZMod 2)) := h U
  let e := (InfiniteGalois.fixedFieldGalContinuousMulEquiv
    ⟨L.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed L⟩).symm
  have hf : Finite (Gal(Ω/fixedField L.fixingSubgroup) →ₜ* Multiplicative (ZMod 2)) :=
    finite_characters_of_surjective 2 e.toContinuousMonoidHom e.surjective
  rwa [InfiniteGalois.fixedField_fixingSubgroup] at hf

variable [IsSepClosure K Ω]

/-- Finiteness of the quadratic characters of all open normal subgroups
prevents containment of the fixed field in any proper Galois extension. -/
theorem IsHilbertian.eq_top_of_finite_quadraticCharacters (hK : IsHilbertian K)
    {M N : IntermediateField K Ω} [IsGalois K N] (hle : M ≤ N)
    (h : HasFiniteQuadraticCharactersOnOpenNormals Gal(Ω/M)) : N = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  let L := (FiniteGaloisIntermediateField.adjoin M {x}).toIntermediateField
  have hL : IsHilbertian L := hK.weissauer M N hle L
    (fun h' => hx (h' (FiniteGaloisIntermediateField.subset_adjoin M {x} rfl)))
  have : IsSepClosure L Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable M L Ω⟩
  exact (hL.infinite_quadraticCharacters Ω).not_finite
    (finite_quadraticCharacters_of_finite_galois h L)

/-- A normal subgroup contained in a closed subgroup satisfying the
quadratic character condition is trivial. -/
theorem IsHilbertian.normal_eq_bot_of_le_finite_quadraticCharacters (hK : IsHilbertian K)
    {N H : Subgroup Gal(Ω/K)} [N.Normal] (hle : N ≤ H) (hc : IsClosed (H : Set Gal(Ω/K)))
    (h : HasFiniteQuadraticCharactersOnOpenNormals H) : N = ⊥ := by
  let e := (InfiniteGalois.fixedFieldGalContinuousMulEquiv ⟨H, hc⟩).symm
  have he : fixedField N = ⊤ :=
    hK.eq_top_of_finite_quadraticCharacters (fixedField_le hle)
      (h.of_surjective e.toContinuousMonoidHom e.surjective)
  apply bot_unique
  rw [← fixingSubgroup_top, ← le_fixedField_iff_le_fixingSubgroup, he]

end HilbertianFields
