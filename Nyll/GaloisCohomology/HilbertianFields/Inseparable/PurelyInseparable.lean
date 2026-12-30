/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Inseparable.AlgebraicConstants
public import Nyll.GaloisCohomology.HilbertianFields.Inseparable.SeparableGerms
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.EmbeddedPoint
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Hilbert points over purely inseparable extensions

First enlarge the ambient ultrapower while keeping the smaller field of
constants. Relative separable closedness of the embedded ultrapower
preserves the Hilbert point. One can then enlarge the constants by an
algebraic extension inside that fixed ambient field.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField

variable {K U E ι : Type*} [Field K] [Field U] [Field E] [Algebra K U] [Algebra K E]

/-- An embedding with relatively separably closed image preserves Hilbert points. -/
theorem IsHilbertPoint.map_of_separably_closed {x : ι → U} (hx : IsHilbertPoint K x)
    (f : U →ₐ[K] E) (hc : ∀ z : E, IsSeparable f.fieldRange z → z ∈ f.fieldRange) :
    IsHilbertPoint K (f ∘ x) := by
  refine ⟨hx.independent.map' f.injective, ?_⟩
  intro z hz
  let A := adjoin K (Set.range (f ∘ x))
  let : Algebra A f.fieldRange :=
    (inclusion (FunctionFields.adjoin_range_le_fieldRange f x)).toAlgebra
  have : IsScalarTower A f.fieldRange E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.mp (hc z (hz.tower_top f.fieldRange))
  rw [Set.range_comp, ← adjoin_map] at hz ⊢
  exact (mem_map _).mpr ⟨a,
    hx.mem a (FunctionFields.isSeparable_of_intermediateField_map _ f hz), rfl⟩

/-- In a fixed ambient field a Hilbert point remains a Hilbert point
upon enlarging the constants by an algebraic extension. -/
theorem IsHilbertPoint.algebraic_constants {x : ι → E} (hx : IsHilbertPoint K x)
    (L : Type*) [Field L] [Algebra K L] [Algebra L E] [IsScalarTower K L E]
    [Algebra.IsAlgebraic K L] : IsHilbertPoint L x :=
  ⟨hx.independent.extendScalars L, fun _ ↦ mem_adjoin_of_algebraic_constants hx.mem⟩

/-- Hilbert points persist in ultrapowers of purely inseparable extensions
of arbitrary degree and exponent. -/
theorem IsHilbertPoint.purely_inseparable {I : Type*} {D : Ultrafilter I}
    {x : ι → Germ D.toFilter K} (hx : IsHilbertPoint K x)
    (L : Type*) [Field L] [Algebra K L] [IsPurelyInseparable K L] :
    IsHilbertPoint L (germMap (E := L) D ∘ x) :=
  (hx.map_of_separably_closed (germMap (E := L) D)
    (fun _ ↦ mem_germMap_of_isSeparable)).algebraic_constants L

end HilbertianFields
