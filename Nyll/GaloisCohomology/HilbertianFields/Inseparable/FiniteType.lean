/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Inseparable.FiniteSeparableDegree
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.SimpleTranscendental
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Density

/-!
# Finitely generated extensions in arbitrary characteristic

Induct on field generators. At an algebraic step use preservation under
all finite extensions, and at a transcendental step use the rational
function field theorem. The same tuple of ground-field germs works
throughout the tower.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {I ι : Type*} {D : Ultrafilter I} {x : ι → Germ D.toFilter K}

private theorem hilbertPoint_tower (A : Type*) [Field A] [Algebra K A] [Algebra A L]
    [IsScalarTower K A L]
    (h : IsHilbertPoint L (germMap (K := A) (E := L) D ∘ (germMap (K := K) D ∘ x))) :
    IsHilbertPoint L (germMap (E := L) D ∘ x) := by
  have he : germMap (K := A) (E := L) D ∘ (germMap (K := K) D ∘ x) =
      germMap (K := K) D ∘ x := funext fun j ↦ germMap_tower (L := A) D (x j)
  exact he ▸ h

/-- A Hilbert point over an infinite ground field is preserved upon
adjoining any single element, algebraic or transcendental. -/
theorem IsHilbertPoint.adjoin_simple [Infinite K] (hx : IsHilbertPoint K x) (t : L) :
    IsHilbertPoint (adjoin K {t}) (germMap (E := adjoin K {t}) D ∘ x) := by
  by_cases ht : IsAlgebraic K t
  · have : FiniteDimensional K (adjoin K {t}) := adjoin.finiteDimensional ht.isIntegral
    exact hx.of_finiteDimensional _
  have hgen : Transcendental K (AdjoinSimple.gen K t) := by
    intro h
    exact ht (((AdjoinSimple.isIntegral_gen K t).mp h.isIntegral).isAlgebraic)
  apply hx.simple_transcendental hgen
  apply lift_injective (adjoin K {t})
  rw [lift_adjoin_simple, IntermediateField.lift_top, AdjoinSimple.coe_gen]

/-- Finitely generated extensions of an infinite field preserve Hilbert
points in every characteristic. -/
theorem IsHilbertPoint.finiteType [Infinite K] (hx : IsHilbertPoint K x)
    (L : Type v) [Field L] [Algebra K L] [Algebra.EssFiniteType K L] :
    IsHilbertPoint L (germMap (E := L) D ∘ x) := by
  have htop : IsHilbertPoint (⊤ : IntermediateField K L)
      (germMap (E := (⊤ : IntermediateField K L)) D ∘ x) := by
    refine induction_on_adjoin_fg (motive := fun A : IntermediateField K L ↦
      IsHilbertPoint A (germMap (E := A) D ∘ x))
      (hx.of_finiteDimensional _) ?_ ⊤ (fg_top K L)
    intro A t hA
    have : Infinite A := Infinite.of_injective (algebraMap K A) (algebraMap K A).injective
    have : IsScalarTower K A (adjoin A {t}) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have he := hilbertPoint_tower (K := K) (L := adjoin A {t}) (x := x)
      A (hA.adjoin_simple t)
    exact he
  have : FiniteDimensional (⊤ : IntermediateField K L) L :=
    Module.Finite.of_surjective (Algebra.linearMap (⊤ : IntermediateField K L) L)
      fun z ↦ ⟨⟨z, mem_top⟩, rfl⟩
  exact hilbertPoint_tower (⊤ : IntermediateField K L) (htop.of_finiteDimensional L)

/-- Every finitely generated extension of a Hilbertian field is Hilbertian
in arbitrary characteristic. -/
theorem IsHilbertian.of_essFiniteType (hK : IsHilbertian K)
    (L : Type v) [Field L] [Algebra K L] [Algebra.EssFiniteType K L] : IsHilbertian L := by
  have : Infinite K := hK.infinite
  apply isHilbertian_of_exists_hilbertPoint.{v, u}
  intro σ _
  obtain ⟨U, hy⟩ := hK.exists_hilbertPoint σ
  exact ⟨σ → K, U, fun j ↦ algebraMap K L ∘ j, hy.finiteType L⟩

end HilbertianFields
