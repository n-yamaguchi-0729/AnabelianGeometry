/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.GenericFiber.Unramified
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Injectivity on an unramified integral generic fibre -/

public section

noncomputable section

open scoped TensorProduct

namespace Algebra.FormallyUnramified

/-- A map from an unramified domain into a field is injective as soon
as its restriction to the base domain is injective. Indeed, inverting the
nonzero base elements gives a domain finite over the base fraction field. -/
theorem injective_of_injective_base
    {B A L : Type*} [CommRing B] [CommRing A] [IsDomain B] [IsDomain A] [Field L]
    [Algebra B A] [EssFiniteType B A] [FormallyUnramified B A] (f : A →+* L)
    (h : Function.Injective (f.comp (algebraMap B A))) :
    Function.Injective f := by
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors B)
  let K := FractionRing B
  let S := K ⊗[B] A
  have hBA : Function.Injective (algebraMap B A) := fun x y e => h (congrArg f e)
  have hM : M ≤ nonZeroDivisors A := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (fun hz => (mem_nonZeroDivisors_iff_ne_zero.mp ha) (hBA (hz.trans (map_zero _).symm)))
  let _ : Field S :=
    (EtaleFundamentalGroups.genericFiber_isField_of_formallyUnramified B A K hBA).toField
  let _ : Algebra A S := Algebra.TensorProduct.rightAlgebra
  let _ : IsLocalization M S := IsLocalization.tensorRight (R := B) (S := A) (A := K)
    (nonZeroDivisors B)
  have hf (a : M) : IsUnit (f a) := by
    obtain ⟨b, hb, hba⟩ := a.property
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have h' : f (algebraMap B A b) = f (algebraMap B A 0) := by
      rw [hba, hz, map_zero, map_zero]
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) (h h')
  let F : S →+* L := IsLocalization.lift hf
  have hF : F.comp (algebraMap A S) = f := IsLocalization.lift_comp hf
  rw [← hF]
  exact F.injective.comp (IsLocalization.injective S hM)

end Algebra.FormallyUnramified
