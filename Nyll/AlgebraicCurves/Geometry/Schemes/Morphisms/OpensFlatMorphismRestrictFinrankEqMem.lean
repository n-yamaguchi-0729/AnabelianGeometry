/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Restrict
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleNotMemFreeLocalizedModule

import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase
import StacksFrontier.RingTheory.DedekindDomain.TFAE
import Nyll.SchemeTheory.Morphisms.OpenFlatLocus

/-! # Flatness at points of codimension at most one -/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

universe u

/-- A dominant map of integral schemes is flat at points lying above Dedekind stalks. -/
theorem flat_stalkMap_of_dedekind {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] (x : X) [IsDedekindDomain (Y.presheaf.stalk (π x))] :
    (π.stalkMap x).hom.Flat := by
  have field : IsField (Y.presheaf.stalk (π (genericPoint X))) := by
    rw [map_genericPoint_of_isDominant π]
    exact Field.toIsField Y.functionField
  let := field.toField
  have inj : Function.Injective (π.stalkMap x).hom := by
    intro a b eq
    have h := genericPoint_specializes x
    apply stalkSpecializes_injective_of_isIntegral (π.base.hom.map_specializes h)
    apply (π.stalkMap (genericPoint X)).hom.injective
    exact (π.stalkSpecializes_stalkMap_apply _ _ h a).trans
      ((congrArg (X.presheaf.stalkSpecializes h) eq).trans
        (π.stalkSpecializes_stalkMap_apply _ _ h b).symm)
  let : Algebra (Y.presheaf.stalk (π x)) (X.presheaf.stalk x) := (π.stalkMap x).hom.toAlgebra
  have : Module.IsTorsionFree (Y.presheaf.stalk (π x)) (X.presheaf.stalk x) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r z zero
    rw [Algebra.smul_def, mul_eq_zero] at zero
    exact zero.imp_left fun hr => inj (hr.trans (map_zero (π.stalkMap x).hom).symm)
  exact (inferInstance : Module.Flat (Y.presheaf.stalk (π x)) (X.presheaf.stalk x))

theorem exists_opens_flat_morphismRestrict_and_finrank_eq_and_mem_of_ringKrullDim_le_one_of_isFinite
    {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
      [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    ∃ (V : Y.Opens) (d : ℕ), Flat (π ∣_ V) ∧ LocallyOfFinitePresentation (π ∣_ V) ∧
      (∀ y : V, (π ∣_ V).finrank y = d) ∧
      ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) ≤ 1 → y ∈ V := by
  let V : Y.Opens := ⟨(π '' (π.flatLocus : Set X)ᶜ)ᶜ,
    (π.isClosedMap _ π.flatLocus.isOpen.isClosed_compl).isOpen_compl⟩
  have mem (y : Y) (dim : ringKrullDim (Y.presheaf.stalk y) ≤ 1) : y ∈ V := by
    rintro ⟨x, bad, rfl⟩
    have : IsDedekindDomain (Y.presheaf.stalk (π x)) :=
      Stacks.isDedekindDomain_iff_isIntegrallyClosed_ringKrullDim_le_one.mpr
        ⟨inferInstance, hY _, dim⟩
    exact bad (flat_stalkMap_of_dedekind π x)
  have : Flat (π ∣_ V) := by
    apply Flat.of_stalkMap
    intro x
    have good : x.val ∈ π.flatLocus := by
      by_contra h
      exact x.property ⟨x.val, h, rfl⟩
    exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff (morphismRestrictStalkMap π V x)).mpr good
  have gen : genericPoint Y ∈ V := mem _ (by
    change ringKrullDim Y.functionField ≤ 1
    rw [ringKrullDim_eq_zero_of_field]
    exact zero_le_one)
  let y : V := ⟨genericPoint Y, gen⟩
  have : Nonempty V := ⟨y⟩
  have : IsIntegral (V : Scheme.{u}) := isIntegral_of_isOpenImmersion V.ι
  exact ⟨V, (π ∣_ V).finrank y, inferInstance, inferInstance,
    fun z => (π ∣_ V).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z y, mem⟩

end AlgebraicGeometry
