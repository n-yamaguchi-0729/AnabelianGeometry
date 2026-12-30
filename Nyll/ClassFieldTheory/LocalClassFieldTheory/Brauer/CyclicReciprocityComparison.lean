/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Algebra.NormalEmbeddingRange
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.ContinuousUnramified
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CyclicReciprocityArithmetic
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CyclicReciprocityCorestriction
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CyclicUnramifiedDiagonal
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedCorestriction
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.FundamentalClass
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GeneralTowerNaturality
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.TateTransport
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseArtin
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramifiedEquiv

/-! # Field ranges and restriction along the unramified diagonal -/

@[expose] public section

open LocalFieldTheory (localNormSubgroup)

noncomputable section

open CategoryTheory LocalClassFieldTheory LocalFieldTheory Module
open ClassFieldTower.Cohomology LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

namespace ClassFieldTheory.Brauer

universe u

section ClosureDiagram

variable (K : Type u) [Field K]
  (F C : IntermediateField K (SeparableClosure K)) [Algebra F C]
  [FiniteDimensional F C] [IsGalois F C]

local notation "Ω" => SeparableClosure K

attribute [local instance] stageSeparableClosureAlgebra corestrictionStageSMul

@[reducible] local instance diagonalFieldRangeAlgebra
    (D : FiniteGaloisIntermediateField (↥F) (SeparableClosure (↥F))) :
    Algebra (↥F) (↥D.toIntermediateField) := finiteGaloisStageAlgebra D

/-- The upper separable closure contains the original embedded stage with its original values. -/
theorem exists_diagonalStageFieldRangeComparison
    (hFC : ∀ x : F, C.val (algebraMap F C x) = (x : Ω)) :
    ∃ (D : FiniteGaloisIntermediateField (↥F) (SeparableClosure (↥F)))
      (j : Ω ≃ₐ[↥F] SeparableClosure (↥F))
      (c : (↥C) ≃ₐ[↥F] (↥D.toIntermediateField)),
      ∀ y : C, D.toIntermediateField.val (c y) = j (C.val y) := by
  let : Algebra.IsSeparable F Ω := Algebra.isSeparable_tower_top_of_isSeparable K F Ω
  let : IsSepClosure F Ω := ⟨inferInstance, inferInstance⟩
  let j : Ω ≃ₐ[↥F] SeparableClosure (↥F) := IsSepClosure.equiv F Ω (SeparableClosure F)
  let i : C →ₐ[F] SeparableClosure F :=
    { __ := j.toRingEquiv.toRingHom.comp C.val.toRingHom
      commutes' := fun x => (congrArg j (hFC x)).trans (j.commutes x) }
  exact ⟨i.finiteGaloisFieldRange, j, i.equivFieldRange, fun _ => rfl⟩

end ClosureDiagram

section DiagonalCoordinates

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]

local notation "C" => cyclicLocalUnramifiedCompositum K L

variable (H : Subgroup (Gal(↥(cyclicLocalUnramifiedCompositum K L)/K)))

local notation "F" => cyclicLocalDiagonalField K L H

local instance : Algebra F C := cyclicLocalDiagonalAlgebra K L H

local instance : Algebra L C :=
  (L.inclusion (show L ≤ C from le_sup_left)).toRingHom.toAlgebra
local instance : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower K F C :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F) (A := C) rfl

/-- The original Galois map evaluates on the same field element in the compositum. -/
theorem cyclicLocalDiagonalGaloisEquiv_apply_ambient
    (hmap : Subgroup.map (cyclicLocalOriginalRestriction K L) H = (⊤ : Subgroup Gal(L/K)))
    (hdegree : Module.finrank (IntermediateField.fixedField H) C = Module.finrank K L)
    (τ : Gal(C/F)) (x : L) :
    IntermediateField.val C (τ (algebraMap L C x)) =
      L.val (cyclicLocalDiagonalGaloisEquiv K L H hmap hdegree τ x) := by
  rw [cyclicLocalDiagonalGaloisEquiv_apply]
  have h := (τ.restrictScalars K).restrictNormal_commutes L x
  exact congrArg (IntermediateField.val C) h.symm

end DiagonalCoordinates

section DiagonalRestriction

variable (K : Type u) [Field K]
  (E : FiniteGaloisIntermediateField K (SeparableClosure K))
  (F C : IntermediateField K (SeparableClosure K)) [Algebra F C]
  [Algebra (↥E.toIntermediateField) C]

local notation "Ω" => SeparableClosure K

attribute [local instance] stageSeparableClosureAlgebra corestrictionStageSMul

@[reducible] local instance diagonalRangeAlgebra
    (D : FiniteGaloisIntermediateField (↥F) (SeparableClosure (↥F))) :
    Algebra (↥F) (↥D.toIntermediateField) := finiteGaloisStageAlgebra D

/-- Restriction to the original field agrees with restriction through its diagonal image. -/
theorem diagonalRangeRestriction_apply
    (D : FiniteGaloisIntermediateField (↥F) (SeparableClosure (↥F)))
    (j : Ω ≃ₐ[↥F] SeparableClosure (↥F))
    (c : (↥C) ≃ₐ[↥F] (↥D.toIntermediateField))
    (hc : ∀ y : C, D.toIntermediateField.val (c y) = j (C.val y))
    (e : Gal(C/F) ≃* Gal(E/K))
    (hEC : ∀ (σ : Gal(C/F)) (x : E),
      C.val (σ (algebraMap E C x)) = E.toIntermediateField.val (e σ x))
    (σ : Gal(SeparableClosure F/F)) :
    finiteGaloisRestriction E (embeddedAbsoluteRestrictionHom K F j σ) =
      e (AlgEquiv.autCongr c.symm (finiteGaloisRestriction D σ)) := by
  let τ := AlgEquiv.autCongr c.symm (finiteGaloisRestriction D σ)
  have hτ (y : C) : j (C.val (τ y)) = σ (j (C.val y)) := by
    calc
      j (C.val (τ y)) = D.toIntermediateField.val (c (τ y)) := (hc (τ y)).symm
      _ = D.toIntermediateField.val (finiteGaloisRestriction D σ (c y)) :=
        congrArg D.toIntermediateField.val (c.apply_symm_apply _)
      _ = σ (D.toIntermediateField.val (c y)) := finiteGaloisRestriction_commutes D σ (c y)
      _ = σ (j (C.val y)) := congrArg σ (hc y)
  apply AlgEquiv.ext
  intro x
  apply (j.toRingEquiv.toRingHom.comp E.toIntermediateField.val.toRingHom).injective
  have hx : C.val (algebraMap E C x) = E.toIntermediateField.val x := by
    simpa only [map_one, AlgEquiv.one_apply] using hEC 1 x
  calc
    j (E.toIntermediateField.val (finiteGaloisRestriction E
        (embeddedAbsoluteRestrictionHom K F j σ) x)) =
        σ (j (E.toIntermediateField.val x)) :=
      (congrArg j (finiteGaloisRestriction_commutes E
        (embeddedAbsoluteRestrictionHom K F j σ) x)).trans
        (embeddedAbsoluteRestrictionHom_commutes K F j σ (E.toIntermediateField.val x))
    _ = σ (j (C.val (algebraMap E C x))) := congrArg (fun z => σ (j z)) hx.symm
    _ = j (C.val (τ (algebraMap E C x))) := (hτ (algebraMap E C x)).symm
    _ = j (E.toIntermediateField.val (e τ x)) := congrArg j (hEC τ x)

end DiagonalRestriction

end ClassFieldTheory.Brauer
