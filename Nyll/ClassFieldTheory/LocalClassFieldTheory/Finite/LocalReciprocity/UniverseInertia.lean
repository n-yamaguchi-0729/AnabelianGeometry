/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Algebra.ShrinkFiniteExtension
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkOpenSubgroups
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Filtered.Core
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Filtered.FiniteAbelianNative
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidue
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseArtin
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.GaloisIntegerRing
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PrincipalUnits
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueGalois
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkResidueTransport
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import Nyll.ValuedFieldTheory.Ramification.Filtration
public import Nyll.ValuedFieldTheory.Ramification.LocalField.ResidueInertia
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseFiltered

/-!
# Actual unit images and residue inertia in independent universes

Filtered reciprocity at depth zero identifies the Artin image of the original field's
integer units with the kernel of the residue action.
-/

@[expose] public section

noncomputable section

namespace LocalClassFieldTheory.Universe

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

universe u v

/-- The specified Artin map sends integral units onto the actual residue-action kernel. -/
theorem abelianLocalArtinMonoidHom_units_eq_residue_ker
    (K : Type u) (L : Type v)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    (fieldPrincipalUnits K 0).map (abelianLocalArtinMonoidHom K L) =
      (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker := by
  let : Module.Finite 𝒪[K] 𝒪[L] := localCompleteDVF_integerRing_moduleFinite K L
  have h := finiteAbelian_filteredLocalReciprocity K L 0 le_rfl
  change _root_.LocalClassFieldTheory.artinPrincipalUnitStepGroup K L 0 =
    RamificationTheory.LocalField.localUpperRamificationGroup K L 0 at h
  rw [RamificationTheory.LocalField.localUpperRamificationGroup_zero_eq_residue_ker K L] at h
  change (fieldPrincipalUnits K ⌈(0 : ℝ)⌉₊).map (abelianLocalArtinMonoidHom K L) = _ at h
  rwa [Nat.ceil_zero] at h

end LocalClassFieldTheory.Universe
