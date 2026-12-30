/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SplitProcyclicAbelianization
public import Nyll.ProCGroups.Abelian.AbelianizedGeometricPreimage
public import Nyll.AnabelianGeometry.FiniteField.PointSections.DecompositionSectionGeneration
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAbsoluteFrobenius
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerCore

/-!
# Actual arithmetic abelianization and Frobenius displacements

Every original Frobenius lift supplies its own continuous splitting.
Arithmetic Frobenius topologically generates the actual constant-field
Galois group. The resulting abelianization kernel formula therefore applies
to the original extension without a supplied section or abstract action.
The inverse image of an actual geometric inertia image is exactly its sum
with the actual Frobenius displacement subgroup.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Generation ProCGroups.Abelian
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

universe u v

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
    [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
    {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (π : P →ₜ* Gal(κ/k)) [IsMulCommutative π.toMonoidHom.ker]

/-- The actual Frobenius element topologically generates the specified
finite-field Galois group, through its original profinite degree map. -/
theorem finiteField_frobenius_topologicallyGenerates :
    TopologicallyGenerates
      ({FiniteField.frobeniusAlgEquivOfAlgebraic k κ} : Set Gal(κ/k)) := by
  let e := LocalClassFieldTheory.residueAbsoluteFrobeniusEquivIn k κ
  have h := topologicallyGenerates_continuousMulEquiv_image e
    ClassFormation.zHatOne_topologicallyGenerates
  have he : e (Multiplicative.ofAdd (1 : ClassFormation.ZHat)) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ :=
    LocalClassFieldTheory.residueAbsoluteFrobenius_one k κ
  simpa only [Set.image_singleton, he] using h

/-- Restriction to the actual topological abelianization kills precisely
the original full geometric Frobenius displacements. A continuous splitting
through the specified original Frobenius lift is constructed internally. -/
theorem finiteField_abelianization_restrict_kernel_eq_displacement
    (d : P) (hd : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    ((TopologicalAbelianization.mk P).comp π.toMonoidHom.ker.subtype).ker =
      (conjugationDifference π.toMonoidHom.ker d).range := by
  have : CompactSpace π.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker π
  obtain ⟨s, hs, hsF⟩ := exists_finiteField_section_through_frobenius k κ π d hd
  have h := abelianization_restrict_kernel_eq_conjugationDifference_range π s hs
    (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (finiteField_frobenius_topologicallyGenerates k κ)
  simpa only [hsF] using h

/-- The inverse image of the actual abelianized inertia subgroup, returned
to the original ambient group, is its sum with full Frobenius displacement.
This is an identity for the original maps, retaining the wild inertia. -/
theorem finiteField_abelianized_geometricSubgroup_preimage
    (d : P) (hd : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (I : Subgroup P) (hI : I ≤ π.toMonoidHom.ker) :
    ((I.map (TopologicalAbelianization.mk P)).comap
        ((TopologicalAbelianization.mk P).comp π.toMonoidHom.ker.subtype)).map
          π.toMonoidHom.ker.subtype =
      I ⊔ conjugationDifferenceImage π.toMonoidHom.ker d := by
  let A := π.toMonoidHom.ker
  let f := (TopologicalAbelianization.mk P).comp A.subtype
  have himage : (I.subgroupOf A).map f = I.map (TopologicalAbelianization.mk P) := by
    change (I.subgroupOf A).map ((TopologicalAbelianization.mk P).comp A.subtype) = _
    rw [← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hI]
  rw [← himage, Subgroup.comap_map_eq,
    finiteField_abelianization_restrict_kernel_eq_displacement k κ π d hd,
    Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hI, MonoidHom.map_range]
  rfl

/-- The ambient geometric inverse image of full abelianized inertia is
its sum with the displacement of the same original Frobenius lift. -/
theorem finiteField_abelianizedGeometricPreimage_eq
    (d : P) (hd : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (I : Subgroup P) (hI : I ≤ π.toMonoidHom.ker) :
    abelianizedGeometricPreimage π.toMonoidHom.ker I =
      I ⊔ conjugationDifferenceImage π.toMonoidHom.ker d := by
  rw [abelianizedGeometricPreimage_eq_restricted]
  exact finiteField_abelianized_geometricSubgroup_preimage k κ π d hd I hI

/-- Returning the geometric inverse image through an actual ambient
homomorphism preserves the full displacement formula whenever its geometric
image is the specified full kernel. -/
theorem finiteField_map_abelianizedGeometricPreimage_eq
    {Q : Type*} [Group Q] (B : Subgroup Q) [B.Normal] [IsMulCommutative B]
    (f : P →* Q) (hB : π.toMonoidHom.ker.map f = B)
    (d : P) (hd : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (I : Subgroup P) (hI : I ≤ π.toMonoidHom.ker) :
    (abelianizedGeometricPreimage π.toMonoidHom.ker I).map f =
      I.map f ⊔ conjugationDifferenceImage B (f d) := by
  rw [finiteField_abelianizedGeometricPreimage_eq k κ π d hd I hI,
    Subgroup.map_sup, conjugationDifferenceImage_map_of_hom π.toMonoidHom.ker B f hB]

end AnabelianGeometry.FiniteField
