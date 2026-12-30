/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.TorsorCharacter
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Abelian torsors and the original first quotient

The monodromy character of an actual abelian torsor kills the closed
commutator. Hence its action factors through the first quotient associated
with any marked arithmetic projection. This is the common group argument
for affine root covers and normalized open Kummer covers.
-/

@[expose] public section

noncomputable section

open ProCGroups.Abelian

namespace EtaleFundamentalGroups.Cohomology

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type v} [CommGroup A] [TopologicalSpace A] [T1Space A]
  {P : Type w} [Torsor A P] [MulAction G P] [SMulCommClass G A P]
  [TopologicalSpace P] [DiscreteTopology P] [ContinuousSMul G P]

include A

/-- The original continuous monodromy on an abelian torsor kills the
closed commutator of the entire acting group. -/
theorem torsor_closedCommutator_smul_eq
    (g : G) (hg : g ∈ Subgroup.closedCommutator G) (z : P) : g • z = z := by
  let χ := torsorCharacter (G := G) (A := A) z
  let χab := TopologicalAbelianization.lift χ
  have hχ : χ g = 1 := (TopologicalAbelianization.lift_apply_mk χ g).symm.trans
    ((congrArg χab (TopologicalAbelianization.mk_eq_one_iff.mpr hg)).trans (map_one χab))
  exact sdiv_eq_one_iff_eq.mp hχ

/-- Equality in the original first quotient gives equality of the
original actions on every point of an actual abelian torsor. -/
theorem torsor_smul_eq_of_arithmeticFirstMk_eq
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (π : G →ₜ* Γ) (g h : G)
    (heq : arithmeticFirstMk π.toMonoidHom.ker g =
      arithmeticFirstMk π.toMonoidHom.ker h) (z : P) : g • z = h • z := by
  have hmem : g / h ∈ arithmeticFirstKernel π.toMonoidHom.ker :=
    QuotientGroup.eq_iff_div_mem.mp heq
  obtain ⟨v, hv, hval⟩ := hmem
  let i : π.toMonoidHom.ker →ₜ* G :=
    { toMonoidHom := π.toMonoidHom.ker.subtype
      continuous_toFun := continuous_subtypeVal }
  have hcomm : g / h ∈ Subgroup.closedCommutator G :=
    Subgroup.closedCommutator_map_le i ⟨v, hv, hval⟩
  have hfix := torsor_closedCommutator_smul_eq (A := A) (g / h) hcomm (h • z)
  exact ((congrArg (· • z) (div_mul_cancel g h)).symm.trans (mul_smul _ _ _)).trans hfix

end EtaleFundamentalGroups.Cohomology
