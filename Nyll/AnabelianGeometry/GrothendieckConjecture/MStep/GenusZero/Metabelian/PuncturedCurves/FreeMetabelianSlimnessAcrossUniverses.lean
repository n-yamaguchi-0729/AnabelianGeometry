/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.FreeMetabelianSlimness
public import Nyll.ProCGroups.FreeProC.Construction
public import Nyll.ProCGroups.FreeProC.FreeProPBasisAcrossUniverses

/-! # Slimness of the finite-rank free metabelian pro-p outer group in any universe -/

public section

open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.ContinuousAut
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The centralizer of an open outer subgroup is trivial for a finite free
pro-p basis in any universe. -/
theorem continuousOuter_eq_one_of_centralizes_open_freeProPMetabelian_acrossUniverses
    {P I : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Finite I] {p : ℕ} [Fact p.Prime] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r)
    (U : OpenSubgroup (Outer (MaxSolvQuot P 2))) (φ : Outer (MaxSolvQuot P 2))
    (hφ : ∀ v ∈ U, Commute v φ) : φ = 1 := by
  let J := ULift.{1} (Fin r)
  let F := finiteFreeProCSource (FiniteGroupClass.pGroup p)
    (FiniteGroupClass.pGroup_formation p) (FiniteGroupClass.pGroup_hereditary p) J
  let : Finite F.basis := inferInstanceAs (Finite J)
  let e : I ≃ F.basis :=
    (Classical.choice (Cardinal.mk_eq_nat_iff.mp hcard)).trans Equiv.ulift.symm
  have hJ : Cardinal.mk F.basis = r := Cardinal.mk_eq_nat_iff.mpr ⟨Equiv.ulift⟩
  obtain ⟨g, _⟩ := exists_freeProPEquiv_of_finite_basisEquiv_acrossUniverses
    hμ F.isEpimorphicallyFree e
  let f := topMaxSolvQuotCongr g 2
  let E := outerCongr f
  apply E.injective
  rw [map_one]
  exact continuousOuter_eq_one_of_centralizes_open_freeProPMetabelian
    F.isEpimorphicallyFree hJ hr (U.comap E.symm.toMonoidHom E.symm.continuous) (E φ)
    (commute_outerCongr_comap_symm f U φ hφ)

/-- In any universe each open subgroup of the outer group has trivial center. -/
theorem center_eq_bot_openSubgroup_freeProPMetabelianOuter_acrossUniverses
    {P I : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Finite I] {p : ℕ} [Fact p.Prime] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r)
    (U : OpenSubgroup (Outer (MaxSolvQuot P 2))) : Subgroup.center U = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply continuousOuter_eq_one_of_centralizes_open_freeProPMetabelian_acrossUniverses hμ hcard hr U
  intro v hv
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨v, hv⟩)

end AnabelianGeometry.WeightFiltration
