/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroModulesEqZeroIffUnique
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.FlatCochainModules
public import Nyll.AlgebraicCurves.Foundations.Algebra.ModuleKerBaseChangeField
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CochainBaseChangeEquiv

import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.BaseChangeEquiv
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.EqSumSmulPullbackSectionReduced

/-! # Finite simultaneous expansions of sections after scalar extension -/

@[expose] public section

open CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Scheme.TwoAffineOpenCover

theorem exists_eq_sum_smul_pullbackSection_of_subsingleton_HSucc
    (R : Type u) [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfin : ∀ 𝒰 : X.OrderedAffineCover, (toOModulePresheaf f M).CechFinite 𝒰)
    (K : Type u) [Field K] [Algebra R K]
    (hH1 : ∀ 𝒲 : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R
      K)))).OrderedAffineCover,
      Subsingleton
        ((toOModulePresheaf (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap
          R K))))
            ((Scheme.Modules.pullback
                (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
                  M)).HSucc 𝒲 0))
    {k : ℕ} (τ : Fin k → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj M, ⊤)) :
    ∃ (N : ℕ) (m : Fin (N + 1) → Γ(M, ⊤)) (c : Fin k → Fin (N + 1) → K), ∀ i,
      τ i = ∑ j, ((Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).appTop
                    ((Scheme.ΓSpecIso (.of K)).inv (c i j))) •
        (show Γ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj M,
                    ⊤) from
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).unit.app
              M).app ⊤) (m j)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let U := Scheme.OrderedAffineCover.ofCompact X
  let F := toOModulePresheaf f M
  let d := F.d U
  have : ∀ i, Module.Flat R (F.cochain U i) :=
    OModulePresheaf.flat_cochain_ofModules_of_locallyTrivial f M hM.exists_trivialization U
  have exactness : LinearMap.ker ((d 1).baseChange K) ≤ LinearMap.range ((d 0).baseChange K) := by
    obtain ⟨π, _, kernel⟩ :=
      (OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial f U M
        hM.exists_trivialization K).1.2 0
    have := hH1 (U.baseChange f K)
    intro x hx
    have zero : (⟨x, hx⟩ : LinearMap.ker ((d 1).baseChange K)) ∈ LinearMap.ker π :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [kernel] at zero
    exact zero
  obtain ⟨cycles, value⟩ := Module.cycleEquiv_field_of_subsingleton_H1 R (F.cochain U) d
    (F.d_comp_d U) (Fintype.card U.ι) (fun _ h => F.subsingleton_cochain_of_card_le U h.le)
    (hfin U).1 (hfin U).2 K exactness
  have same : TwoChartCech.kerBaseChangeHom (d 0) K = cycles.toLinearMap :=
    LinearMap.ext fun x => Subtype.ext (value x).symm
  refine expandSectionsOfKernelComparison f M hM.exists_trivialization U (hfin U).1 K ?_ τ
  rw [same]
  exact cycles.bijective

end AlgebraicGeometry.Scheme.Modules
