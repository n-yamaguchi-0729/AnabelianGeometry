/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.ProjectiveH0BijectiveKerBaseChangeHom
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CochainBaseChangeEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroModulesEqZeroIffUnique
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SectionsTopEquivH0Modules

import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.SectionsBaseChangeEquiv
import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection

/-! # Finite simultaneous expansions of sections after scalar extension -/

@[expose] public section

open CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Scheme.TwoAffineOpenCover

/-- A finite set of generators suffices simultaneously for any finite list of sections.
The extra zero generator keeps the indexing type inhabited for the zero module. -/
theorem expandSectionsOfKernelComparison
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (U : X.OrderedAffineCover) (finite : Module.Finite R ((toOModulePresheaf f M).H0 U))
    (A : Type u) [CommRing A] [Algebra R A]
    (stable : Function.Bijective
      (TwoChartCech.kerBaseChangeHom ((toOModulePresheaf f M).d U 0) A))
    {k : ℕ} (τ : Fin k → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤)) :
    ∃ (N : ℕ) (m : Fin (N + 1) → Γ(M, ⊤)) (c : Fin k → Fin (N + 1) → A), ∀ i,
      τ i = ∑ j, ((Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)).appTop
                    ((Scheme.ΓSpecIso (.of A)).inv (c i j))) •
        (show Γ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤) from
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤) (m
              j)) := by
  classical
  let p := Limits.pullback.fst f (specMap R A)
  let q := Limits.pullback.snd f (specMap R A)
  let N := (Scheme.Modules.pullback p).obj M
  let _ := moduleSectionsOfHom f M ⊤
  let _ := moduleSectionsOfHom q N ⊤
  have : Module.Finite R Γ(M, ⊤) :=
    Module.Finite.equiv (OModulePresheaf.sectionsEquivH0 f M U).symm
  obtain ⟨e, pure⟩ :=
    OModulePresheaf.exists_sectionsBaseChangeEquiv_of_bijective_ker f U M htriv A stable
  obtain ⟨n, b, spans⟩ := Module.Finite.exists_fin (R := R) (M := Γ(M, ⊤))
  have full : Submodule.span A (Set.range fun j => (1 : A) ⊗ₜ[R] b j) = ⊤ := by
    have extended := congrArg (Submodule.baseChange A) spans
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at extended
    exact extended
  have coefficients (i : Fin k) :
      ∃ c : Fin n → A, ∑ j, c j • ((1 : A) ⊗ₜ[R] b j) = e.symm (τ i) :=
    (Submodule.mem_span_range_iff_exists_fun A).mp (by rw [full]; exact Submodule.mem_top)
  choose c hc using coefficients
  refine ⟨n, Fin.snoc b 0, fun i => Fin.snoc (c i) 0, fun i => ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zero]
  have z : (0 : Γ(Limits.pullback f (specMap R A), ⊤)) • (0 : Γ(N, ⊤)) = 0 := smul_zero _
  erw [z, add_zero]
  have expand := congrArg e (hc i)
  rw [e.apply_symm_apply, map_sum] at expand
  refine expand.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [LinearEquiv.map_smul, pure, one_smul]
  let x : Γ(N, ⊤) := pullbackLocalSection p (b j)
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ q.appLE ⊤ ⊤ le_top).hom (c i j) • x = _
  have top : q.appLE ⊤ ⊤ le_top = q.app ⊤ := Scheme.Hom.appLE_eq_app _
  rw [top]
  rfl

theorem exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj
            M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj
            M, ⊤) = r)
    (A : Type u) [CommRing A] [Algebra R A]
    {k : ℕ} (τ : Fin k → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤)) :
    ∃ (N : ℕ) (m : Fin (N + 1) → Γ(M, ⊤)) (c : Fin k → Fin (N + 1) → A), ∀ i,
      τ i = ∑ j, ((Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)).appTop
                    ((Scheme.ΓSpecIso (.of A)).inv (c i j))) •
        (show Γ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤) from
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤) (m
              j)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let U := Scheme.OrderedAffineCover.ofCompact X
  obtain ⟨_, stable⟩ :=
    OModulePresheaf.projective_H0_and_bijective_kerBaseChangeHom_of_isReduced_of_finrank_eq
      f M htriv r hconst U
  exact expandSectionsOfKernelComparison f M htriv U
    (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f M htriv U).1 A (stable A) τ

end AlgebraicGeometry.Scheme.Modules
