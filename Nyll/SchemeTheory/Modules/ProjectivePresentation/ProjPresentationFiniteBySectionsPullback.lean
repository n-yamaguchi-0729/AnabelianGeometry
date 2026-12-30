/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationBaseChange
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySections
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.BaseChange
import StacksFrontier.Topology.Sheaves.Functors.Pushforward.ProperPushforward

/-! # A base neighbourhood on which a presentation becomes finite -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem finite_over_locus {X Y Z W : Scheme.{u}} {a : X ⟶ Y} {b : Z ⟶ W}
    {p : Z ⟶ X} {q : W ⟶ Y} [LocallyOfFiniteType a] [IsProper b]
    (s : IsPullback p b a q) (h : ∀ z : Z, p z ∈ AlgebraicGeometry.quasiFiniteLocus a) :
    IsFinite b := by
  have all : ∀ z : Z, AlgebraicGeometry.quasiFiniteAt b z := by
    intro z
    rw [← AlgebraicGeometry.mem_quasiFiniteLocus_iff,
      AlgebraicGeometry.quasiFiniteLocus_eq_preimage_of_isPullback s]
    exact h z
  have : LocallyQuasiFinite b := ((AlgebraicGeometry.forall_quasiFiniteAt_iff b).mp all).2
  exact IsFinite.of_isProper_of_locallyQuasiFinite b

theorem exists_finiteBySections_pullback_of_quasiFiniteAt
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [IsProper f] {M : X.Modules}
      {N : ℕ}
    (𝔔 : M.ProjPresentation f N) (𝔭 : PrimeSpectrum R)
    (hqf : ∀ x : X, f x = 𝔭 → 𝔔.toProj.QuasiFiniteAt x) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
        ∀ {X' : Scheme.{u}} (p : X' ⟶ X) (f' : X' ⟶ Spec (.of A)),
          IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap R A))) →
          Scheme.Modules.FiniteBySections ((Scheme.Modules.pullback p).obj M) f' := by
  have properMap {T : Type u} [CommRing T] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of T)}
      [IsProper g] {L : Y.Modules} (d : L.ProjPresentation g N) : IsProper d.toProj := by
    have : IsProper (d.toProj ≫ ProjSpace.π T N) := d.toProj_π.symm ▸ ‹IsProper g›
    exact IsProper.of_comp _ (ProjSpace.π T N)
  have := properMap 𝔔
  let W := AlgebraicGeometry.quasiFiniteLocus 𝔔.toProj
  have fibre (x : X) (e : f x = 𝔭) : x ∈ W :=
    (AlgebraicGeometry.mem_quasiFiniteLocus_iff _ _).mpr
      ⟨AlgebraicGeometry.finiteTypeAt_of_locallyOfFiniteType _ x, hqf x e⟩
  obtain ⟨O, ho, hp, inside⟩ := Stacks.Topology.exists_isOpen_preimage_subset_of_isClosedMap
    f.isClosedMap W.isOpen fibre
  obtain ⟨_, ⟨g, rfl⟩, hg, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp ho
  refine ⟨g, hg, ?_⟩
  intro A _ _ unit X' p f' sq
  obtain ⟨d, _, _, cart⟩ := exists_baseChange_of_isPullback sq 𝔔
  have : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have := properMap d
  refine ⟨N, d, finite_over_locus cart ?_⟩
  intro z
  apply inside
  change f (p z) ∈ O
  rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, Spec.map_apply]
  apply sub
  exact Ideal.notMem_of_isUnit (show PrimeSpectrum A from f' z).asIdeal unit

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
