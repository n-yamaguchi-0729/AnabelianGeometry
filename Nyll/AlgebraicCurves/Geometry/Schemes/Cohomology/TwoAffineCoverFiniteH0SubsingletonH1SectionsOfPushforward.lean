/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

public import Mathlib.Util.WithWeakNamespace
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra
import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
import StacksFrontier.AlgebraicGeometry.ClopenModules.Basic

/-! # Sections supported on a finite scheme over a field

The coordinate algebra is Artinian, so its Picard group is trivial.
This computes the dimension without choosing separate trivializations
at the points. The Stacks splitting of a clopen summand extends sections
from every open, killing the two-chart cokernel.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open SchemeTheory.Affine.FiniteScheme

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

private theorem extend_discrete {Z : Scheme.{u}} [DiscreteTopology Z] (N : Z.Modules)
    {U W : Z.Opens} (h : U ≤ W) :
    Function.Surjective (N.presheaf.map (homOfLE h).op) := by
  let V : Z.Opens := ⟨(U : Set Z)ᶜ, isOpen_discrete _⟩
  have empty : U ⊓ V = ⊥ := by
    apply TopologicalSpace.Opens.ext
    exact Set.inter_compl_self _
  have cover : U ⊔ V = ⊤ := by
    apply TopologicalSpace.Opens.ext
    exact Set.union_compl_self _
  obtain ⟨s, split⟩ := Scheme.Modules.exists_comp_restrictAdjunction_unit_app_eq_id empty cover N
  have onto : Function.Surjective (((Scheme.Modules.restrictAdjunction U.ι).unit.app N).app W) := by
    intro m
    refine ⟨s.app W m, ?_⟩
    exact congrArg (fun k => k.app W m) split
  have image : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = U := by
    rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_left.mpr h]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app] at onto
  have surj : Function.Surjective (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op) := onto
  have transport (T : Z.Opens) (ht : T ≤ W) (eq : T = U)
      (onto : Function.Surjective (N.presheaf.map (homOfLE ht).op)) :
      Function.Surjective (N.presheaf.map (homOfLE h).op) := by
    subst T
    exact onto
  exact transport _ _ image surj

theorem finite_pushforward_coordinates
    {k : Type u} [Field k] {Z X : Scheme.{u}} (x : X ⟶ Spec (.of k)) (i : Z ⟶ X)
    [IsFinite (i ≫ x)] (N : Z.Modules) (line : Scheme.Modules.IsInvertible N) :
    let := moduleSectionsOfHom x ((Scheme.Modules.pushforward i).obj N) ⊤
    DiscreteTopology Z ∧ Module.Finite k Γ((Scheme.Modules.pushforward i).obj N, ⊤) ∧
      ∀ t, Module.finrank k Γ((Scheme.Modules.pushforward i).obj N, ⊤) = (i ≫ x).finrank t := by
  intro action
  let A := coordinateAlgebra (i ≫ x)
  have : IsAffine Z := isAffine_of_isAffineHom (i ≫ x)
  have : IsArtinianRing Γ(Z, ⊤) := IsArtinianRing.of_finite k A
  have : Module.Invertible Γ(Z, ⊤) Γ(N, ⊤) :=
    Scheme.Modules.invertible_affine_sections line ⟨⊤, isAffineOpen_top Z⟩
  obtain ⟨frame⟩ := Module.Invertible.free_iff_linearEquiv.mp
    (inferInstance : Module.Free Γ(Z, ⊤) Γ(N, ⊤))
  let E : Γ((Scheme.Modules.pushforward i).obj N, ⊤) ≃ₗ[k] A :=
    { frame.toAddEquiv with
      map_smul' := fun a m => by
        change frame ((i.appTop).hom ((x.appLE ⊤ ⊤ le_top).hom
          ((Scheme.ΓSpecIso (.of k)).inv.hom a)) • (show Γ(N, ⊤) from m)) = (show Γ(Z,
            ⊤) from algebraMap k A a) * frame m
        erw [frame.map_smul, smul_eq_mul, appLE_top_top_eq_appTop]
        change _ = ((i ≫ x).appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) * frame m
        rw [Scheme.Hom.comp_appTop]
        rfl }
  refine ⟨(Scheme.homeoOfIso Z.isoSpec).discreteTopology_iff.mpr inferInstance,
    Module.Finite.equiv E.symm, fun t => E.finrank_eq.trans ?_⟩
  exact (finrank_coordinateAlgebra (i ≫ x)).trans (congrArg (i ≫ x).finrank (Subsingleton.elim _ t))

theorem finite_H0_and_subsingleton_H1_sectionsOf_pushforward_of_isFinite
    {k : Type u} [Field k] {Z X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (i : Z ⟶ X) (hZ : IsFinite (i ≫ x))
    (N : Z.Modules) (hN : Scheme.Modules.IsInvertible N) (𝒱 : X.TwoAffineOpenCover) :
    Module.Finite k (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H0 ∧
      Subsingleton (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H1 ∧
      ∀ t : Spec (CommRingCat.of k),
        Module.finrank k (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H0 = (i ≫
            x).finrank t := by
  have := hZ
  let P := (Scheme.Modules.pushforward i).obj N
  let := moduleSectionsOfHom x P ⊤
  obtain ⟨disc, finite, degree⟩ := finite_pushforward_coordinates x i N hN
  obtain ⟨e, _⟩ := 𝒱.exists_linearEquiv_sectionsOf_H0 x P
  refine ⟨Module.Finite.equiv e, ?_, fun t => e.finrank_eq.symm.trans (degree t)⟩
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  intro m
  obtain ⟨s, hs⟩ := extend_discrete N
    (i.preimage_mono (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)) m
  refine ⟨(-s, 0), ?_⟩
  erw [TwoChartCech.Sections.cechDiff_apply, map_zero, map_neg, zero_sub, neg_neg]
  exact hs

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
