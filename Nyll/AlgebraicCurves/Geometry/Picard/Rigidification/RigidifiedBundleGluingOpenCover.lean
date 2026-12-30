/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullback
public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Descent.IsStackForOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoMapPullbackRigSectionCompEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleSubsingletonIsoMapPullbackRigSectionCompEq
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackCompPullbackCongrPasteSquaresApp

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedDescentData

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleDescentFiniteFaithfullyFlat
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.ZariskiGluing
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.ZariskiEssSurj

/-! # Gluing rigidified bundles by effective Zariski descent -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open RigidifiedDescent RigidifiedDescent.ModuleDescent

private theorem trivialNearImage {Y S : Scheme.{u}} (j : S ⟶ Y) [IsOpenImmersion j]
    {L : Y.Modules} {N : S.Modules} (e : (Scheme.Modules.pullback j).obj L ≅ N)
    (h : Scheme.Modules.IsInvertible N) (s : S) :
    ∃ W : Y.Opens, j s ∈ W ∧ Nonempty ((Scheme.Modules.pullback W.ι).obj L ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf) := by
  obtain ⟨V, mem, ⟨basis⟩⟩ := h.exists_trivialization s
  let onV := ((Scheme.Modules.pullbackComp V.ι j).app L).symm ≪≫
    (Scheme.Modules.pullback V.ι).mapIso e ≪≫ basis
  let k := (j.isoImage V).inv
  refine ⟨j ''ᵁ V, ⟨s, mem, rfl⟩, ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackCongr (j.isoImage_inv_ι V).symm).app L ≪≫
    ((Scheme.Modules.pullbackComp k (V.ι ≫ j)).app L).symm ≪≫
    (Scheme.Modules.pullback k).mapIso onV ≪≫ Scheme.Modules.pullbackUnitIso k

theorem exists_gluing_openCover_of_bijective_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {ι : Type u} {U : ι → Scheme.{u}} (u : ∀ i, U i ⟶ Spec (CommRingCat.of R))
    (f : ∀ i, SchemeHomOver (u i) t) [∀ i, IsOpenImmersion (f i).val]
    (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).val.base)
    (M : ∀ i, RigidifiedLineBundle c ε (u i))
    (hM : ∀ (i j : ι) (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
      (p₁ : SchemeHomOver z (u i)) (p₂ : SchemeHomOver z (u j)),
      p₁.val ≫ (f i).val = p₂.val ≫ (f j).val →
        Nonempty (((M i).pullbackAlong p₁).L ≅ ((M j).pullbackAlong p₂).L)) :
    ∃ N : RigidifiedLineBundle c ε t, ∀ i, Nonempty ((N.pullbackAlong (f i)).L ≅ (M i).L) := by
  let g := fF c f
  have immersions (i : ι) : IsOpenImmersion (g i) :=
    MorphismProperty.of_isPullback (RigidifiedDescent.isPullback_baseChangeSnd_snd c (f i)).flip
      (inferInstance : IsOpenImmersion (f i).val)
  have cover := coversCurve c f hf
  have top := Scheme.Modules.descent_cover_eq_top g cover
  let ff := Stacks.Descent.fullyFaithfulToDescentData (f := g) top
  have : (MOD.toDescentData g).IsEquivalence :=
    { faithful := ff.faithful, full := ff.full,
      essSurj := Stacks.Descent.essSurj_toDescentData_zariski g top }
  let datum := familyDatum c ε f M hM hH0
  let L : (pullback c t).Modules := (MOD.toDescentData g).objPreimage datum
  have identify (i : ι) : Nonempty ((Scheme.Modules.pullback (g i)).obj L ≅ (M i).L) :=
    ⟨onChart ((MOD.toDescentData g).objObjPreimageIso datum) i⟩
  have line : Scheme.Modules.IsInvertible L := by
    refine ⟨fun y => ?_⟩
    obtain ⟨i, x, rfl⟩ := cover y
    exact trivialNearImage (g i) (identify i).some (M i).isInvertible x
  exact ⟨ofInvertible (ε := ε) L line, fun i =>
    compareAfterRigidification (f i) line (M i) (identify i)⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
