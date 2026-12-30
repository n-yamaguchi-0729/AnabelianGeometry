/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.EmptyChosenPlaceCurve

/-! # Unmarked lifts on the actual chosen-place opens -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- For curves whose immersions are isomorphisms, the paired compact lift
produces paired chosen-place models with empty boundary and the original
specialization of every open isomorphism. -/
theorem exists_emptyChosenPlacePair_of_compactLift
    {k E L T A : Type} [Field k] [Field E] [Field L] [CommRing T] [CommRing A]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] [Algebra T E] [Algebra A L]
    (η : T →+* A) (hη : (algebraMap A L).comp η = (algebraMap E L).comp (algebraMap T E))
    {C D X Y U V Z W B : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (j : X ⟶ C) (i : Y ⟶ D) [IsIso j] [IsIso i]
    (f : U ⟶ Spec (.of T)) (g : V ⟶ Spec (.of T))
    [IsProper f] [IsProper g] [SmoothOfRelativeDimension 1 f] [SmoothOfRelativeDimension 1 g]
    [GeometricallyConnected f] [GeometricallyConnected g]
    {u : pullback c (Spec.algebraMap k E) ⟶ U} {v : pullback d (Spec.algebraMap k E) ⟶ V}
    (hu : IsPullback u (pullback.snd c (Spec.algebraMap k E)) f (Spec.algebraMap T E))
    (hv : IsPullback v (pullback.snd d (Spec.algebraMap k E)) g (Spec.algebraMap T E))
    {fA : Z ⟶ Spec (.of A)} {gA : W ⟶ Spec (.of A)} {a : Z ⟶ U} {b : W ⟶ V}
    (ha : IsPullback a fA f (Spec.map (CommRingCat.ofHom η)))
    (hb : IsPullback b gA g (Spec.map (CommRingCat.ofHom η)))
    (M N : Type) [IsEmpty M] [IsEmpty N] {s : B ⟶ Spec (.of A)}
    (hlift : CompactResidueLift s fA gA) :
    ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M)
      (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) N),
      MarkedResidueOpenIsomorphismsLift s left.base right.base
        left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
  let left := emptyChosenPlaceOpenCurveOfModel η hη c j f fA M hu ha
  let right := emptyChosenPlaceOpenCurveOfModel η hη d i g gA N hv hb
  have h : CompactResidueLift s left.base right.base := hlift
  have : IsIso left.boundary.supportComplement.ι :=
    isIso_supportComplement_of_empty_sections left.boundary left.marks left.support
  have : IsIso right.boundary.supportComplement.ι :=
    isIso_supportComplement_of_empty_sections right.boundary right.marks right.support
  exact ⟨left, right, h.open_of_isIso _ _⟩

end AnabelianGeometry.WeightFiltration
