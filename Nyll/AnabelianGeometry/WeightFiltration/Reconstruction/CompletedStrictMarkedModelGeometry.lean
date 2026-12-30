/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedCurveModelGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedFiniteEtaleBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange

/-! # The completed model of an arbitrary original finite étale pair -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- The smooth proper model and its boundary split after completing at a
strict point, with the actual complement and its disjoint sections. The
original finite étale divisor can be nonsplit or empty. -/
theorem completedStrictMarkedModel_geometry
    {A E : Type} [CommRing A] [Field E] (R : ValuationSubring E)
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] (i : A →+* R)
    {C : Scheme} (c : C ⟶ Spec (.of A)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] :
    let b := Spec.map (CommRingCat.ofHom i)
    let D := pullback c b
    let d := pullback.snd c b
    let B := I.comap (pullback.fst c b)
    let Q := B.supportComplement
    ∃ (_ : IsIntegral D) (_ : IsProper d) (_ : SmoothOfRelativeDimension 1 d)
      (_ : GeometricallyConnected d) (_ : GeometricallyIntegral d)
      (_ : IsNormalIntegral D) (_ : IsLocallyNoetherian D) (_ : Nonempty Q)
      (_ : IsFiniteEtale (B.subschemeι ≫ d)) (T : Type) (_ : Finite T)
      (m : T → (Spec (.of R) ⟶ D)),
      (∀ a, m a ≫ d = 𝟙 _) ∧
      (∀ a b, a ≠ b → Disjoint (Set.range (m a)) (Set.range (m b))) ∧
      (Set.range Q.ι)ᶜ = ⋃ a, Set.range (m a) := by
  intro b D d B Q
  obtain ⟨hD, hProper, hDim, hConnected, hGeomIntegral, hNorm, hNoeth⟩ :=
    smoothProperCurve_baseChange_geometry_of_regular i c
  obtain ⟨hFin, T, hFinite, m, hm, hSupport, hDisj, _⟩ :=
    exists_finiteEtaleBoundarySections_of_strictBaseChange i c I
  let g := Spec.algebraMap R E
  let : Nonempty (pullback g (Q.ι ≫ d) : Scheme) :=
    nonempty_relativeOpenFibre_of_splitBoundary d B m hm hSupport Q rfl g
  have hQ : Nonempty Q := ⟨pullback.snd g (Q.ι ≫ d) (Classical.choice inferInstance)⟩
  refine ⟨hD, hProper, hDim, hConnected, hGeomIntegral, hNorm, hNoeth,
    hQ, hFin, T, hFinite, m, hm, hDisj, ?_⟩
  rw [Scheme.Opens.range_ι]
  change ((B.support : Set D)ᶜ)ᶜ = _
  rw [compl_compl]
  exact hSupport

end AnabelianGeometry.WeightFiltration
