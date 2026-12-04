module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ArithmeticCoverCompactification
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RecoveredCoverGeometricIntegrality

/-! # Compactification over the same finite constant stage -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

universe u

/-- Compactify the original cover of the actual constant stage. Both structure
maps and the finite map to the original compactification are retained. -/
theorem exists_finiteStageCover_compactification
    {k E κ : Type u} [Field k] [Field E] [PerfectField E] [Field κ] [IsAlgClosed κ]
    [Algebra k E] [Algebra E κ]
    {C X : Scheme.{u}} [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j]
    (W : FiniteEtale (Limits.pullback (Spec.algebraMap k E) (j ≫ c))) [IsConnected W]
    [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap E κ)
      (W.hom ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c)))] :
    let b := Spec.algebraMap k E
    let dX := Limits.pullback.fst b (j ≫ c)
    let dC := Limits.pullback.fst b c
    let jE := coefficientModelMap b c j
    ∃ (N : Scheme.{u}) (n : N ⟶ Spec (.of E)) (i : W.left ⟶ N)
      (d : N ⟶ Limits.pullback b c),
      IsProper n ∧ SmoothOfRelativeDimension 1 n ∧ GeometricallyIntegral n ∧ IsOpenImmersion i ∧
      IsFinite d ∧ n = d ≫ dC ∧ i ≫ n = W.hom ≫ dX ∧ i ≫ d = W.hom ≫ jE ∧
      ∀ z : N, z ∉ Set.range i ↔ d z ∉ Set.range jE := by
  intro b dX dC jE
  let CE := Limits.pullback b c
  let XE := Limits.pullback b (j ≫ c)
  let : GeometricallyIntegral dC := MorphismProperty.of_isPullback
    (P := @GeometricallyIntegral) (IsPullback.of_hasPullback b c).flip
    ‹GeometricallyIntegral c›
  let : IsIntegral CE := GeometricallyIntegral.isIntegral_of_subsingleton dC
  let : IsProper dC := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback b c).flip ‹IsProper c›
  let : SmoothOfRelativeDimension 1 dC := by
    let : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
      smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback b c).flip ‹SmoothOfRelativeDimension 1 c›
  let : IsOpenImmersion jE := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip ‹IsOpenImmersion j›
  have hstruct : jE ≫ dC = dX := Limits.pullback.lift_fst _ _ _
  let : IsIntegral XE := isIntegral_of_isOpenImmersion jE
  let : Smooth dC := SmoothOfRelativeDimension.smooth 1 dC
  let : Smooth (jE ≫ dC) := inferInstance
  let : IsLocallyNoetherian CE := LocallyOfFiniteType.isLocallyNoetherian dC
  let : IsLocallyNoetherian XE := LocallyOfFiniteType.isLocallyNoetherian (jE ≫ dC)
  let : IsIntegrallyClosed Γ(Spec (.of E), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of E)).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral CE := IsNormalIntegral.of_stalks CE
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk dC x).2)
  let : IsNormalIntegral XE := IsNormalIntegral.of_stalks XE
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk (jE ≫ dC) x).2)
  let : QuasiCompact jE := inferInstance
  let : QuasiSeparated jE := inferInstance
  let : ConnectedSpace ↑(Limits.pullback (Spec.algebraMap E κ) (W.hom ≫ jE ≫ dC)) := by
    rw [hstruct]
    infer_instance
  obtain ⟨N, n, i, d, hproper, hsmooth, hgi, hi, hfinite, hn, hb, hboundary⟩ :=
    exists_connectedCover_geometricallyIntegral_compactification (κ := κ) dC jE W
  have hn' : i ≫ n = W.hom ≫ dX := by rw [hn, ← Category.assoc, hb, Category.assoc, hstruct]
  exact ⟨N, n, i, d, hproper, hsmooth, hgi, hi, hfinite, hn, hn', hb, hboundary⟩

end EtaleFundamentalGroups
