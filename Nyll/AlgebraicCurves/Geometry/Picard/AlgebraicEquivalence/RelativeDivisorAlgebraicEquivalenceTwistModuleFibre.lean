/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleTrivialityFiniteFieldScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule

/-! # Differences of divisors of equal relative degree on geometric fibres -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open MonoidalCategory RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (ε : SchemeHomOver (𝟙 _) c) {r : ℕ}

theorem zero_difference {K : Type u} [Field K] [IsAlgClosed K]
    {x : Spec (.of K) ⟶ Spec (.of R)} (D B : RelEffCartierDiv c r x) :
    IsAlgEquivZero (pullback.snd c x) (D.rigidifiedDifference c ε B.I) := by
  let p := pullback.snd c x
  let L := D.lineBundle ⊗ B.I.module
  have : IsIntegral (pullback c x) := GeometricallyIntegral.geometrically_isIntegral
    (f := c) x (pullback.fst c x) p (IsPullback.of_hasPullback c x)
  have : SmoothOfRelativeDimension 1 p := SmoothOfRelativeDimension.pullback_snd 1 c x
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K p
  have i := B.isInvertible_I.isInvertible_module
  have inv : Scheme.Modules.IsInvertible L := D.isInvertible_I.isInvertible_invModule.tensor i
  obtain ⟨cancel⟩ :=
    Scheme.IdealSheafData.IsInvertible.nonempty_invModule_tensor_module_iso B.isInvertible_I
  have eq : V.eulerNumber p L = V.eulerNumber p (𝟙_ _) := calc
    _ = V.eulerNumber p (B.I.module ⊗ D.lineBundle) := V.eulerNumber_iso p (β_ _ _)
    _ = V.eulerNumber p (B.I.module ⊗ B.lineBundle) :=
      (D.eulerChar_tensor_lineBundle_eq x B.I.module i V).trans
        (B.eulerChar_tensor_lineBundle_eq x B.I.module i V).symm
    _ = _ := V.eulerNumber_iso p ((β_ _ _) ≪≫ cancel)
  obtain ⟨e⟩ := Scheme.Modules.nonempty_rigidify_iso_of_nonempty_pullback_iso_unit
    (rigSection c x ε) p L (Scheme.Modules.IsInvertible.nonempty_iso_unit_of_finite_over_field
      (𝟙 (Spec (.of K))) (inv.pullback _))
  exact ((isAlgEquivZero_iff_eulerChar_sectionsOf_eq K p L inv V).mpr eq).of_iso e.symm

theorem isAlgEquivZero_twistModule_fibre {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (D : RelEffCartierDiv c r t) (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T) :
    IsAlgEquivZero (fibreAt c t s) (fibreModule c t s (D.twistModule c ε)) := by
  let ψ : SchemeHomOver (s ≫ t) t := ⟨s, rfl⟩
  let E := D.pullbackAlong ψ.val ψ.property
  obtain ⟨B, hb⟩ := exists_marked_multiple ε (s ≫ t) r
  have zero := zero_difference c ε E B
  rw [hb] at zero
  obtain ⟨e⟩ := nonempty_twistModule_pullbackAlong_iso_pullback c ε ψ D
  change IsAlgEquivZero (pullback.snd c (s ≫ t)) (E.twistModule c ε) at zero
  exact ((zero.of_iso e).pullback _ (fibreIso_hom_snd c t s _ rfl)).of_iso
    (fibreModuleIso c t s _ rfl _).symm

end AlgebraicGeometry.RelEffCartierDiv

end
