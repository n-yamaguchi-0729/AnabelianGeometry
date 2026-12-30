/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorEqPullback
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorLineBundleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.FinrankH1UnitFibreEqEulerCharChart
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.FinrankH0FibreEqOneSubsingletonH1
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleRigidifyPullbackTensorIso

/-! # Recovering a rigidified bundle on the open of vanishing first cohomology -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve
/-- Remove the last factor against its right inverse. -/
private noncomputable def removePair {X : Scheme.{u}} (M : X.Modules) {A B : X.Modules}
    (ev : A ⊗ B ≅ 𝟙_ X.Modules) : (M ⊗ A) ⊗ B ≅ M :=
  α_ M A B ≪≫ whiskerLeftIso M ev ≪≫ ρ_ M

private theorem unshift {X : Scheme.{u}} {M N A B C D F : X.Modules}
    (presentation : F ≅ (M ⊗ (A ⊗ B)) ⊗ N)
    (bc : B ⊗ C ≅ 𝟙_ X.Modules) (ad : A ⊗ D ≅ 𝟙_ X.Modules) :
    Nonempty ((F ⊗ C) ⊗ D ≅ N ⊗ M) := by
  let ordered : F ≅ ((N ⊗ M) ⊗ A) ⊗ B :=
    presentation ≪≫ β_ _ _ ≪≫ (α_ N M _).symm ≪≫ (α_ _ A B).symm
  let first := whiskerRightIso ordered C ≪≫ removePair _ bc
  exact ⟨whiskerRightIso first D ≪≫ removePair _ ad⟩

theorem exists_relEffCartierDiv_twistModule_iso_of_subsingleton_H1
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g e r : ℕ) (hr : g + e = r) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H1 = 1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L) (U : T.Opens)
    (hU : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T), Set.range ⇑s ⊆ (U : Set T) →
      ∀ (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ (sectionTwist c ε t r
            ⊗ (Dγ.pullbackAlong t (Category.comp_id t)).idealModule)))).H1) :
    ∃ (D : RelEffCartierDiv c r (U.ι ≫ t)) (D₀ : RelEffCartierDiv c g (U.ι ≫ t)),
      D.I = D₀.I * (Dγ.pullbackAlong (U.ι ≫ t) (Category.comp_id _)).I ∧
      Nonempty (D.twistModule c ε ≅ (L.pullbackAlong (⟨U.ι,
        rfl⟩ : SchemeHomOver (U.ι ≫ t) t)).L) := by
  subst r
  let u := U.ι ≫ t
  let A := L.pullbackAlong (⟨U.ι, rfl⟩ : SchemeHomOver u t)
  let B := Dγ.pullbackAlong u (Category.comp_id u)
  have line := A.isInvertible.tensor (chartFactor_line ε (g + e) Dγ u)
  obtain ⟨E, N, hn, ⟨present⟩, _⟩ := exists_relEffCartierDiv_lineBundle_iso_of_forall_fibre
    R c ε h𝔉 g (finrank_H1_unit_fibre_eq_of_eulerChar_chart R c ε g e (g + e) rfl Dγ hχ)
    u _ line (by
      intro k _ s W
      obtain ⟨V, ⟨h0⟩, ⟨h1⟩⟩ := (chartFibreCovers ε (g + e) Dγ
        (⟨U.ι, rfl⟩ : SchemeHomOver u t) L s).1 W
      have van := hU k (s ≫ U.ι) (by rintro _ ⟨z, rfl⟩; exact (s z).property) V
      have dim := finrank_H0_fibre_eq_one_of_subsingleton_H1 R c ε (g + e) e Dγ hχ
        t L hL k (s ≫ U.ι) V van
      exact ⟨h1.symm.toEquiv.subsingleton, h0.symm.finrank_eq.trans dim⟩)
  obtain ⟨D, eq⟩ := RelEffCartierDiv.exists_I_eq_mul E B
  refine ⟨D, E, eq, ?_⟩
  obtain ⟨pieces⟩ := E.isInvertible_I.nonempty_mul_invModule_iso_tensor B.isInvertible_I
  obtain ⟨aux⟩ := B.isInvertible_I.isInvertible_module.dual.2
  obtain ⟨mark⟩ := ((sectionIdeal_line c ε u).pow (g + e)).isInvertible_module.dual.2
  obtain ⟨undo⟩ := unshift present aux (β_ _ _ ≪≫ mark)
  let split := eqToIso (congrArg Scheme.IdealSheafData.invModule eq) ≪≫ pieces
  let compare := whiskerRightIso split ((sectionIdeal c ε u) ^ (g + e)).module ≪≫ undo
  obtain ⟨drop⟩ := Scheme.Modules.IsInvertible.nonempty_rigidify_pullback_tensor_iso
    (rigSection_snd ε u) hn A.isInvertible
  obtain ⟨fixed⟩ := RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified A
  rw [RelEffCartierDiv.twistModule_def]
  exact ⟨Scheme.Modules.rigidifyMapIso _ _ compare ≪≫ drop ≪≫ fixed⟩

end AlgebraicGeometry.RelPicard
