/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreFinrankH0EqSubsingletonH1Iff
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceEulerCharSectionsOfTensorEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.EulerCharFibreSectionTwistTensorIdealModuleEqOne
import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf

/-! # Rank one from the Euler condition on a chart

Paste the geometric fibre square directly onto the change of test scheme.
The Euler condition applies to this presentation, and a fibrewise algebraically
trivial factor preserves the Euler number.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard


section EulerTest

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)}

/-- The Euler number is one on every geometric fibre. -/
abbrev GeometricEulerOne (P : (pullback c (𝟙 (Spec (.of R)))).Modules) :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (.of k) ⟶ Spec (.of R))
    (W : (pullback (pullback.snd c (𝟙 _)) x).TwoAffineOpenCover),
    W.eulerNumber (fibreAt c (𝟙 _) x) (fibreModule c (𝟙 _) x P) = 1

variable [IsProper c] {P : (pullback c (𝟙 (Spec (.of R)))).Modules}
    {N : (pullback c t).Modules} (line : Scheme.Modules.IsInvertible N)
    (e : (Scheme.Modules.pullback (baseChangeSnd c
      (⟨t, Category.comp_id t⟩ : SchemeHomOver t (𝟙 _)))).obj P ≅ N)
    (chi : GeometricEulerOne (c := c) P)
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)

include line e chi hL in
theorem geometricEulerTensor {k : Type u} [Field k] [IsAlgClosed k]
    (s : Spec (.of k) ⟶ T) (W : (pullback (pullback.snd c t) s).TwoAffineOpenCover) :
    W.eulerNumber (fibreAt c t s) (fibreModule c t s (L.L ⊗ N)) = 1 := by
  have : IsProper (fibreAt c t s) := inferInstanceAs (IsProper (pullback.snd (pullback.snd c t) s))
  let j := pullback.fst (pullback.snd c t) s
  let ψ : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  have sq := (IsPullback.of_hasPullback (pullback.snd c t) s).paste_horiz
    (isPullback_baseChangeSnd c ψ)
  obtain ⟨U, ⟨a⟩, ⟨b⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c (𝟙 _) P (s ≫ t) (fibreAt c t s) _ sq (fibreModule c t s N)
    ((Scheme.Modules.pullback j).mapIso e.symm ≪≫
      (Scheme.Modules.pullbackComp j (baseChangeSnd c ψ)).app P) W
  refine (W.eulerNumber_iso (fibreAt c t s)
    (Scheme.Modules.pullbackTensorObjIso j L.L N)).trans ?_
  refine (IsAlgEquivZero.eulerChar_sectionsOf_tensor_eq (fibreAt c t s) W _ _
    (L.isInvertible.pullback j) (line.pullback j) (hL k s)).trans ?_
  rw [a.finrank_eq, b.finrank_eq]
  exact chi k (s ≫ t) U

include line e chi hL in
theorem rankOneOfEulerTest {k : Type u} [Field k] (s : Spec (.of k) ⟶ T)
    (W : (pullback (pullback.snd c t) s).TwoAffineOpenCover)
    (zero : Subsingleton (W.sectionsOf (fibreAt c t s) (fibreModule c t s (L.L ⊗ N))).H1) :
    Module.finrank k (W.sectionsOf (fibreAt c t s) (fibreModule c t s (L.L ⊗ N))).H0 = 1 := by
  obtain ⟨V, rank, vanishes⟩ :=
    exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff
      c t _ (L.isInvertible.tensor line) s W (AlgebraicClosure k)
  have := vanishes.mpr zero
  have number := geometricEulerTensor line e chi L hL _ V
  unfold Scheme.TwoAffineOpenCover.eulerNumber at number
  rw [rank, Module.finrank_zero_of_subsingleton (M := _) (R := AlgebraicClosure k)] at number
  omega

end EulerTest

section Chart

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  [IsProper c] [SmoothOfRelativeDimension 1 c] (ε : SchemeHomOver (𝟙 _) c)
  (r : ℕ) {e : ℕ} (D : RelEffCartierDiv c e (𝟙 _))

/-- Twist the ideal of the pulled-back divisor by the marked section. -/
noncomputable abbrev chartFactor {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :=
  sectionTwist c ε t r ⊗ (D.pullbackAlong t (Category.comp_id t)).idealModule

theorem chartFactor_line {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    Scheme.Modules.IsInvertible (chartFactor ε r D t) :=
  ((sectionIdeal_line c ε t).pow r).isInvertible_invModule.tensor
    (D.pullbackAlong t (Category.comp_id t)).isInvertible_I.isInvertible_module

/-- The twisted ideal has Euler number one on geometric fibres. -/
abbrev ChartEulerOne :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (.of k) ⟶ Spec (.of R))
    (W : (pullback (pullback.snd c (𝟙 _)) x).TwoAffineOpenCover),
    W.eulerNumber (fibreAt c (𝟙 _) x)
      (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ D.idealModule)) = 1

omit [IsProper c] [SmoothOfRelativeDimension 1 c] in
theorem chartEulerTest (h : ChartEulerOne ε r D) {k : Type u} [Field k] [IsAlgClosed k]
    (x : Spec (.of k) ⟶ Spec (.of R)) {Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    (u : Y ⟶ pullback c (𝟙 _)) (sq : IsPullback u y (pullback.snd c (𝟙 _)) x)
    (N : Y.Modules) (i : N ≅ (Scheme.Modules.pullback u).obj
      (sectionTwist c ε (𝟙 _) r ⊗ D.idealModule)) (V : Y.TwoAffineOpenCover) :
    V.eulerNumber y N = 1 := by
  obtain ⟨U, ⟨a⟩, ⟨b⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c (𝟙 _) _ x y u sq N i V
  unfold Scheme.TwoAffineOpenCover.eulerNumber
  rw [a.finrank_eq, b.finrank_eq]
  exact h k x U

theorem chartEulerTensor (h : ChartEulerOne ε r D) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)
    {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T)
    (W : (pullback (pullback.snd c t) s).TwoAffineOpenCover) :
    W.eulerNumber (fibreAt c t s) (fibreModule c t s (L.L ⊗ chartFactor ε r D t)) = 1 := by
  obtain ⟨i⟩ := chartRestriction c ε r D t (Category.comp_id t)
  exact geometricEulerTensor (chartFactor_line ε r D t) i h L hL s W

end Chart

theorem finrank_H0_fibre_eq_one_of_subsingleton_H1
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 _) c) (r e : ℕ) (Dγ : RelEffCartierDiv c e (𝟙 _))
    (hχ : ChartEulerOne ε r Dγ) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)
    (k : Type u) [Field k] (s : Spec (.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover)
    (h1 : Subsingleton (𝒲.sectionsOf (fibreAt c t s)
      (fibreModule c t s (L.L ⊗ chartFactor ε r Dγ t))).H1) :
    Module.finrank k (𝒲.sectionsOf (fibreAt c t s)
      (fibreModule c t s (L.L ⊗ chartFactor ε r Dγ t))).H0 = 1 := by
  obtain ⟨i⟩ := chartRestriction c ε r Dγ t (Category.comp_id t)
  exact rankOneOfEulerTest (chartFactor_line ε r Dγ t) i hχ L hL s 𝒲 h1

end AlgebraicGeometry.RelPicard
