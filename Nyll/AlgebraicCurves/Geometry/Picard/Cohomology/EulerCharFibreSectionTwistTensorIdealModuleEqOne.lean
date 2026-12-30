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
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.TwoAffineKernelEulerCharacteristic
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraphAlgClosed

/-! # Euler numbers of the chart bundles

On a geometric fibre the removed divisor splits into a list of rational points.
The signed point formula compares its Euler number with the dimension of H¹
of the unit. The two covers in that formula may be chosen independently.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open AlgebraicCurve hiding genus

namespace AlgebraicGeometry.RelPicard

section Comparison

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R))
  [IsSeparated c] [SmoothOfRelativeDimension 1 c] (ε : SchemeHomOver (𝟙 _) c)
  {t : T ⟶ Spec (.of R)} (r : ℕ) {e : ℕ} (D : RelEffCartierDiv c e t)

theorem chartRestriction {T' : Scheme.{u}} {x : T' ⟶ Spec (.of R)} (s : T' ⟶ T)
    (hx : s ≫ t = x) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t))).obj
      (sectionTwist c ε t r ⊗ D.idealModule) ≅
      sectionTwist c ε x r ⊗ (D.pullbackAlong s hx).idealModule) := by
  let u : SchemeHomOver x t := ⟨s, hx⟩
  let f := baseChangeSnd c u
  have cmp : IsIso (Stacks.Divisors.pullbackIdealSheafComapMap f D.I) :=
    Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison f D.isInvertible_I
      (D.pullbackAlong s hx).isInvertible_I
  exact (nonempty_pullback_sectionTwist_iso R c ε u r).map fun pole =>
    Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫
      (pole ⊗ᵢ @asIso _ _ _ _ _ cmp)

theorem chartFibreComparison {k : Type u} [Field k] (s : Spec (.of k) ⟶ T)
    (x : Spec (.of k) ⟶ Spec (.of R)) (hx : s ≫ t = x) :
    Nonempty (fibreModule c t s (sectionTwist c ε t r ⊗ D.idealModule) ≅
      (Scheme.Modules.pullback (fibreIso c t s x hx).hom).obj
        (sectionTwist c ε x r ⊗ (D.pullbackAlong s hx).idealModule)) :=
  (chartRestriction c ε r D s hx).map fun i =>
    (fibreComparison c t s x hx).app _ ≪≫ (Scheme.Modules.pullback _).mapIso i

end Comparison

theorem chartEulerFormula {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 _) c) (r : ℕ) {e : ℕ} (D : RelEffCartierDiv c e (𝟙 _))
    {k : Type u} [Field k] [IsAlgClosed k] (x : Spec (.of k) ⟶ Spec (.of R))
    (W : (pullback (pullback.snd c (𝟙 _)) x).TwoAffineOpenCover) :
    ∃ V : (pullback c x).TwoAffineOpenCover,
      Module.finrank k (V.sectionsOf (pullback.snd c x) (𝟙_ _)).H1 =
        Module.finrank k (W.sectionsOf (fibreAt c (𝟙 _) x) (𝟙_ _)).H1 ∧
      W.eulerNumber (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ D.idealModule)) =
        1 - (Module.finrank k (V.sectionsOf (pullback.snd c x) (𝟙_ _)).H1 : ℤ) + r - e := by
  let φ := fibreIso c (𝟙 _) x x (Category.comp_id x)
  have baseEq := fibreIso_inv_fibreAt c (𝟙 _) x x (Category.comp_id x)
  obtain ⟨V, _, _, _, ⟨unit⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (pullback.snd c x) (fibreAt c (𝟙 _) x) φ.symm baseEq W (𝟙_ _) (𝟙_ _)
    (Scheme.Modules.pullbackUnitIso φ.inv).symm
  refine ⟨V, unit.finrank_eq, ?_⟩
  obtain ⟨comparison⟩ := chartFibreComparison c ε r D x x (Category.comp_id x)
  obtain ⟨U, _, _, ⟨h₀⟩, ⟨h₁⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (pullback.snd c x) (fibreAt c (𝟙 _) x) φ.symm baseEq W _ _
    (Scheme.Modules.isoPullbackInvOfIso φ comparison)
  obtain ⟨p, hp, decomposition⟩ :=
    (D.pullbackAlong x (Category.comp_id x)).exists_I_eq_prodKerGraph_of_isAlgClosed
  let points : Fin e → SchemeHomOver (𝟙 _) (pullback.snd c x) :=
    fun j => ⟨graphOver c (p j) (hp j), graphOver_snd c (p j) (hp j)⟩
  have chi :=
    Scheme.TwoAffineOpenCover.eulerChar_sectionsOf_invModule_pow_ker_tensor_module_prod_ker_eq
      k (pullback.snd c x) _ V rfl (rigSection c x ε) (pullback.lift_snd _ _ _) r points U
  unfold Scheme.TwoAffineOpenCover.eulerNumber
  rw [← h₀.finrank_eq, ← h₁.finrank_eq]
  unfold RelEffCartierDiv.idealModule
  rw [decomposition]
  exact chi

theorem eulerChar_fibre_sectionTwist_tensor_idealModule_eq_one
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g e r : ℕ) (hr : g + e = r) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover) :
    (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H0 : ℤ) -
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H1 = 1 := by
  obtain ⟨V, _, chi⟩ := chartEulerFormula c ε r Dγ x 𝒲
  have rank : Module.finrank k (V.sectionsOf (pullback.snd c x) (𝟙_ _)).H1 = g :=
    (Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one
      k (pullback.snd c x) g (hg k x) V).1
  exact chi.trans (by rw [rank]; omega)

end AlgebraicGeometry.RelPicard
