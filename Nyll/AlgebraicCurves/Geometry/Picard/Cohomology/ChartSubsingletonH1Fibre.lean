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
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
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
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.AlgebraicallyClosedTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEq
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraphAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.ProdKerGraphComapMapOnProdOver
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenSupEqTop
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinset
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
public import Nyll.AlgebraicCurves.Models.FinrankH0SectionsOfInvModuleProdKerTensorModuleProdKerEqEll
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.FinrankH0FibreEqOneSubsingletonH1

/-! # Choosing a nonspecial chart

Work on the direct geometric fibre and represent the twisted line bundle by a
list of points. A chart row reduces the section space to dimension one. This
choice is independent of the cover. On the original fibre the Euler test then
forces vanishing, which descends along the algebraic closure.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open AlgebraicCurve hiding genus

namespace AlgebraicGeometry.RelPicard

section Rows

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {k : Type u} [Field k] [IsAlgClosed k] (x : Spec (.of k) ⟶ Spec (.of R))

private theorem effectivePresentation (B : (pullback c x).Modules)
    (line : Scheme.Modules.IsInvertible B) (r : ℕ) (V : (pullback c x).TwoAffineOpenCover)
    (pos : 0 < Module.finrank k (V.sectionsOf (pullback.snd c x) B).H0)
    (chi : V.eulerNumber (pullback.snd c x) B =
      V.eulerNumber (pullback.snd c x) (𝟙_ _) + r) :
    ∃ P : Fin r → SchemeHomOver (𝟙 _) (pullback.snd c x),
      Nonempty (B ≅ (∏ m, (P m).val.ker).invModule) := by
  obtain ⟨basisIso, _⟩ := V.exists_linearEquiv_sectionsOf_H0 (pullback.snd c x) B
  have := Module.nontrivial_of_finrank_pos pos
  have : Nontrivial Γ(B, ⊤) := basisIso.toEquiv.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : Γ(B, ⊤))
  obtain ⟨σ, nonzero⟩ := Scheme.Modules.exists_hom_ne_zero B a ha
  obtain ⟨D, _, i, _⟩ := RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq
    (f := c) x line σ nonzero V r chi
  obtain ⟨p, hp, product⟩ := D.exists_I_eq_prodKerGraph_of_isAlgClosed
  refine ⟨fun j => ⟨graphOver c (p j) (hp j), graphOver_snd c (p j) (hp j)⟩, ?_⟩
  change Nonempty (B ≅ (prodKerGraph c p hp).invModule)
  rw [← product]
  exact ⟨i⟩

variable {n g r : ℕ}
  (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 _) c)
  (D : Fin n → RelEffCartierDiv c (r - g) (𝟙 _))

private theorem rowRanks (charts : HasChartSections c γ)
    (ideals : ∀ i, (D i).I = prodKerGraph c (fun j => (γ i j).val) (fun j => (γ i j).property))
    (A : (pullback c x).Modules) (ε : SchemeHomOver (𝟙 _) c)
    (P : Fin r → SchemeHomOver (𝟙 _) (pullback.snd c x))
    (iso : A ⊗ sectionTwist c ε x r ≅ (∏ m, (P m).val.ker).invModule) :
    ∃ i : Fin n, ∀ V : (pullback c x).TwoAffineOpenCover,
      let S := V.sectionsOf (pullback.snd c x) (A ⊗ chartFactor ε r (D i) x)
      Module.Finite k S.H1 ∧ Module.finrank k S.H0 = 1 := by
  obtain ⟨F, _, _, M, e, he, _, choose⟩ := charts k x
  have : IsCurveOver k F :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      M.toBase M.ffEquiv M.ffEquiv_algebraMap
  let v (j : Fin r) := M.pointEquivPlace ⟨(P j).val ≫ e.inv, by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
    exact (P j).property⟩
  let E : Divisor k F := ∑ j, Finsupp.single (v j) (1 : ℤ)
  have eff : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
  have deg : Divisor.degree E = r := by
    simp only [E, map_sum, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨i, cut⟩ := choose E (fun w => eff w) deg
  let Q := fun j => sectionFibrePoint (γ i j) x
  let J := (D i).pullbackAlong x (Category.comp_id x)
  have eq : J.I = ∏ j, (Q j).val.ker := by
    change (D i).I.comap (mapOnProdOver c x (Category.comp_id x)) = _
    rw [ideals i, prodKerGraph_comap_mapOnProdOver]
    rfl
  let comparison : A ⊗ chartFactor ε r (D i) x ≅
      (∏ m, (P m).val.ker).invModule ⊗ (∏ j, (Q j).val.ker).module :=
    (α_ A (sectionTwist c ε x r) J.idealModule).symm ≪≫
      (iso ⊗ᵢ (eqToIso (congrArg Scheme.IdealSheafData.module eq)))
  refine ⟨i, fun V => ?_⟩
  obtain ⟨_, finite, rank⟩ :=
    CurveModel.finrank_H0_sectionsOf_invModule_prod_ker_tensor_module_prod_ker_eq_ell
      (pullback.snd c x) M e he P Q V
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := V.sectionsOf_linearEquiv_of_moduleIso (pullback.snd c x) comparison
  exact ⟨Module.Finite.equiv b.symm, a.finrank_eq.trans (rank.trans cut)⟩

end Rows

theorem exists_chart_subsingleton_H1_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (n g r : ℕ) (hgr : 2 * g < r)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ)
    (Dγ : Fin n → RelEffCartierDiv c (r - g) (𝟙 (Spec (CommRingCat.of R))))
    (hDγ : ∀ i, (Dγ i).I = prodKerGraph c (fun j => (γ i j).val) (fun j => (γ i j).property))
    (hχ : ∀ (i : Fin n) (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ (Dγ i).idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ (Dγ i).idealModule))).H1 = 1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)
    (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) :
    ∃ i : Fin n, ∀ (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
        (L.L ⊗ (sectionTwist c ε t r
            ⊗ ((Dγ i).pullbackAlong t (Category.comp_id t)).idealModule)))).H1 := by
  let K := AlgebraicClosure k
  let u := Scheme.TwoAffineOpenCover.specMap k (AlgebraicClosure k) ≫ s
  let x := u ≫ t
  let y := pullback.snd c x
  let A := atPoint L u
  let B := A.L ⊗ sectionTwist c ε x r
  obtain ⟨U, V, affU, affV, affUV, cover⟩ :=
    exists_isAffineOpen_sup_eq_top y (exists_isAffineOpen_forall_mem_of_finset y)
  let W : (pullback c x).TwoAffineOpenCover := ⟨U, V, affU, affV, cover, affUV⟩
  have line : Scheme.Modules.IsInvertible B :=
    A.isInvertible.tensor ((sectionIdeal_line c ε x).pow r).isInvertible_invModule
  obtain ⟨zero, rank⟩ :=
    subsingleton_H1_and_finrank_H0_sectionsOf_tensor_invModule_pow_ker_of_isAlgEquivZero
      K y g (hg K x) (rigSection c x ε) (pullback.lift_snd _ _ _) A.L A.isInvertible
      (atPoint_algEquivZero L u hL) r (by omega) W
  change Module.finrank K (W.sectionsOf y B).H0 = r + 1 - g at rank
  have pos : 0 < Module.finrank K (W.sectionsOf y B).H0 := by omega
  obtain ⟨h₁, h₀⟩ := Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one
    K y g (hg K x) W
  have chi : W.eulerNumber y B = W.eulerNumber y (𝟙_ _) + r := by
    change Module.finrank K (W.sectionsOf y (𝟙_ _)).H0 = 1 at h₀
    change Module.finrank K (W.sectionsOf y (𝟙_ _)).H1 = g at h₁
    have : Subsingleton (W.sectionsOf y B).H1 := zero
    unfold Scheme.TwoAffineOpenCover.eulerNumber
    rw [rank, Module.finrank_zero_of_subsingleton, h₀, h₁]
    omega
  obtain ⟨P, ⟨presentation⟩⟩ := effectivePresentation x B line r W pos chi
  obtain ⟨i, ranks⟩ := rowRanks x γ Dγ hγ hDγ A.L ε P presentation
  refine ⟨i, fun 𝒲 => ?_⟩
  let F := L.L ⊗ chartFactor ε r (Dγ i) t
  have inv := L.isInvertible.tensor (chartFactor_line ε r (Dγ i) t)
  obtain ⟨Z, _, reflect⟩ :=
    exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff c t F inv s 𝒲 K
  apply reflect.mp
  have restrict : Nonempty ((Scheme.Modules.pullback
      (baseChangeSnd c (⟨u, rfl⟩ : SchemeHomOver x t))).obj (chartFactor ε r (Dγ i) t) ≅
        chartFactor ε r (Dγ i) x) := by
    simpa only [chartFactor, RelEffCartierDiv.pullbackAlong_comp] using
      chartRestriction c ε r ((Dγ i).pullbackAlong t (Category.comp_id t)) u rfl
  obtain ⟨Y, ⟨a⟩, ⟨b⟩⟩ := atPoint_tensor L u _ _ restrict.some Z
  obtain ⟨finite, one⟩ := ranks Y
  have : Module.Finite K (Z.sectionsOf (fibreAt c t u) (fibreModule c t u F)).H1 :=
    Module.Finite.equiv b
  have dim := a.finrank_eq.symm.trans one
  have number := chartEulerTensor ε r (Dγ i) (hχ i) t L hL u Z
  unfold Scheme.TwoAffineOpenCover.eulerNumber at number
  change (Module.finrank K (Z.sectionsOf (fibreAt c t u) (fibreModule c t u F)).H0 : ℤ) -
    Module.finrank K (Z.sectionsOf (fibreAt c t u) (fibreModule c t u F)).H1 = 1 at number
  rw [dim] at number
  have zero : Module.finrank K (Z.sectionsOf (fibreAt c t u) (fibreModule c t u F)).H1 = 0 := by
    omega
  exact Module.finrank_zero_iff.mp zero

end AlgebraicGeometry.RelPicard
