/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Modules.Exactness
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SurjectiveAppSup
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSubsingletonH1SectionsOfField
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.ShortExactKerModuleTensor
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverPullbackSndSpecMapAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteTypeAlgebraOfHom
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataFiniteH0H1SectionsOf
public import Nyll.SchemeTheory.Modules.OpenImmersionUnit
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal

/-! # Exactness on the base from Čech vanishing on affine charts -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

/-- Restrict the sequence itself to an open chart. Its global sections are
the sections on the open image, so no transport of overlap equations is needed. -/
private theorem lift_on_open_chart {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {A : Type u} [CommRing A] (q : Y ⟶ Spec (.of A)) (V : Y.TwoAffineOpenCover)
    (S : ShortComplex X.Modules) (hs : S.ShortExact)
    {L : X.Modules} (line : Scheme.Modules.IsInvertible L) (e : S.X₁ ≅ L)
    (van : Subsingleton (V.sectionsOf q ((Scheme.Modules.pullback j).obj L)).H1) :
    Function.Surjective (S.g.app j.opensRange) := by
  let R := Scheme.Modules.restrictFunctor j
  let compare := Scheme.Modules.restrictFunctorIsoPullback j
  have : PreservesFiniteLimits R :=
    AlgebraicGeometry.Modules.preservesFiniteLimits_restrictFunctor j
  have : PreservesColimitsOfSize.{u,u} (Scheme.Modules.pullback j) :=
    (Scheme.Modules.pullbackPushforwardAdjunction j).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits R := preservesFiniteColimits_of_natIso compare.symm
  let D := S.map R
  let a : D.X₁ ≅ (Scheme.Modules.pullback j).obj L := R.mapIso e ≪≫ compare.app L
  have kernel : Scheme.Modules.IsInvertible D.X₁ :=
    (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp
      (Scheme.Modules.IsLocallyFreeOfRank.of_iso a.symm
        ((Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr (line.pullback j)))
  obtain ⟨_, ⟨coh⟩⟩ := V.sectionsOf_linearEquiv_of_moduleIso q a
  have onto : Function.Surjective (V.sectionsOf q D.X₁).cechDiff :=
    LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp coh.toEquiv.subsingleton)
  rw [← Scheme.Hom.image_top_eq_opensRange]
  change Function.Surjective (D.g.app ⊤)
  rw [← V.sup_eq_top]
  apply Scheme.Modules.surjective_app_sup_of_shortExact_of_locallyTrivial D (hs.map_of_exact R)
    kernel.exists_trivialization _ _ V.isAffineOpen_U0 V.isAffineOpen_U1
  intro δ
  obtain ⟨⟨a₀, a₁⟩, relation⟩ := onto (-δ)
  rw [TwoChartCech.Sections.cechDiff_apply] at relation
  exact ⟨a₀, a₁, (neg_neg δ).symm.trans
    ((congrArg Neg.neg relation.symm).trans (neg_sub _ _))⟩

open Scheme.TwoAffineOpenCover

theorem exists_shortExact_pushforward_tensor_idealOfSection_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (p : T ⟶ pullback c t) (hp : p ≫ pullback.snd c t = 𝟙 T)
    (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (F ⊗ p.ker.module))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (F ⊗ p.ker.module))).H0 =
          n) :
    ∃ S : ShortComplex T.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ (Scheme.Modules.pushforward (pullback.snd c t)).obj (F ⊗ p.ker.module)) ∧
      Nonempty (S.X₂ ≅ (Scheme.Modules.pushforward (pullback.snd c t)).obj F) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pullback p).obj F) := by
  let π := pullback.snd c t
  let P := Scheme.Modules.pushforward π
  have : SmoothOfRelativeDimension 1 π :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c t) inferInstance
  have : IsClosedImmersion (p ≫ π) := by rw [show p ≫ π = _ from hp]; infer_instance
  have : IsClosedImmersion p := IsClosedImmersion.of_comp p π
  have line := hF.tensor
    (Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := π) p hp).isInvertible_module
  obtain ⟨S, hs, ⟨a⟩, ⟨b⟩, ⟨d⟩⟩ :=
    Scheme.Modules.exists_shortExact_ker_module_tensor_of_isClosedImmersion p F
      ((Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible F).mpr hF)
  let e : S.X₁ ≅ F ⊗ p.ker.module := a ≪≫ β_ _ _
  refine ⟨S.map P, ?_, ⟨P.mapIso e⟩, ⟨P.mapIso b⟩, ⟨P.mapIso d ≪≫
    (Scheme.Modules.pushforwardComp p π).app _ ≪≫ (Scheme.Modules.pushforwardCongr hp).app _ ≪≫
    (Scheme.Modules.pushforwardId T).app _⟩⟩
  apply Scheme.Modules.shortExact_map_pushforward_of_forall_exists_surjective_app π S hs
  intro U y hy
  obtain ⟨B, aff, mem, le⟩ := exists_isAffineOpen_mem_and_subset (X := T) (x := y) (U := U) hy
  refine ⟨B, mem, le, ?_⟩
  let : Algebra R Γ(T, B) := algebraOfHom t B
  have : Algebra.FiniteType R Γ(T, B) := finiteType_algebraOfHom t B aff
  have : IsNoetherianRing Γ(T, B) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨j, sq, _⟩ := exists_isPullback_snd_specMap_algebraOfHom c t B aff
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have chart : j.opensRange = π ⁻¹ᵁ B := by
    apply TopologicalSpace.Opens.ext
    change Set.range j = π ⁻¹' (B : Set T)
    rw [← sq.isoPullback_hom_fst]
    change Set.range (pullback.fst π aff.fromSpec ∘ sq.isoPullback.hom) = _
    rw [Set.range_comp, sq.isoPullback.hom.surjective.range_eq, Set.image_univ,
      Scheme.Pullback.range_fst, aff.range_fromSpec]
  obtain ⟨D, _⟩ := h𝔉 0
  let atlas := D.baseChangeData Γ(T, B)
  let q := pullback.snd c (specMap R Γ(T, B))
  have localLine := line.pullback j
  rw [← chart]
  apply lift_on_open_chart j q atlas.twoAffineOpenCover S hs line e
  apply subsingleton_H1_sectionsOf_of_forall_field q atlas.twoAffineOpenCover _
    localLine.exists_trivialization
      (atlas.finite_H0_H1_sectionsOf _ localLine.exists_trivialization).2
  intro K _ _
  let s := specMap Γ(T, B) K
  obtain ⟨W, _, ⟨h⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c t (F ⊗ p.ker.module) (s ≫ aff.fromSpec) (pullback.snd q s) _
    ((IsPullback.of_hasPullback q s).paste_horiz sq) _
    ((Scheme.Modules.pullbackComp (pullback.fst q s) j).app _)
      (atlas.twoAffineOpenCover.pullback q K)
  exact h.toEquiv.subsingleton_congr.mpr (hfib K (s ≫ aff.fromSpec) W).1

end AlgebraicGeometry.RelPicard
