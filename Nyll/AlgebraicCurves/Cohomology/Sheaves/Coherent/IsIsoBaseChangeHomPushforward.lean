/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeIsomorphism
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoBaseChangeHomTwoAffineCover
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverPullbackSndSpecMapAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteTypeAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf

/-! Base change for the pushforward of a line bundle. -/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace JacobianVarieties.Picard.Proofs.IsIso_baseChangeHom_pushforward_of_forall_fibre.PFBCSketch

export AlgebraicGeometry.RelPicard (isPullback_baseChangeSnd)

variable {R : Type u} [CommRing R]

theorem fromSpec_comp_eq_specMap {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (W : T.Opens)
    (hW : IsAffineOpen W) :
    let : Algebra R Γ(T, W) := Scheme.TwoAffineOpenCover.algebraOfHom t W
    hW.fromSpec ≫ t = Scheme.TwoAffineOpenCover.specMap R Γ(T, W) :=
  (Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp t hW).symm

end JacobianVarieties.Picard.Proofs.IsIso_baseChangeHom_pushforward_of_forall_fibre.PFBCSketch

namespace AlgebraicGeometry.RelPicard

/-- The vanishing test for a flat proper family is stable on any affine chart of the base.
Use the canonical pullback of that chart for the new source. -/
theorem baseChangeChartOfFibreH1 {X T : Scheme.{u}} (π : X ⟶ T)
    (F : X.Modules) (line : Scheme.Modules.IsInvertible F)
    (zero : ∀ (K : Type u) [Field K] (x : Spec (.of K) ⟶ T)
      (V : (pullback π x).TwoAffineOpenCover),
      Subsingleton (V.sectionsOf (pullback.snd π x)
        ((Scheme.Modules.pullback (pullback.fst π x)).obj F)).H1)
    {A : Type u} [CommRing A] [IsNoetherianRing A] {Y : Scheme.{u}}
    (ρ : Y ⟶ Spec (.of A)) [IsProper ρ] [Flat ρ] (V : Y.TwoAffineOpenCover)
    {j : Spec (.of A) ⟶ T} {i : Y ⟶ X} (sq : IsPullback i ρ π j)
    (B : Type u) [CommRing B] [Algebra A B] :
    IsIso ((baseChangeNatTrans
      (IsPullback.of_hasPullback ρ (Scheme.TwoAffineOpenCover.specMap A B)).w).app
      ((Scheme.Modules.pullback i).obj F)) := by
  let L := (Scheme.Modules.pullback i).obj F
  have trivializations := (line.pullback i).exists_trivialization
  have finite := OModulePresheaf.cechFinite_ofModules_of_locallyTrivial ρ L trivializations
    V.toOrderedAffineCover
  refine Scheme.Modules.isIso_baseChangeHom_of_twoAffineOpenCover ρ V L trivializations
    ((OModulePresheaf.cechFinite_toOrderedAffineCover_iff _ V).mp finite) ?_ B _ _
    (IsPullback.of_hasPullback _ _)
  intro K _ _
  let s := Scheme.TwoAffineOpenCover.specMap A K
  obtain ⟨e, over, _, restrict⟩ := Scheme.Modules.exists_iso_pullback_of_isPullback π ρ i j sq s
  obtain ⟨W, _, _, _, ⟨eqv⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    _ _ e over (V.pullback ρ K) _ _ (restrict F).some
  have : Subsingleton (W.sectionsOf (pullback.snd π (s ≫ j))
      ((Scheme.Modules.pullback (pullback.fst π (s ≫ j))).obj F)).H1 := zero K _ W
  exact eqv.symm.toEquiv.subsingleton

/-- Only first cohomology enters the comparison for a line bundle. -/
theorem baseChangeIsoOfFibreH1
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      [LocallyOfFiniteType t]
    (ψ : SchemeHomOver t' t) (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1) :
    IsIso ((baseChangeNatTrans
      (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ))).app F) := by
  refine Scheme.Modules.isIso_baseChangeHom_of_forall_exists_isPullback
    (isPullback_baseChangeSnd c ψ) F ?_
  intro p
  obtain ⟨U, hu, mem, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show ψ.val.base p ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨V, hv, here, sub⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T'.isBasis_affineOpens
    (show p ∈ ψ.val ⁻¹ᵁ U from mem)
  let : Algebra R Γ(T, U) := Scheme.TwoAffineOpenCover.algebraOfHom t U
  let : Algebra Γ(T, U) Γ(T', V) := (ψ.val.appLE U V sub).hom.toAlgebra
  have : Algebra.FiniteType R Γ(T, U) := Scheme.TwoAffineOpenCover.finiteType_algebraOfHom t U hu
  have : IsNoetherianRing Γ(T, U) := Algebra.FiniteType.isNoetherianRing R _
  let ρ := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, U))
  let a := Scheme.TwoAffineOpenCover.specMap Γ(T, U) Γ(T', V)
  obtain ⟨i, sq, _⟩ := Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom c t U hu
  refine ⟨U, V, here, _, _, _, pullback ρ a, hu.isoSpec.symm, hv.isoSpec.symm, a, ?_,
    ρ, i, sq, pullback.snd ρ a, pullback.fst ρ a, IsPullback.of_hasPullback ρ a,
    baseChangeChartOfFibreH1 (pullback.snd c t) F hF hfib ρ (𝒱.pullback c Γ(T, U)) sq Γ(T', V)⟩
  rw [Iso.symm_hom, Iso.symm_hom, IsAffineOpen.isoSpec_inv_ι (hU := hv),
    IsAffineOpen.isoSpec_inv_ι (hU := hu)]
  change _ = Spec.map (CommRingCat.ofHom (ψ.val.appLE U V sub).hom) ≫ hu.fromSpec
  rw [CommRingCat.ofHom_hom]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec ψ.val hu hv sub).symm

theorem isIso_baseChangeHom_pushforward_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      [LocallyOfFiniteType t]
    (ψ : SchemeHomOver t' t) (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n :
      ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    IsIso ((baseChangeNatTrans
      (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ))).app F) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  exact baseChangeIsoOfFibreH1 R c (h𝔉 0).choose.twoAffineOpenCover ψ F hF
    (fun k _ s V => (hfib k s V).1)

end AlgebraicGeometry.RelPicard
