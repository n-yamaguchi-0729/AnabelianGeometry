/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverPullbackSndSpecMapAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteTypeAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsOpenSetOfSubsingletonH1Fibre
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.SubsingletonH1FibreSubsingletonH1ResidueFieldChart

/-! Openness of the locus where first cohomology vanishes. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

/-- Universal test at one point. -/
def vanishesAt {R : Type u} [CommRing R] {C T : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R)) (M : (pullback c t).Modules) (x : T) : Prop :=
  ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T), s (IsLocalRing.closedPoint k) = x →
    ∀ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
      Subsingleton (W.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1

theorem vanishesAt_iff_field
    {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsSeparated c]
    (V : C.TwoAffineOpenCover) (t : T ⟶ Spec (.of R)) (M : (pullback c t).Modules)
    (line : Scheme.Modules.IsInvertible M) {k : Type u} [Field k] (s : Spec (.of k) ⟶ T) :
    vanishesAt c t M (s (IsLocalRing.closedPoint k)) ↔
      ∀ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
        Subsingleton (W.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 := by
  refine ⟨fun h => h k s rfl, ?_⟩
  intro h K _ u e
  obtain ⟨B, aff, mem, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show s (IsLocalRing.closedPoint k) ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨p, hp⟩ : s (IsLocalRing.closedPoint k) ∈ Set.range aff.fromSpec := by
    rw [aff.range_fromSpec]
    exact mem
  let : Algebra R Γ(T, B) := algebraOfHom t B
  have : IsOpenImmersion aff.fromSpec := aff.isOpenImmersion_fromSpec
  obtain ⟨g, sq, -⟩ := exists_isPullback_snd_specMap_algebraOfHom c t B aff
  have transfer {L : Type u} [Field L] :=
    chart_vanishing_iff c t M line aff.fromSpec _ g sq (V.pullback c Γ(T, B)) p (k := L)
  exact (transfer u (e.trans hp.symm)).mpr ((transfer s hp.symm).mp h)

theorem isOpen_setOf_forall_fibre_subsingleton_H1_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] (𝒱 : C.TwoAffineOpenCover)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M) :
    IsOpen {x : T | ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
      s.base (IsLocalRing.closedPoint k) = x →
        ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
          Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1} := by
  change IsOpen {x | vanishesAt c t M x}
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨B, aff, mem, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show x ∈ (⊤ : T.Opens) from trivial)
  let : Algebra R Γ(T, B) := algebraOfHom t B
  have : Algebra.FiniteType R Γ(T, B) := finiteType_algebraOfHom t B aff
  have : IsNoetherianRing Γ(T, B) := Algebra.FiniteType.isNoetherianRing R _
  have : IsOpenImmersion aff.fromSpec := aff.isOpenImmersion_fromSpec
  obtain ⟨g, sq, -⟩ := exists_isPullback_snd_specMap_algebraOfHom c t B aff
  have loc := isOpen_setOf_subsingleton_H1_fibre (pullback.snd c (specMap R Γ(T, B)))
    (𝒱.pullback c Γ(T, B)) _ (hM.pullback g)
  have pre : IsOpen (aff.fromSpec ⁻¹' {x | vanishesAt c t M x}) := by
    refine Eq.mp (congrArg IsOpen ?_) loc
    ext p
    let s := T.fromSpecResidueField (aff.fromSpec p)
    have hs := Scheme.fromSpecResidueField_apply (aff.fromSpec p)
      (IsLocalRing.closedPoint (T.residueField (aff.fromSpec p)))
    change _ ↔ vanishesAt c t M (aff.fromSpec p)
    exact (chart_vanishing_iff c t M hM aff.fromSpec _ g sq (𝒱.pullback c Γ(T, B))
      p s hs).symm.trans ((vanishesAt_iff_field c 𝒱 t M hM s).symm.trans
        (iff_of_eq (congrArg (vanishesAt c t M) hs)))
  refine ⟨_, Set.image_preimage_subset _ _, aff.fromSpec.isOpenEmbedding.isOpenMap _ pre, ?_⟩
  obtain ⟨p, rfl⟩ : x ∈ Set.range aff.fromSpec := by rw [aff.range_fromSpec]; exact mem
  exact ⟨p, hx, rfl⟩

theorem isOpen_setOf_forall_fibre_subsingleton_H1
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M) :
    IsOpen {x : T | ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
      s.base (IsLocalRing.closedPoint k) = x →
        ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
          Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1} := by
  obtain ⟨D, _⟩ := h𝔉 0
  exact isOpen_setOf_forall_fibre_subsingleton_H1_of_twoAffineOpenCover R c D.twoAffineOpenCover
    t M hM

end AlgebraicGeometry.RelPicard
