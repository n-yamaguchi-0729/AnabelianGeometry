/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.FibreRank
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.IsoTensorUnitFibrewiseAlgebraicEquivalence
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBijectiveAlgebraMapSectionsBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0UnitFibreEqOne
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # The triviality locus as a rank condition -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory

section Fibre

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {t : T ⟶ Spec (.of R)}

/-- The triviality test can be applied directly to a class before selecting a
geometric model for the fibre. -/
theorem fibreModule_trivial_iff (M : RigidifiedLineBundle c ε t)
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ T) :
    Nonempty (fibreModule c t s M.L ≅ 𝟙_ _) ↔
    Nonempty ((M.pullbackAlong (⟨s, rfl⟩ : SchemeHomOver (s ≫ t) t)).L ≅ 𝟙_ _) := by
  let e := fibreIso c t s (s ≫ t) rfl
  let i := fibreModuleIso c t s (s ≫ t) rfl M.L
  constructor
  · intro h
    exact h.map fun j => Scheme.Modules.isoPullbackInvOfIso e i ≪≫
      (Scheme.Modules.pullback e.inv).mapIso j ≪≫ Scheme.Modules.pullbackUnitIso _
  · intro h
    exact h.map fun j => i ≪≫ (Scheme.Modules.pullback e.hom).mapIso j ≪≫
      Scheme.Modules.pullbackUnitIso _

end Fibre

theorem closed_triviality_of_nonzero_sections
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
          (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤)))
    (hfib : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : (pullback c x).Modules), Scheme.Modules.IsInvertible L →
      IsAlgEquivZero (pullback.snd c x) L →
      ∀ s : 𝟙_ (pullback c x).Modules ⟶ L, s ≠ 0 → Nonempty (L ≅ 𝟙_ (pullback c x).Modules))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L) :
    IsClosed {x : T | ∃ (k : Type u) (_ : Field k) (s : Spec (CommRingCat.of k) ⟶ T),
      s.base (IsLocalRing.closedPoint k) = x ∧
        Nonempty (fibreModule c t s L.L ≅ 𝟙_ (pullback (pullback.snd c t) s).Modules)} := by
  apply FibreRank.closed_of_test c t L.L 𝒱 L.isInvertible 0 1
  intro x d ranks
  constructor
  · rintro ⟨k, _, s, hx, ⟨i⟩⟩
    obtain ⟨W, eq⟩ := ranks k s hx
    have unit := Scheme.TwoAffineOpenCover.finrank_H0_unit_fibre_eq_one_of_bijective_sections
      c hH0 t k s W
    exact le_of_eq (unit.symm.trans
      ((W.finrank_sectionsOf_H0_H1_congr (fibreAt c t s) i.symm).1.trans eq))
  · intro positive
    let K := AlgebraicClosure (T.residueField x)
    let s := Scheme.TwoAffineOpenCover.specMap (T.residueField x) K ≫ T.fromSpecResidueField x
    have hx : s (IsLocalRing.closedPoint K) = x := Scheme.fromSpecResidueField_apply x _
    obtain ⟨W, eq⟩ := ranks K s hx
    refine ⟨K, inferInstance, s, hx, (fibreModule_trivial_iff L s).mpr ?_⟩
    let u : SchemeHomOver (s ≫ t) t := ⟨s, rfl⟩
    let p := pullback.snd c (s ≫ t)
    let N := L.pullbackAlong u
    let e := fibreIso c t s (s ≫ t) rfl
    let i := Scheme.Modules.isoPullbackInvOfIso e (fibreModuleIso c t s (s ≫ t) rfl L.L)
    obtain ⟨V, _, _, ⟨a⟩, _⟩ :=
      Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso p (fibreAt c t s)
        e.symm (fibreIso_inv_fibreAt c t s (s ≫ t) rfl) W _ N.L i
    obtain ⟨σ, ne⟩ := nonzeroHom_of_positiveH0 p V N.L
      (positive.trans_eq (a.finrank_eq.trans eq).symm)
    exact hfib K (s ≫ t) N.L N.isInvertible (hL.pullback u).overField σ ne

theorem isClosed_setOf_exists_fibreModule_iso_unit
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L) :
    IsClosed {x : T | ∃ (k : Type u) (_ : Field k) (s : Spec (CommRingCat.of k) ⟶ T),
      s.base (IsLocalRing.closedPoint k) = x ∧
        Nonempty (fibreModule c t s L.L ≅ 𝟙_ (pullback (pullback.snd c t) s).Modules)} := by
  have : Smooth c := SmoothOfRelativeDimension.smooth (n := 1) (f := c)
  obtain ⟨charts, _⟩ := h𝔉 1
  refine closed_triviality_of_nonzero_sections R c charts.twoAffineOpenCover ε
    (SmoothProperCurve.bijective_algebraMap_sections_baseChange_of_finiteMapData R c ε h𝔉)
    ?_ t L hL
  intro K _ _ s N inv degree σ ne
  have : SmoothOfRelativeDimension 1 (pullback.snd c s) :=
    SmoothOfRelativeDimension.pullback_snd 1 c s
  have : IsIntegral (pullback c s) := GeometricallyIntegral.geometrically_isIntegral
    (f := c) s (pullback.fst c s) (pullback.snd c s) (IsPullback.of_hasPullback c s)
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K (pullback.snd c s)
  exact IsAlgEquivZero.nonempty_iso_tensorUnit_of_ne_zero (pullback.snd c s) V inv degree σ ne

end AlgebraicGeometry.RelPicard

end
