/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySectionsFinite
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationBaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafBaseScalars

/-! # Enlarging the linear system of a quasi-finite projective map

Consider a pair of projective charts. Inverting one linear combination of
the new ratios puts the entire old coordinate image in the new image.
Quasi-finiteness passes to larger images, since passing from the source
ring to its image is a finite quotient.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HomogeneousLocalization Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation

private theorem largerImage {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    (a : A →+* D) (b : B →+* D) (ha : a.QuasiFinite) (h : ∀ z, a z ∈ b.range) :
    b.QuasiFinite := by
  have inc : b.range.subtype.QuasiFinite :=
    RingHom.QuasiFinite.of_comp (f := b.range.subtype) (g := a.codRestrict b.range h) ha
  exact inc.comp (RingHom.QuasiFinite.of_finite
    (RingHom.Finite.of_surjective b.rangeRestrict b.rangeRestrict_surjective))

/-- Membership after localization only requires clearing one factor. -/
private theorem clearFactor {B D : Type u} [CommRing B] [CommRing D]
    (b : B →+* D) (t : B) (ht : IsUnit (b t)) (z : D) (y : B)
    (eq : z * b t = b y) :
    z ∈ (IsLocalization.Away.lift (S := Localization.Away t) t (g := b) ht).range := by
  let l := IsLocalization.Away.lift (S := Localization.Away t) t (g := b) ht
  let r := algebraMap B (Localization.Away t)
  have val (x : B) : l (r x) = b x := IsLocalization.Away.lift_eq t ht x
  refine ⟨r y * IsLocalization.Away.invSelf t, ?_⟩
  change l _ = z
  rw [map_mul, val, ← eq, mul_assoc]
  have one : b t * l (IsLocalization.Away.invSelf t) = 1 := by
    rw [← val t, ← map_mul]
    exact (congrArg l (IsLocalization.Away.mul_invSelf t)).trans (map_one l)
  rw [one, mul_one]

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules}
    {f : X ⟶ Spec (.of R)} {n m : ℕ} (d : M.ProjPresentation f n) (e : M.ProjPresentation f m)

private abbrev Chart (R : Type u) [CommRing R] {n : ℕ} (i : Fin (n + 1)) :=
  Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)

private def chartMap (i : Fin (n + 1)) {V : X.Opens} (k : V ≤ d.chartOpen i) :
    Chart R i →+* Γ(X, V) :=
  (d.toProj.appLE (ProjSpace.standardOpen R n i) V k).hom.comp
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)).hom

private theorem chartScalar (i : Fin (n + 1)) {V : X.Opens} (k : V ≤ d.chartOpen i) (r : R) :
    chartMap d i k (algebraMap R _ r) = f.sectionsRingMap V r := by
  have h := d.toProj.sectionsRingMap_comp (ProjSpace.π R n) (V := ProjSpace.standardOpen R n i) k
  rw [d.toProj_π] at h
  have coeff := ProjSpace.projectiveChart_constToPresheaf R n i
  change (ProjSpace.π R n).sectionsRingMap (ProjSpace.standardOpen R n i) = _ at coeff
  rw [coeff, Category.assoc] at h
  exact ConcreteCategory.congr_hom h r

private theorem chartCriterion (i : Fin (n + 1)) {V : X.Opens} (k : V ≤ d.chartOpen i) :
    (chartMap d i k).QuasiFinite ↔
      (d.toProj.appLE (ProjSpace.standardOpen R n i) V k).hom.QuasiFinite := by
  unfold chartMap
  apply RingHom.QuasiFinite.comp_iff
  apply RingHom.QuasiFinite.of_finite
  apply RingHom.Finite.of_surjective
  let u := Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (MvPolynomial.X i) (X_mem_one R n i) one_pos
  exact (ConcreteCategory.bijective_of_isIso u.hom).surjective

private abbrev coord {V : X.Opens} (i : Fin (n + 1)) : Γ(M, V) :=
  M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (d.σ i)

private theorem compareCharts (i : Fin (n + 1)) (j : Fin (m + 1)) {V : X.Opens}
    (k : V ≤ d.chartOpen i) (l : V ≤ e.chartOpen j)
    (span : ∀ s, ∃ b : Chart R j, chartMap e j l b • coord e (V := V) j = coord d s)
    (qa : (chartMap d i k).QuasiFinite) : (chartMap e j l).QuasiFinite := by
  let a := chartMap d i k
  let b := chartMap e j l
  obtain ⟨t, ht⟩ := span i
  have unique := (e.frame j V l).injective
  have unit : IsUnit (b t) := by
    obtain ⟨v, hv, ev⟩ := ((e.framing j).mono l).exists_isUnit_smul_eq
      ((d.framing i).mono k) (W := V) le_top le_rfl
    exact (show b t = v from unique (ht.trans ev.symm)).symm ▸ hv
  let g := IsLocalization.Away.lift (S := Localization.Away t) t (g := b) unit
  have contains (x : Chart R i) : a x ∈ g.range := by
    have hx : x ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R n i)) := by
      rw [ProjSpace.adjoin_range_ratio]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
    | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v
    | algebraMap r =>
      refine ⟨algebraMap (Chart R j) _ (algebraMap R _ r), ?_⟩
      exact (IsLocalization.Away.lift_eq t unit _).trans
        ((chartScalar e j l r).trans (chartScalar d i k r).symm)
    | mem _ h =>
      obtain ⟨s, rfl⟩ := h
      obtain ⟨y, hy⟩ := span s
      apply clearFactor b t unit _ y
      apply unique
      change (a _ * b t) • coord e (V := V) j = b y • coord e j
      rw [mul_smul, ht]
      exact (d.ratioOn rfl i s k).trans hy.symm
  have qg := largerImage a g qa contains
  have qt := RingHom.QuasiFinite.holdsForLocalizationAway (Localization.Away t) t
  have eq : g.comp (algebraMap (Chart R j) (Localization.Away t)) = b :=
    IsLocalization.Away.lift_comp t unit
  change b.QuasiFinite
  rw [← eq]
  exact qg.comp qt

theorem locallyQuasiFinite_of_forall_exists_eq_sum_smul
    [LocallyQuasiFinite d.toProj]
    (h : ∀ i : Fin (n + 1), ∃ c : Fin (m + 1) → R,
      d.σ i = ∑ j, (f.appTop ((Scheme.ΓSpecIso (.of R)).inv (c j))) • e.σ j) :
    LocallyQuasiFinite e.toProj := by
  classical
  have localize : RingHom.StableUnderCompositionWithLocalizationAwaySource @RingHom.QuasiFinite :=
    (RingHom.QuasiFinite.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.QuasiFinite.holdsForLocalizationAway).1
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyQuasiFinite) localize]
  intro x
  have top : x ∈ (⊤ : X.Opens) := trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (d.chartOpen_cover.ge top)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (e.chartOpen_cover.ge top)
  let W := d.chartOpen i ⊓ e.chartOpen j
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, k⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ W from ⟨hi, hj⟩) W.is_open'
  have ki : V ≤ d.chartOpen i := k.trans inf_le_left
  have kj : V ≤ e.chartOpen j := k.trans inf_le_right
  refine ⟨⟨_, Proj.isAffineOpen_basicOpen _ (MvPolynomial.X j) (X_mem_one R m j) one_pos⟩,
    ⟨V, hV⟩, hx, kj, (chartCriterion e j kj).mp ?_⟩
  refine compareCharts d e i j ki kj ?_ ((chartCriterion d i ki).mpr ?_)
  · intro s
    obtain ⟨c, hc⟩ := h s
    refine ⟨∑ r, algebraMap R _ (c r) * ProjSpace.ratio R m j r, ?_⟩
    unfold coord
    rw [hc, map_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, mul_smul, chartScalar, M.map_smul]
    exact congrArg (fun z : Γ(M, V) => f.sectionsRingMap V (c r) • z)
      (e.ratioOn rfl j r kj)
  · exact HasRingHomProperty.appLE @LocallyQuasiFinite d.toProj inferInstance
      ⟨_, Proj.isAffineOpen_basicOpen _ (MvPolynomial.X i) (X_mem_one R n i) one_pos⟩ ⟨V, hV⟩ ki

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
