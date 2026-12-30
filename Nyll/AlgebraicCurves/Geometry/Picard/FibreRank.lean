/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreFinrankH0EqFinrankH1Eq
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.SubsingletonH1FibreSubsingletonH1ResidueFieldChart
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverPullbackSndSpecMapAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteTypeAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivH1SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.ModulePresheafIsClosedSetOfLeCechFinrankBaseChangeResidueField
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Rank loci of the two cohomology groups of a family of curves -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

namespace FibreRank

open Scheme.TwoAffineOpenCover

/-- The two ranks measured on a pair of affine charts. -/
def dim {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (M : X.Modules) (W : X.TwoAffineOpenCover) : Fin 2 → ℕ
  | 0 => Module.finrank k (W.sectionsOf p M).H0
  | 1 => Module.finrank k (W.sectionsOf p M).H1

theorem independent {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsSeparated p] (M : X.Modules) (line : Scheme.Modules.IsInvertible M)
    (V W : X.TwoAffineOpenCover) (i : Fin 2) : dim p M V i = dim p M W i := by
  fin_cases i
  · obtain ⟨a, _⟩ := V.exists_linearEquiv_sectionsOf_H0 p M
    obtain ⟨b, _⟩ := W.exists_linearEquiv_sectionsOf_H0 p M
    exact (a.symm.trans b).finrank_eq
  · obtain ⟨e⟩ := nonempty_linearEquiv_H1_sectionsOf_of_isSeparated p M
      line.exists_trivialization V W
    exact e.finrank_eq

variable {R : Type u} [CommRing R] {C T : Scheme.{u}}
  (c : C ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R)) (M : (pullback c t).Modules)

/-- Any field point above a given prime gives the same ranks as the ordered
Čech complex over its residue field. Both ranks use the same cover. -/
theorem compare (line : Scheme.Modules.IsInvertible M)
    {A : Type u} [CommRing A] (j : Spec (.of A) ⟶ T) [IsOpenImmersion j]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) (f : X ⟶ pullback c t)
    (sq : IsPullback f p (pullback.snd c t) j) (V : X.TwoAffineOpenCover)
    (x : PrimeSpectrum A) {k : Type u} [Field k] (s : Spec (.of k) ⟶ T)
    (eq : s (IsLocalRing.closedPoint k) = j x) :
    ∃ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover, ∀ i : Fin 2,
      dim (fibreAt c t s) (fibreModule c t s M) W i =
        (Scheme.Modules.toOModulePresheaf (pullback.snd p (specMap A x.asIdeal.ResidueField))
          ((Scheme.Modules.pullback (pullback.fst p (specMap A x.asIdeal.ResidueField))).obj
            ((Scheme.Modules.pullback f).obj M))).cechFinrank
          (V.toOrderedAffineCover.baseChange p x.asIdeal.ResidueField) i.val := by
  obtain ⟨alg, rfl⟩ := point_over_open_prime j x s eq
  let r := specMap A x.asIdeal.ResidueField
  let U := V.pullback p x.asIdeal.ResidueField
  obtain ⟨e, triangle, _, coeff⟩ := Scheme.Modules.exists_iso_pullback_of_isPullback
    (pullback.snd c t) p f j sq r
  let N := (Scheme.Modules.pullback (pullback.fst p r)).obj ((Scheme.Modules.pullback f).obj M)
  let F := Scheme.Modules.toOModulePresheaf (pullback.snd p r) N
  obtain ⟨B, _, _, ⟨a⟩, ⟨b⟩⟩ := exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t (r ≫ j)) (pullback.snd p r) e triangle U N _ (coeff M).some
  obtain ⟨W, ranks⟩ :=
    exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq c t (r ≫ j) B k
  refine ⟨W, fun i => ?_⟩
  rw [← toOrderedAffineCover_pullback]
  fin_cases i
  · exact ((ranks M line).1.trans a.finrank_eq).trans (F.twoChartH0Equiv U).finrank_eq.symm
  · exact ((ranks M line).2.trans b.finrank_eq).trans (F.twoChartHSuccZeroEquiv U).finrank_eq.symm

/-- A rank condition can be tested on any field lifting a point and any
suitable pair of charts there. Use semicontinuity for the full Čech complex
before passing to two charts. -/
theorem closed_of_test [IsNoetherianRing R] [IsProper c] [Flat c] [LocallyOfFiniteType t]
    (V : C.TwoAffineOpenCover) (line : Scheme.Modules.IsInvertible M) (i : Fin 2) (n : ℕ)
    (Z : Set T) (test : ∀ (x : T) (d : ℕ),
      (∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T), s (IsLocalRing.closedPoint k) = x →
        ∃ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
          dim (fibreAt c t s) (fibreModule c t s M) W i = d) → (x ∈ Z ↔ n ≤ d)) :
    IsClosed Z := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨B, aff, mem, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show x ∈ (⊤ : T.Opens) from trivial)
  let : Algebra R Γ(T, B) := algebraOfHom t B
  have : Algebra.FiniteType R Γ(T, B) := finiteType_algebraOfHom t B aff
  have : IsNoetherianRing Γ(T, B) := Algebra.FiniteType.isNoetherianRing R _
  have : IsOpenImmersion aff.fromSpec := aff.isOpenImmersion_fromSpec
  obtain ⟨f, square, _⟩ := exists_isPullback_snd_specMap_algebraOfHom c t B aff
  let p := pullback.snd c (specMap R Γ(T, B))
  let U := V.pullback c Γ(T, B)
  have loc :=
    OModulePresheaf.isClosed_setOf_le_cechFinrank_baseChange_residueField_of_locallyTrivial
    p _ (line.pullback f).exists_trivialization U.toOrderedAffineCover i.val n
  have pre : IsClosed (aff.fromSpec ⁻¹' Z) := by
    refine Eq.mp (congrArg IsClosed ?_) loc
    ext a
    refine (test (aff.fromSpec a) _ ?_).symm
    intro k _ s hs
    obtain ⟨W, all⟩ := compare c t M line aff.fromSpec p f square U a s hs
    exact ⟨W, all i⟩
  have op : IsOpen (aff.fromSpec ⁻¹' Zᶜ) := pre.isOpen_compl
  refine ⟨_, Set.image_preimage_subset _ _, aff.fromSpec.isOpenEmbedding.isOpenMap _ op, ?_⟩
  obtain ⟨a, rfl⟩ : x ∈ Set.range aff.fromSpec := by rw [aff.range_fromSpec]; exact mem
  exact ⟨a, hx, rfl⟩

theorem closed_forall [IsNoetherianRing R] [IsProper c] [Flat c] [LocallyOfFiniteType t]
    (V : C.TwoAffineOpenCover) (line : Scheme.Modules.IsInvertible M) (i : Fin 2) (n : ℕ) :
    IsClosed {x : T | ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T),
      s (IsLocalRing.closedPoint k) = x →
        ∀ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
          n ≤ dim (fibreAt c t s) (fibreModule c t s M) W i} := by
  apply closed_of_test c t M V line i n
  intro x d ranks
  constructor
  · intro h
    let k := T.residueField x
    let s := T.fromSpecResidueField x
    have hs := Scheme.fromSpecResidueField_apply x (IsLocalRing.closedPoint k)
    obtain ⟨W, eq⟩ := ranks k s hs
    exact (h k s hs W).trans_eq eq
  · intro lower k _ s hs W
    obtain ⟨U, eq⟩ := ranks k s hs
    have sep : IsSeparated (fibreAt c t s) := inferInstanceAs
      (IsSeparated (pullback.snd (pullback.snd c t) s))
    exact lower.trans_eq (eq.symm.trans
      (independent _ _ (line.pullback (pullback.fst (pullback.snd c t) s)) U W i))

end FibreRank

end AlgebraicGeometry.RelPicard

end
