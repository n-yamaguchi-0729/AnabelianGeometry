/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # A prescribed coordinate in finite transcendence degree -/

public section

namespace AlgebraicCurve

open IntermediateField

/-- Choose the rational function field structure with prescribed
variable over the given coefficient field. -/
theorem algebraic_parameter {k K : Type*} [Field k] [Field K] [Algebra k K]
    {x : K} (hx : Transcendental k x) [Algebra.IsAlgebraic k⟮x⟯ K] :
    ∃ _ : Algebra (RatFunc k) K, IsScalarTower k (RatFunc k) K ∧
      Algebra.IsAlgebraic (RatFunc k) K ∧ algebraMap (RatFunc k) K RatFunc.X = x := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let ρ := (algebraMap k⟮x⟯ K).comp e.toRingEquiv.toRingHom
  let _ : Algebra (RatFunc k) K := ρ.toAlgebra
  let _ : Algebra (RatFunc k) k⟮x⟯ := e.toRingEquiv.toRingHom.toAlgebra
  have : Module.Finite (RatFunc k) k⟮x⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) e.surjective
  have : IsScalarTower (RatFunc k) k⟮x⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨inferInstance, ?_,
    Algebra.IsAlgebraic.trans (RatFunc k) k⟮x⟯ K, RatFunc.algEquivOfTranscendental_X x hx⟩
  apply IsScalarTower.of_algebraMap_eq
  intro y
  change algebraMap k K y = algebraMap k⟮x⟯ K (e (algebraMap k (RatFunc k) y))
  rw [e.commutes, ← IsScalarTower.algebraMap_apply]

/-- Extend `x` to a transcendence basis and absorb the other
coordinates into a finitely generated coefficient field. The ambient
field is algebraic over the resulting rational function field. -/
theorem exists_algebraic_coordinate {R K : Type*} [Field R] [Field K] [Algebra R K]
    [FinTrdeg R K] {x : K} (hx : Transcendental R x) :
    ∃ k : IntermediateField R K, Algebra.EssFiniteType R k ∧
      Algebra.trdeg R k + 1 = Algebra.trdeg R K ∧
      ∃ _ : Algebra (RatFunc k) K, IsScalarTower k (RatFunc k) K ∧
        Algebra.IsAlgebraic (RatFunc k) K ∧ algebraMap (RatFunc k) K RatFunc.X = x := by
  have h : AlgebraicIndepOn R id ({x} : Set K) :=
    (algebraicIndependent_singleton_iff (ι := ↥({x} : Set K)) ⟨x, rfl⟩).mpr hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset h
  let i : s := ⟨x, hxs rfl⟩
  let t := (Subtype.val : s → K) '' {i}ᶜ
  let k := adjoin R t
  have ht : t ∪ {x} = s := by
    change (Subtype.val : s → K) '' {i}ᶜ ∪ {x} = s
    rw [show ({x} : Set K) = Subtype.val '' ({i} : Set s) by simp only [Set.image_singleton, i],
      ← Set.image_union, Set.compl_union_self, Set.image_univ, Subtype.range_coe]
  have hx' : Transcendental k x :=
    transcendental_adjoin_iff.mpr
      (hs.1.transcendental_adjoin (i := i) (s := {i}ᶜ) (fun h ↦ h rfl))
  have halg : Algebra.IsAlgebraic k⟮x⟯ K := by
    change Algebra.IsAlgebraic ((adjoin (adjoin R t) {x}).restrictScalars R) K
    rw [adjoin_adjoin_left, ht]
    have halg := hs.isAlgebraic_field
    rw [Subtype.range_coe] at halg
    exact halg
  have hbasis : IsTranscendenceBasis k (fun _ : Unit ↦ x) := by
    have hi : AlgebraicIndependent k (fun _ : Unit ↦ x) :=
      algebraicIndependent_unique_type_iff.mpr hx'
    rw [hi.isTranscendenceBasis_iff_isAlgebraic, Set.range_const, ← isAlgebraic_adjoin_iff_top]
    exact halg
  have hone : Algebra.trdeg k K = 1 := by
    simpa only [Cardinal.mk_unit, Cardinal.lift_one, Cardinal.lift_eq_one] using
      hbasis.lift_cardinalMk_eq_trdeg.symm
  have : Finite s := finite_of_isTranscendenceBasis hs
  have hk : Algebra.EssFiniteType R k :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.toFinite t))
  exact ⟨k, hk, by rw [← hone, trdeg_add_eq], algebraic_parameter hx'⟩

end AlgebraicCurve
