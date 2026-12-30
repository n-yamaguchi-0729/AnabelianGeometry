/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricBoundCriterion
public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch
public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence

/-! # Geometric degree tests in a fixed positive transcendence degree -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

universe u v w z u' v'

/-- The finite collections of geometric degree tests in dimension `d`.
Only one direction and one common isomorphism per collection are required. -/
def GeometricBoundsAt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) (L : Type v) (A : Type w) (B : Type z)
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L] [Algebra (ZMod p) A],
    Algebra.trdeg (ZMod p) K = d → Algebra.trdeg (ZMod p) L = d →
    ∀ (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (s : Finset (OpenSubgroup Gal(A/perfectClosure K A))),
      ∃ e : B ≃+* A, ∀ H ∈ s, GeometricLevelBound p φ e H

variable (p : ℕ) [Fact p.Prime]

private theorem infinite_of_succ_trdeg (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    {d : ℕ} (hd : Algebra.trdeg k K = ↑(d + 1)) : Infinite K := by
  have : Algebra.Transcendental k K :=
    trdeg_ne_zero_iff.mp (by rw [hd]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  exact Algebra.Transcendental.infinite k K

/-- In every positive dimension the geometric tests are equivalent to
realization, with no a priori choice of a conjugating isomorphism. -/
theorem realizationAt_succ_iff_geometric_bounds (d : ℕ) :
    RealizationAt.{u, v, w, z} p (d + 1) ↔ GeometricBoundsAt.{u, v, w, z} p (d + 1) := by
  constructor
  · intro h K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK hL φ
    exact (realization_iff_finite_geometric_bounds p φ).mp (h K L A B hK hL φ)
  intro h K L A B _ _ _ _ _ _ _ _ _ _ _ _ hK hL φ
  have : Infinite K := infinite_of_succ_trdeg (ZMod p) hK
  have : Infinite L := infinite_of_succ_trdeg (ZMod p) hL
  let _ : Algebra (ZMod p) A := Algebra.compHom A (algebraMap (ZMod p) K)
  exact (realization_iff_finite_geometric_bounds p φ).mpr (h K L A B hK hL φ)

/-- Realization over the prime field in each positive transcendence degree
is equivalent to the full outer correspondence over arbitrary finite
ground fields. Only the source is required to be infinite, since the
group isomorphism detects dimension and characteristic. -/
theorem outerMap_bijective_iff_realizationAt :
    (∀ (K : Type u) (L : Type v) (A : Type w) (B : Type z)
      [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
      [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [CharP K p]
      (k : Type u') (l : Type v') [Field k] [Field l] [Finite k] [Finite l]
      [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L],
      Function.Bijective (outerMap (K := K) (L := L) (A := A) (B := B) p)) ↔
      ∀ d : ℕ, RealizationAt.{u, v, w, z} p (d + 1) := by
  constructor
  · intro h d K L A B _ _ _ _ _ _ _ _ _ _ _ _ hK _ φ
    have : Infinite K := infinite_of_succ_trdeg (ZMod p) hK
    have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
    let k := ULift.{u'} (ZMod p)
    let l := ULift.{v'} (ZMod p)
    let _ : Algebra k K := ULift.algebra' (ZMod p) K
    let _ : Algebra l L := ULift.algebra' (ZMod p) L
    have : IsScalarTower (ZMod p) k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
    have : IsScalarTower (ZMod p) l L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
    have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp (ZMod p) k K
    have : Algebra.EssFiniteType l L := Algebra.EssFiniteType.of_comp (ZMod p) l L
    exact (surjective_iff_realization p).mp (h K L A B k l).2 φ
  intro h K L A B _ _ _ _ _ _ _ _ _ _ k l _ _ _ _ _ _ _ _
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  let _ : Algebra (ZMod p) k := ZMod.algebra _ _
  let _ : Algebra (ZMod p) K := Algebra.compHom K (algebraMap (ZMod p) k)
  have : IsScalarTower (ZMod p) k K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType (ZMod p) K := Algebra.EssFiniteType.comp (ZMod p) k K
  refine ⟨outerMap_injective (k := k), (surjective_iff_realization p).mpr ?_⟩
  intro φ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 (ZMod p) K)
  cases d with
  | zero =>
    rw [Nat.cast_zero] at hd
    have := trdeg_eq_zero_iff.mp hd
    have : Module.Finite (ZMod p) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Finite K := Module.finite_of_finite (ZMod p)
    exact False.elim (not_finite K)
  | succ d =>
    have : Infinite L := infinite_of_succ_trdeg l (trdeg_nat_of_iso (ZMod p) l φ hd)
    have he := ringChar_eq_of_iso (k := k) (l := l) φ
    have : CharP L p := (ringChar.eq_iff (R := L)).mp (he.symm.trans (ringChar.eq K p))
    have : CharP l p := (algebraMap l L).charP (algebraMap l L).injective p
    let _ : Algebra (ZMod p) l := ZMod.algebra _ _
    let _ : Algebra (ZMod p) L := Algebra.compHom L (algebraMap (ZMod p) l)
    have : IsScalarTower (ZMod p) l L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.EssFiniteType (ZMod p) L := Algebra.EssFiniteType.comp (ZMod p) l L
    exact h d K L A B hd (trdeg_nat_of_iso (ZMod p) (ZMod p) φ hd) φ

/-- The positive-dimensional realization family splits into its curve
case and the geometric tests needed in the successor step. -/
theorem realizationAt_induction_iff :
    (∀ d : ℕ, RealizationAt.{u, v, w, z} p (d + 1)) ↔
      RealizationAt.{u, v, w, z} p 1 ∧
      ∀ d : ℕ, RealizationAt.{u, v, w, z} p (d + 1) →
        GeometricBoundsAt.{u, v, w, z} p (d + 2) := by
  refine ⟨fun h ↦ ⟨h 0, fun d _ ↦ (realizationAt_succ_iff_geometric_bounds p (d + 1)).mp
    (h (d + 1))⟩, ?_⟩
  rintro ⟨h₁, h⟩ d
  induction d with
  | zero => exact h₁
  | succ d ih => exact (realizationAt_succ_iff_geometric_bounds p (d + 1)).mpr (h d ih)

end Nyll.NeukirchUchida.Positive
