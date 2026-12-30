/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.RingEquiv

/-! # Transport of repartition cohomology with an arbitrary divisor -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
    (e : F ≃ₐ[K] G)

/-- Transport of places by a field equivalence. -/
abbrev Place.congr (v : Place K F) : Place K G := Place.congrEquiv e.toRingEquiv e.commutes v

theorem transportRepartitions (σ : Place K F ≃ Place K G)
    (orders : ∀ v x, (σ v).ord (e x) = v.ord x)
    {x : Place K F → F} (hx : x ∈ repartitions K F) :
    (fun w => e (x (σ.symm w))) ∈ repartitions K G := by
  induction hx using Algebra.adjoin_induction with
  | mem f hf =>
    apply mem_repartitions_of_finite_ord
    apply (hf.image σ).subset
    intro w hw
    refine ⟨σ.symm w, (σ.symm w).not_adicValuation_le_one_iff.mpr ?_, σ.apply_symm_apply w⟩
    rw [← orders, σ.apply_symm_apply]
    exact hw
  | algebraMap a => exact (repartitions K G).algebraMap_mem (e a)
  | add a b _ _ left right =>
    simp only [Pi.add_apply, map_add]
    exact add_mem left right
  | mul a b _ _ left right =>
    simp only [Pi.mul_apply, map_mul]
    exact mul_mem left right

/-- The induced bijection of places. -/
abbrev places := Place.congrEquiv e.toRingEquiv e.commutes

/-- Transport of repartitions by the induced bijection of places. -/
def repartitionCongr : ↥(repartitions K F) ≃ₗ[K] ↥(repartitions K G) where
  toFun x := ⟨_, transportRepartitions e (places e)
    (Place.ord_congrRingEquiv e.toRingEquiv e.commutes) x.property⟩
  invFun y := ⟨_, transportRepartitions e.symm (places e).symm (by
    intro w z
    have h := Place.ord_congrRingEquiv e.toRingEquiv e.commutes ((places e).symm w) (e.symm z)
    change (places e ((places e).symm w)).ord (e (e.symm z)) = _ at h
    rw [Equiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h
    exact h.symm) y.property⟩
  left_inv x := Subtype.ext (funext fun v => by
    change e.symm (e (x.val ((places e).symm (places e v)))) = x.val v
    rw [Equiv.symm_apply_apply, AlgEquiv.symm_apply_apply])
  right_inv y := Subtype.ext (funext fun w => by
    change e (e.symm (y.val (places e ((places e).symm w)))) = y.val w
    rw [Equiv.apply_symm_apply, AlgEquiv.apply_symm_apply])
  map_add' x y := Subtype.ext (funext fun w =>
    map_add e (x.val ((places e).symm w)) (y.val ((places e).symm w)))
  map_smul' c x := Subtype.ext (funext fun w => map_smul e c (x.val ((places e).symm w)))

theorem forward (x : repartitions K F) (v : Place K F) :
    (repartitionCongr e x).val (places e v) = e (x.val v) :=
  congrArg (fun w => e (x.val w)) ((places e).symm_apply_apply v)

theorem transportSubspace (U : Submodule K ↥(repartitions K F))
    (V : Submodule K ↥(repartitions K G)) (testMembership : ∀ x, x ∈ U ↔ repartitionCongr e x ∈ V) :
    U.map (repartitionCongr e).toLinearMap = V := by
  apply Submodule.ext
  intro y
  obtain ⟨x, rfl⟩ := (repartitionCongr e).surjective y
  rw [← testMembership x]
  exact ⟨fun ⟨a, ha, h⟩ => (repartitionCongr e).injective h ▸ ha, fun h => ⟨_, h, rfl⟩⟩

/-- The induced equivalence on first cohomology. -/
def repartitionH1Congr (D : Divisor K F) :
    H1 D ≃ₗ[K] H1 (Finsupp.mapDomain (Place.congrEquiv e.toRingEquiv e.commutes) D) := by
  refine Submodule.Quotient.equiv _ _ (repartitionCongr e) ?_
  rw [Submodule.map_sup]
  refine congrArg₂ (· ⊔ ·) (transportSubspace e _ _ ?_) (transportSubspace e _ _ ?_)
  · intro x
    rw [mem_repartitionsOf_iff, mem_repartitionsOf_iff]
    have test (v : Place K F) :
        ((repartitionCongr e x).val (places e v) = 0 ∨
        -(Finsupp.mapDomain (places e) D) (places e v) ≤
          (places e v).ord ((repartitionCongr e x).val (places e v))) ↔
        (x.val v = 0 ∨ -D v ≤ v.ord (x.val v)) := by
      rw [forward, Finsupp.mapDomain_apply_of_injective (places e).injective,
        map_eq_zero_iff e e.injective]
      exact or_congr Iff.rfl (by
        rw [show (places e v).ord (e (x.val v)) = v.ord (x.val v) from
          Place.ord_congrRingEquiv e.toRingEquiv e.commutes v _])
    refine ⟨fun h w => ?_, fun h v => (test v).mp (h _)⟩
    obtain ⟨v, rfl⟩ := (places e).surjective w
    exact (test v).mpr (h v)
  · intro x
    rw [mem_principalRepartitions_iff, mem_principalRepartitions_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨e c, funext fun w => ?_⟩
      obtain ⟨v, rfl⟩ := (places e).surjective w
      exact (forward e x v).trans (congrArg e (congrFun hc v))
    · rintro ⟨c, hc⟩
      refine ⟨e.symm c, funext fun v => e.injective ?_⟩
      exact (forward e x v).symm.trans ((congrFun hc _).trans (e.apply_symm_apply c).symm)

include e in
theorem genusFF_eq_of_algEquiv : genusFF K F = genusFF K G := by
  simpa only [Finsupp.mapDomain_zero] using! (repartitionH1Congr e 0).finrank_eq

end AlgebraicCurve

end
