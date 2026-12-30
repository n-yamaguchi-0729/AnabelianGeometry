/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.RingEquiv
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-!
# Pic0 Congr
-/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve

namespace Divisor

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (e : F ≃+* F') (he : ∀ a : K, e (algebraMap K F a) = algebraMap K F' a)

/-- The additive equivalence of divisor groups induced by the equivalence of places. -/
def congr : Divisor K F ≃+ Divisor K F' :=
  Finsupp.domCongr (Place.congrEquiv e he)
@[simp]
theorem congr_single (v : Place K F) (n : ℤ) :
    congr e he (Finsupp.single v n) = Finsupp.single (Place.congrRingEquiv e he v) n :=
  Finsupp.equivMapDomain_single (Place.congrEquiv e he) v n

theorem congr_apply_place_congr (D : Divisor K F) (v : Place K F) :
    congr e he D (Place.congrRingEquiv e he v) = D v := by
  change Finsupp.equivMapDomain (Place.congrEquiv e he) D (Place.congrEquiv e he v) = D v
  rw [Finsupp.equivMapDomain_apply]
  exact congrArg (fun v => D v) ((Place.congrEquiv e he).symm_apply_apply v)

theorem congr_symm_apply_place (D : Divisor K F') (v : Place K F) :
    (congr e he).symm D v = D (Place.congrRingEquiv e he v) := by
  exact (congr_apply_place_congr e he ((congr e he).symm D) v).symm.trans
    (congrArg (fun A : Divisor K F' => A (Place.congrRingEquiv e he v))
      ((congr e he).apply_symm_apply D))

@[simp]
theorem degree_congr (D : Divisor K F) : degree (congr e he D) = degree D := by
  classical
  rw [degree_sum, degree_sum]
  symm
  let t := Place.congrEquiv e he
  have support (v : Place K F) : t v ∈ (congr e he D).support ↔ v ∈ D.support := by
    change Place.congrRingEquiv e he v ∈ _ ↔ _
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, congr_apply_place_congr]
  refine Finset.sum_bij (fun v _ => t v) (fun v hv => (support v).mpr hv)
    (fun _ _ _ _ h => t.injective h) ?_ ?_
  · intro w hw
    obtain ⟨v, rfl⟩ := t.surjective w
    exact ⟨v, (support v).mp hw, rfl⟩
  · intro v _
    change _ = congr e he D (Place.congrRingEquiv e he v) *
      ((Place.congrRingEquiv e he v).deg : ℤ)
    rw [congr_apply_place_congr, Place.deg_congrRingEquiv]

@[simp]
theorem degree_congr_symm (D : Divisor K F') : degree ((congr e he).symm D) = degree D :=
  (degree_congr e he ((congr e he).symm D)).symm.trans
    (congrArg degree ((congr e he).apply_symm_apply D))

theorem congr_mem_degZero {D : Divisor K F}
    (hD : D ∈ degZero (K := K) (F := F)) : congr e he D ∈ degZero (K := K) (F := F') :=
  mem_degZero.mpr ((degree_congr e he D).trans (mem_degZero.mp hD))

theorem congr_symm_mem_degZero {D : Divisor K F'}
    (hD : D ∈ degZero (K := K) (F := F')) :
    (congr e he).symm D ∈ degZero (K := K) (F := F) :=
  mem_degZero.mpr ((degree_congr_symm e he D).trans (mem_degZero.mp hD))

/-- Test the transported order vector only on the image of the place equivalence. -/
theorem congr_principal_iff (D : Divisor K F) :
    congr e he D ∈ principal (K := K) (F := F') ↔ D ∈ principal (K := K) (F := F) := by
  rw [mem_principal, mem_principal]
  constructor
  · rintro ⟨g, nz, values⟩
    obtain ⟨f, rfl⟩ := e.surjective g
    refine ⟨f, (map_ne_zero e).mp nz, fun v => ?_⟩
    exact (congr_apply_place_congr e he D v).symm.trans
      ((values _).trans (Place.ord_congrRingEquiv e he v f))
  · rintro ⟨f, nz, values⟩
    refine ⟨e f, (map_ne_zero e).mpr nz, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := (Place.congrEquiv e he).surjective w
    exact (congr_apply_place_congr e he D v).trans
      ((values v).trans (Place.ord_congrRingEquiv e he v f).symm)

theorem congr_mem_principal {D : Divisor K F}
    (hD : D ∈ principal (K := K) (F := F)) :
    congr e he D ∈ principal (K := K) (F := F') :=
  (congr_principal_iff e he D).mpr hD

theorem congr_symm_mem_principal {D : Divisor K F'}
    (hD : D ∈ principal (K := K) (F := F')) :
    (congr e he).symm D ∈ principal (K := K) (F := F) := by
  apply (congr_principal_iff e he _).mp
  rw [AddEquiv.apply_symm_apply]
  exact hD

end Divisor

namespace Pic0

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (e : F ≃+* F') (he : ∀ a : K, e (algebraMap K F a) = algebraMap K F' a)

/-- Restrict an additive equivalence to the kernels of two compatible weights. -/
def transportKernel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (t : A ≃+ B) (p : A →+ ℤ) (q : B →+ ℤ) (compat : ∀ a, q (t a) = p a) :
    p.ker ≃+ q.ker where
  toFun a := ⟨t a.val, (compat a.val).trans a.property⟩
  invFun b := ⟨t.symm b.val, (compat _).symm.trans
    ((congrArg q (t.apply_symm_apply b.val)).trans b.property)⟩
  left_inv a := Subtype.ext (t.symm_apply_apply a.val)
  right_inv b := Subtype.ext (t.apply_symm_apply b.val)
  map_add' a b := Subtype.ext (map_add t a.val b.val)

/-- Transport degree-zero divisors along the given equivalence. -/
def degZeroCongr :
    Divisor.degZero (K := K) (F := F) ≃+ Divisor.degZero (K := K) (F := F') :=
  transportKernel (Divisor.congr e he) Divisor.degree Divisor.degree (Divisor.degree_congr e he)

@[simp]
theorem coe_degZeroCongr (D : Divisor.degZero (K := K) (F := F)) :
    (degZeroCongr e he D : Divisor K F') = Divisor.congr e he (D : Divisor K F) := rfl
@[simp]
theorem coe_degZeroCongr_symm (D : Divisor.degZero (K := K) (F := F')) :
    ((degZeroCongr e he).symm D : Divisor K F)
      = (Divisor.congr e he).symm (D : Divisor K F') := rfl

theorem map_principal_degZeroCongr :
    ((Divisor.principal (K := K) (F := F)).addSubgroupOf
        (Divisor.degZero (K := K) (F := F))).map (degZeroCongr e he).toAddMonoidHom
      = (Divisor.principal (K := K) (F := F')).addSubgroupOf
          (Divisor.degZero (K := K) (F := F')) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (Divisor.congr_principal_iff e he x.val).mpr hx
  · intro y hy
    obtain ⟨x, rfl⟩ := (degZeroCongr e he).surjective y
    exact ⟨x, (Divisor.congr_principal_iff e he x.val).mp hy, rfl⟩

/-- The additive equivalence of degree-zero divisor class groups induced by field transport. -/
def congr : Pic0 K F ≃+ Pic0 K F' :=
  QuotientAddGroup.congr _ _ (degZeroCongr e he) (map_principal_degZeroCongr e he)

end Pic0

end AlgebraicCurve
