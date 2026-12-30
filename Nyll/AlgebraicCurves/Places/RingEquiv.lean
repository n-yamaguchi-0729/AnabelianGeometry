/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Field equivalences acting on places by comap
-/

@[expose] public section
noncomputable section

namespace AlgebraicCurve.Place

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (e : F ≃+* F')

theorem mem_inverse_comap (V : ValuationSubring F) (a : F) :
    e a ∈ V.comap (e.symm : F' →+* F) ↔ a ∈ V := by
  change e.symm (e a) ∈ V ↔ _
  rw [e.symm_apply_apply]

/-- Transport a valuation ring along the inverse image of a field isomorphism. -/
def comapSymmRingEquiv (V : ValuationSubring F) :
    V ≃+* (V.comap (e.symm : F' →+* F)) :=
  restrictRingIso e V _ (mem_inverse_comap e V)

@[simp]
theorem coe_comapSymmRingEquiv_apply (V : ValuationSubring F) (x : V) :
    ((comapSymmRingEquiv e V x : (V.comap (e.symm : F' →+* F))) : F') = e x := rfl

variable (he : ∀ a : K, e (algebraMap K F a) = algebraMap K F' a)
include he

theorem symm_algebraMap_comm (a : K) : e.symm (algebraMap K F' a) = algebraMap K F a :=
  e.injective ((e.apply_symm_apply _).trans (he a).symm)

/-- Transport a place along a field isomorphism. -/
def congrRingEquiv (v : Place K F) : Place K F' :=
  v.transportTo e he _ (mem_inverse_comap e v.toValuationSubring)

@[simp]
theorem congrRingEquiv_toValuationSubring (v : Place K F) :
    (congrRingEquiv e he v).toValuationSubring
      = v.toValuationSubring.comap (e.symm : F' →+* F) := rfl

/-- The induced equivalence of valuation rings. -/
def congrValuationSubringEquiv (v : Place K F) :
    v.toValuationSubring ≃+* (congrRingEquiv e he v).toValuationSubring :=
  restrictRingIso e _ _ (mem_inverse_comap e v.toValuationSubring)

@[simp]
theorem coe_congrValuationSubringEquiv_apply (v : Place K F) (x : v.toValuationSubring) :
    ((congrValuationSubringEquiv e he v x :
      (congrRingEquiv e he v).toValuationSubring) : F') = e x := rfl

theorem ord_congrRingEquiv (v : Place K F) (f : F) :
    (congrRingEquiv e he v).ord (e f) = v.ord f :=
  v.ord_transport _ e (congrValuationSubringEquiv e he v) (fun _ => rfl) f

/-- The corresponding equivalence of residue algebras. -/
def congrResidueAlgEquiv (v : Place K F) :
    v.ResidueField ≃ₐ[K] (congrRingEquiv e he v).ResidueField :=
  v.liftResidueIso _ (congrValuationSubringEquiv e he v) (fun a => Subtype.ext (he a))

theorem deg_congrRingEquiv (v : Place K F) : (congrRingEquiv e he v).deg = v.deg :=
  (congrResidueAlgEquiv e he v).symm.toLinearEquiv.finrank_eq

theorem congr_round_trip (v : Place K F) :
    congrRingEquiv e.symm (symm_algebraMap_comm e he) (congrRingEquiv e he v) = v := by
  apply Place.ext
  exact SetLike.ext (fun x => mem_inverse_comap e v.toValuationSubring x)

/-- The induced bijection between places. -/
def congrEquiv : Place K F ≃ Place K F' where
  toFun := congrRingEquiv e he
  invFun := congrRingEquiv e.symm (symm_algebraMap_comm e he)
  left_inv := congr_round_trip e he
  right_inv := congr_round_trip e.symm (symm_algebraMap_comm e he)

@[simp]
theorem congrEquiv_apply (v : Place K F) : congrEquiv e he v = congrRingEquiv e he v := rfl

@[simp]
theorem congrEquiv_symm_apply (v : Place K F') :
    (congrEquiv e he).symm v = congrRingEquiv e.symm (symm_algebraMap_comm e he) v := rfl

end AlgebraicCurve.Place
end
