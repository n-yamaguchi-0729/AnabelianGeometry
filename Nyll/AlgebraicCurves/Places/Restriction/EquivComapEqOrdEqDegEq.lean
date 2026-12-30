/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

public import Nyll.AlgebraicCurves.Places.RingEquiv

/-!
# Transport of places when the constants also change

Pull the algebra structure on the target back to the source field of constants
for order transport. Compare degrees in the commuting square of residue fields.
-/

@[expose] public section

universe u v w x

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv

open AlgebraicCurve

noncomputable section

namespace PlaceTransport

variable {K : Type u} {K' : Type v} {F : Type w} {F' : Type x}
  [Field K] [Field K'] [Field F] [Field F'] [Algebra K F] [Algebra K' F']

theorem symm_algebraMap (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K F a) =
  algebraMap K' F' (e a))
    (a' : K') : φ.symm (algebraMap K' F' a') = algebraMap K F (e.symm a') := by
  obtain ⟨a, rfl⟩ := e.surjective a'
  rw [← hφ, φ.symm_apply_apply, e.symm_apply_apply]

/-- The induced equivalence of valuation rings. -/
def integersEquiv (φ : F ≃+* F') (A : ValuationSubring F) :
    A ≃+* (A.comap φ.symm.toRingHom : ValuationSubring F') :=
  Place.comapSymmRingEquiv φ A

@[scoped simp] theorem coe_integersEquiv_apply (φ : F ≃+* F') (A : ValuationSubring F) (x : A) :
    ((integersEquiv φ A x : (A.comap φ.symm.toRingHom : ValuationSubring F')) : F') = φ x := rfl

/-- Transport a place along a compatible field isomorphism. -/
def _root_.PlaceTransport.map (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K
  F a) = algebraMap K' F' (e a))
    (v : Place K F) : Place K' F' := by
  let : Algebra K F' := ((algebraMap K' F').comp e.toRingHom).toAlgebra
  let w := Place.congrRingEquiv φ (K := K) hφ v
  refine ⟨w.toValuationSubring, ?_, w.ne_top', w.isPrincipalIdealRing'⟩
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  exact w.algebraMap_mem' a

open _root_.PlaceTransport
@[scoped simp] theorem map_toValuationSubring (e : K ≃+* K') (φ : F ≃+* F')
    (hφ : ∀ a : K, φ (algebraMap K F a) = algebraMap K' F' (e a)) (v : Place K F) :
    (map e φ hφ v).toValuationSubring = v.toValuationSubring.comap φ.symm.toRingHom := rfl

theorem mem_map_iff (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K F a) = algebraMap
  K' F' (e a))
    (v : Place K F) (f' : F') : f' ∈ (map e φ hφ v).toValuationSubring ↔ φ.symm f' ∈
      v.toValuationSubring :=
  Iff.rfl

/-- Equivalence on places with the indicated coefficient map. -/
def equiv (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K F a) = algebraMap K' F' (e
  a)) :
    Place K F ≃ Place K' F' where
  toFun := map e φ hφ
  invFun := map e.symm φ.symm (symm_algebraMap e φ hφ)
  left_inv v := Place.ext (SetLike.ext (Place.mem_inverse_comap φ v.toValuationSubring))
  right_inv w := Place.ext (SetLike.ext (Place.mem_inverse_comap φ.symm w.toValuationSubring))

theorem ord_map (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K F a) = algebraMap K'
  F' (e a))
    (v : Place K F) (f : F) : (map e φ hφ v).ord (φ f) = v.ord f := by
  let : Algebra K F' := ((algebraMap K' F').comp e.toRingHom).toAlgebra
  exact Place.ord_congrRingEquiv φ (K := K) hφ v f

theorem deg_map (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K F a) = algebraMap K'
  F' (e a))
    (v : Place K F) : (map e φ hφ v).deg = v.deg := by
  let w := map e φ hφ v
  let r : v.toValuationSubring ≃+* w.toValuationSubring := integersEquiv φ _
  let j : v.ResidueField ≃+* w.ResidueField := IsLocalRing.ResidueField.mapEquiv r
  apply Eq.symm
  refine Algebra.finrank_eq_of_equiv_equiv e j ?_
  apply RingHom.ext
  intro a
  have base : r (algebraMap K v.toValuationSubring a) =
      algebraMap K' w.toValuationSubring (e a) := Subtype.ext (hφ a)
  change IsLocalRing.residue _ (algebraMap K' w.toValuationSubring (e a)) =
    IsLocalRing.ResidueField.mapEquiv r
      (IsLocalRing.residue _ (algebraMap K v.toValuationSubring a))
  exact congrArg (IsLocalRing.residue _) base.symm

end PlaceTransport

end

theorem _root_.AlgebraicCurve.Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv
    {K : Type u} {K' : Type v} {F : Type w} {F' : Type x}
    [Field K] [Field K'] [Field F] [Field F'] [Algebra K F] [Algebra K' F']
    (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K F a) = algebraMap K' F' (e a)) :
    ∃ Φ : Place K F ≃ Place K' F',
      (∀ v : Place K F, (Φ v).toValuationSubring = v.toValuationSubring.comap φ.symm.toRingHom) ∧
      (∀ (v : Place K F) (f : F), (Φ v).ord (φ f) = v.ord f) ∧
      (∀ v : Place K F, (Φ v).deg = v.deg) :=
  ⟨PlaceTransport.equiv e φ hφ, PlaceTransport.map_toValuationSubring e φ hφ,
    PlaceTransport.ord_map e φ hφ, PlaceTransport.deg_map e φ hφ⟩

end AlgebraicCurves.Places.Proofs.Place_exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv
end ProofImplementation
