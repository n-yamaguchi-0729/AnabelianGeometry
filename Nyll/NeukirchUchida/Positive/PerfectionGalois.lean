/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Perfection
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars
public import Nyll.NeukirchUchida.Conjugation

/-! # Galois groups before and after perfection -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

/-- The original closure also serves as an algebraic closure of the perfection. -/
theorem closure_perfection (K A : Type*) [Field K] [Field A] [Algebra K A] [IsAlgClosure K A] :
    IsAlgClosure (perfectClosure K A) A :=
  ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) _⟩

/-- Passing to the perfection does not change the topological Galois group. -/
def perfectionGalois (K A : Type*) [Field K] [Field A] [Algebra K A] [IsAlgClosure K A] :
    Gal(A/perfectClosure K A) ≃ₜ* Gal(A/K) :=
  let e : Gal(A/perfectClosure K A) ≃* Gal(A/K) := {
    toFun := AlgEquiv.restrictScalarsHom K
    invFun g := AlgEquiv.ofCommutes g.toRingEquiv (fixes_perfection g)
    left_inv _ := by ext; rfl
    right_inv _ := by ext; rfl
    map_mul' := map_mul _ }
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  have hc : Continuous e.toEquiv := InfiniteGalois.restrictScalarsHom_continuous K _ A
  ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩

/-- Conjugation by a closure isomorphism over an isomorphism of perfections. -/
def transport (τ : perfectClosure L B ≃+* perfectClosure K A) (e : B ≃+* A)
    (he : ∀ x : perfectClosure L B, e (x : B) = (τ x : A)) : Gal(A/K) ≃ₜ* Gal(B/L) :=
  (perfectionGalois K A).symm.trans
    ((conjugation τ e he).trans (perfectionGalois L B))

theorem transport_apply (τ : perfectClosure L B ≃+* perfectClosure K A) (e : B ≃+* A)
    (he : ∀ x : perfectClosure L B, e (x : B) = (τ x : A)) (g : Gal(A/K)) (b : B) :
    transport τ e he g b = e.symm (g (e b)) := rfl

/-- The conjugation formula singles out the perfections of the original fields. -/
theorem mem_perfection_iff (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) (b : B) :
    e b ∈ perfectClosure K A ↔ b ∈ perfectClosure L B := by
  rw [mem_perfection_iff_fixed, mem_perfection_iff_fixed, φ.surjective.forall]
  exact forall_congr' fun g ↦ by rw [he, e.symm_apply_eq]

/-- Restrict a realization to the perfections, without choosing roots. -/
def base (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) :
    perfectClosure L B ≃+* perfectClosure K A where
  toFun b := ⟨e b, (mem_perfection_iff φ e he b).mpr b.property⟩
  invFun a := ⟨e.symm a, (mem_perfection_iff φ e he _).mp
    (by rw [e.apply_symm_apply]; exact a.property)⟩
  left_inv b := Subtype.ext (e.symm_apply_apply b)
  right_inv a := Subtype.ext (e.apply_symm_apply a)
  map_add' a b := Subtype.ext (map_add e (a : B) (b : B))
  map_mul' a b := Subtype.ext (map_mul e (a : B) (b : B))

theorem base_apply (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) (b : perfectClosure L B) :
    (base φ e he b : A) = e b := rfl

end Nyll.NeukirchUchida.Positive
