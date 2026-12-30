/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Conjugation

/-! # Finite orbits on a simultaneous fixed field -/

@[expose] public section

namespace Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [Algebra.IsIntegral K A]
    {σ τ ρ : Gal(A/K)} {a b p : ℕ}

theorem PowerCongruence.fixes_symm (h : PowerCongruence σ τ a p) {z : A} (hz : τ z = z) :
    τ (σ.symm z) = σ.symm z := by
  obtain ⟨n, -, he⟩ := h.exists_apply z
  change σ (τ (σ.symm z)) = (τ ^ n) z at he
  apply σ.injective
  rw [he, σ.apply_symm_apply]
  rw [AlgEquiv.coe_pow, Function.iterate_fixed hz]

/-- Simultaneous fixed field of two automorphisms. -/
def joint (ρ τ : Gal(A/K)) : Subfield A :=
  ρ.toRingEquiv.toRingHom.eqLocusField (RingHom.id _) ⊓
    τ.toRingEquiv.toRingHom.eqLocusField (RingHom.id _)

theorem exists_joint_equiv (h : PowerCongruence σ τ a p)
    (h' : PowerCongruence σ⁻¹ τ b p) (hm : Commute σ ρ) :
    ∃ s : joint ρ τ ≃+* joint ρ τ, ∀ x, σ (x : joint ρ τ) = s x := by
  have stable {g : Gal(A/K)} {n : ℕ} (hg : PowerCongruence g τ n p) (hc : Commute g ρ)
      (x : joint ρ τ) : g.symm (x : A) ∈ joint ρ τ := by
    refine ⟨?_, hg.fixes_symm (show τ (x : A) = x from x.property.2)⟩
    change ρ (g.symm x) = g.symm x
    rw [← show g.symm (ρ x) = ρ (g.symm x) from DFunLike.congr_fun hc.inv_left.eq (x : A)]
    rw [show ρ (x : A) = x from x.property.1]
  refine ⟨{ toFun := fun x ↦ ⟨σ x, stable h' hm.inv_left x⟩
            invFun := fun x ↦ ⟨σ.symm x, stable h hm x⟩
            left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x)
            map_mul' := fun x y ↦ Subtype.ext (map_mul σ (x : A) y)
            map_add' := fun x y ↦ Subtype.ext (map_add σ (x : A) y) }, fun _ ↦ rfl⟩

theorem finite_orbits [CompactSpace Gal(A/K)] {E : Type*} [Field E] (i : E →+* A) (s : E ≃+* E)
    (he : ∀ x, σ (i x) = i (s x)) (x : E) : ∃ n : ℕ, 0 < n ∧ (s^[n]) x = x := by
  let U : OpenSubgroup Gal(A/K) :=
    ⟨MulAction.stabilizer Gal(A/K) (i x), stabilizer_isOpen_of_isIntegral _⟩
  have : Finite (Gal(A/K) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := U.finiteIndex_of_finite_quotient
  obtain ⟨n, hn, -, hx⟩ := Subgroup.exists_pow_mem_of_index_ne_zero U.toSubgroup.index_ne_zero σ
  refine ⟨n, hn, i.injective (Eq.trans ?_ (show (σ ^ n) (i x) = i x from hx))⟩
  clear hn hx
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, AlgEquiv.one_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← he, ih, pow_succ', AlgEquiv.mul_apply]

end Nyll.NeukirchUchida.Cyclotomic
