/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Set.Card

/-! # Automorphism-invariant finite sets of algebraic constants -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [Algebra (ZMod p) C]

/-- A whole finite constant field gives a set of translates stable under
every ambient automorphism, independently of any chosen embedding. -/
theorem exists_invariant_constants (l : IntermediateField (ZMod p) C) [Finite l] :
    ∃ w : Finset C, w.card = Nat.card l ∧ (∀ c, c ∈ w ↔ c ∈ l) ∧
      ∀ (e : C ≃+* C) (c : C), e c ∈ w ↔ c ∈ w := by
  have hm (e : C ≃+* C) (c : C) (hc : c ∈ l) : e c ∈ l := by
    let g : Gal(C/ZMod p) := AlgEquiv.ofCommutes e <| DFunLike.congr_fun
      (RingHom.ext_zmod (e.toRingHom.comp (algebraMap (ZMod p) C)) _)
    let x : l := ⟨c, hc⟩
    have he : (g.restrictNormal l x : C) = e c := g.restrictNormal_commutes l x
    rw [← he]
    exact (g.restrictNormal l x).property
  have hl : Set.Finite (l : Set C) := Set.finite_coe_iff.mp inferInstance
  refine ⟨hl.toFinset, (Set.ncard_eq_toFinset_card _ hl).symm,
    fun c ↦ hl.mem_toFinset, fun e c ↦ ?_⟩
  rw [hl.mem_toFinset, hl.mem_toFinset]
  exact ⟨fun h ↦ e.symm_apply_apply c ▸ hm e.symm _ h, hm e c⟩

end Nyll.NeukirchUchida.Positive
