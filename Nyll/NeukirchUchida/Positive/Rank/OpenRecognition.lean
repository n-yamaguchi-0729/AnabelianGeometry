/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.OpenRigidity
public import Nyll.NeukirchUchida.Positive.Criterion

/-! # Recovering equivariance from preservation of finite levels -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Infinite K] (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)

include k in
/-- One-sided preservation of point stabilizers already identifies
the action on the whole algebraic closure. No finiteness hypothesis
is required on the target field. -/
theorem realization_iff_stabilizers :
    (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ (g : Gal(A/K)) (b : B), φ g b = b → g (e b) = e b := by
  refine ⟨fun h g b hb ↦ e.symm_apply_eq.mp ((h g b).symm.trans hb), fun h ↦ ?_⟩
  have hp : Horizontal.PreservesLevels (onPerfections φ) e := by
    intro H b hb
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    exact h (g.restrictScalars K) b ((mem_fixedField_iff _ _).mp hb
      (onPerfections φ g) ⟨g, hg, rfl⟩)
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection L B
  obtain ⟨θ, hi, hθ, he⟩ := hp.action
  intro g b
  have r := he ((perfectionGalois K A).symm g) b
  rw [eq_of_preserves_open_perfection k hi hθ] at r
  exact r

include k in
/-- For positive-dimensional function fields over finite fields it
suffices to transport the fixed fields of open subgroups by inclusion.
The finite fields of constants need not have been identified. -/
theorem realization_iff_preserves_levels :
    (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      Horizontal.PreservesLevels φ e := by
  rw [realization_iff_stabilizers k]
  constructor
  · intro h H b hb
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    exact h g b ((mem_fixedField_iff _ _).mp hb (φ g) ⟨g, hg, rfl⟩)
  intro h g b hb
  let H : OpenSubgroup Gal(A/K) :=
    ⟨(MulAction.stabilizer Gal(B/L) b).comap φ.toMulEquiv.toMonoidHom,
      (stabilizer_isOpen_of_isIntegral (K := L) b).preimage φ.continuous_toFun⟩
  apply (mem_fixedField_iff _ _).mp (h H b ?_) g hb
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨t, ht, rfl⟩
  exact ht

end Nyll.NeukirchUchida.Positive
