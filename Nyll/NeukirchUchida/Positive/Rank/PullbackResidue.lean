/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorConjugation

/-! # Residue maps of corresponding valuation rings -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {A B : Type*} [Field A] [Field B] (e : B ≃+* A)
    (U : ValuationSubring A) (W : ValuationSubring B)
    (h : W = U.comap e.toRingHom)

include h in
/-- The induced residue isomorphism is characterized by its
values on elements of the valuation rings. -/
theorem pullback_residue_equiv :
    ∃ r : ResidueField W ≃+* ResidueField U,
      ∀ b : B, ∀ ha : e b ∈ U, ∃ hb : b ∈ W,
        r (residue W ⟨b, hb⟩) = residue U ⟨e b, ha⟩ := by
  subst W
  let V := U.comap e.toRingHom
  let t : V ≃+* U :=
    { toFun := fun x ↦ ⟨e x, x.property⟩
      invFun := fun y ↦ ⟨e.symm y, show e (e.symm y) ∈ U by
        rw [e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e (x : B) (y : B))
      map_add' := fun x y ↦ Subtype.ext (map_add e (x : B) (y : B)) }
  exact ⟨ResidueField.mapEquiv t, fun _ ha ↦ ⟨ha, rfl⟩⟩

end Nyll.NeukirchUchida.Positive
