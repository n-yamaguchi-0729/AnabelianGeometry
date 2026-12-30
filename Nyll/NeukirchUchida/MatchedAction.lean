/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FiniteQuotient

/-! # Restriction of a realization to matched Galois extensions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {E : FiniteGaloisIntermediateField K A}
    {F : FiniteGaloisIntermediateField L B}

variable [IsGalois K A] [IsGalois L B]

/-- Reversing the matching gives the inverse quotient isomorphism. -/
theorem Matches.equiv_symm (h : Matches φ E F) : h.symm.equiv = h.equiv.symm := by
  apply MulEquiv.ext
  intro s
  obtain ⟨g, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective B) s
  apply h.equiv.injective
  rw [h.symm.equiv_restrict, h.equiv_restrict, φ.apply_symm_apply, h.equiv.apply_symm_apply]

/-- The action of the induced quotient is evaluated by restricting the
action of an ambient representative. -/
theorem Matches.equiv_apply (h : Matches φ E F) (g : Gal(A/K)) (b : F) :
    (h.equiv (AlgEquiv.restrictNormalHom E.toIntermediateField g) b : B) = φ g b := by
  rw [h.equiv_restrict]
  exact AlgEquiv.restrictNormal_commutes (φ g) F.toIntermediateField b

variable (h : Matches φ E F) (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)))

include h he in
/-- An ambient realization restricts to the specified pair of finite fields. -/
theorem Matches.mem_field (x : B) : x ∈ F.toIntermediateField ↔ e x ∈ E.toIntermediateField := by
  have hx := mem_fixedField_map_iff φ e he E.fixingSubgroup x
  rw [show E.fixingSubgroup.map φ.toMulEquiv.toMonoidHom = F.fixingSubgroup from h,
    InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at hx
  exact hx

/-- The induced field isomorphism at a matched pair. -/
def Matches.restrict (h : Matches φ E F) (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) : F ≃+* E where
  toFun x := ⟨e x, (h.mem_field e he x).mp x.property⟩
  invFun y := ⟨e.symm y, (h.mem_field e he (e.symm y)).mpr
    (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul e (x : B) (y : B))
  map_add' x y := Subtype.ext (map_add e (x : B) (y : B))

/-- The restricted isomorphism realizes the induced map on finite quotients. -/
theorem Matches.restrict_apply (g : Gal(E/K)) (x : F) :
    h.restrict e he (h.equiv g x) = g (h.restrict e he x) := by
  obtain ⟨s, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective A) g
  apply Subtype.ext
  change e (h.equiv _ x : B) = _
  rw [h.equiv_apply, he, e.apply_symm_apply]
  exact (AlgEquiv.restrictNormal_commutes s E.toIntermediateField (h.restrict e he x)).symm

end Nyll.NeukirchUchida.GaloisLevel
