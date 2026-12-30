/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Radicals

/-! # Embeddings with prescribed signs on the radicals -/

@[expose] public section

namespace Nyll.NeukirchUchida.Gonality

open Module

variable {ι R A : Type*} [Field R] [Field A]
    (F : Type*) [Field F] [Algebra F R] [Algebra F A]

/-- Embeddings of the cover with fixed images of the chosen radicals. -/
abbrev Fiber (y : ι → R) (u : ι → A) :=
  {f : R →ₐ[F] A // ∀ i, f (y i) = u i}

variable {F} {y : ι → R} {u : ι → A}

theorem card_fiber [FiniteDimensional F R] [CharZero A] [Fintype ι] [Fintype (Fiber F y u)]
    (hu : ∀ i, u i ≠ 0) (hf : ∀ i, ∃ g : Gal(A/F), Flips u i g) :
    Fintype.card ι * Fintype.card (Fiber F y u) ≤ finrank F R := by
  choose g hg using hf
  let f : ι × Fiber F y u → R →ₐ[F] A := fun p ↦ (g p.1).toAlgHom.comp p.2.val
  have hi : Function.Injective f := by
    rintro ⟨i, σ⟩ ⟨j, τ⟩ he
    have hij : i = j := by
      by_contra hn
      have eq : g i (σ.val (y i)) = g j (τ.val (y i)) := DFunLike.congr_fun he (y i)
      rw [σ.property, τ.property, (hg i).1, (hg j).2 i hn, CharZero.neg_eq_self_iff] at eq
      exact hu _ eq
    subst j
    refine Prod.ext rfl (Subtype.ext (AlgHom.ext fun x ↦ ?_))
    exact (g i).injective (DFunLike.congr_fun he x)
  rw [← Fintype.card_prod, ← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective _ hi).trans (card_algHom_le_finrank F R A)

private def move (g h : Gal(A/F)) (he : ∀ i, g (u i) = h (u i)) (f : Fiber F y u) :
    Fiber F y u :=
  ⟨h.symm.toAlgHom.comp (g.toAlgHom.comp f.val), fun i ↦ by
    change h.symm (g (f.val (y i))) = u i
    rw [f.property, he, h.symm_apply_apply]⟩

private theorem move_inv (g h : Gal(A/F)) (he : ∀ i, g (u i) = h (u i)) (f : Fiber F y u) :
    move h g (fun i ↦ (he i).symm) (move g h he f) = f := by
  apply Subtype.ext
  ext x
  change g.symm (h (h.symm (g (f.val x)))) = f.val x
  rw [h.apply_symm_apply, g.symm_apply_apply]

/-- A product over this fiber depends only on the signs of the radicals. -/
theorem product_action [Fintype (Fiber F y u)] (n : ℕ) (z : R)
    (g h : Gal(A/F)) (he : ∀ i, g (u i) = h (u i)) :
    g (∏ f : Fiber F y u, ((n : A) - f.val z)) =
      h (∏ f : Fiber F y u, ((n : A) - f.val z)) := by
  let e : Fiber F y u ≃ Fiber F y u :=
    ⟨move g h he, move h g (fun i ↦ (he i).symm), move_inv g h he,
      move_inv h g (fun i ↦ (he i).symm)⟩
  rw [map_prod, map_prod]
  refine Fintype.prod_equiv e _ _ (fun f ↦ ?_)
  rw [map_sub, map_sub, map_natCast, map_natCast]
  exact congrArg ((n : A) - ·) (h.apply_symm_apply (g (f.val z))).symm

end Nyll.NeukirchUchida.Gonality
