/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusPrincipal

/-! # Reindexing boundary coordinates -/

@[expose] public section

namespace AlgebraicCurve.Modulus

variable {K I J A : Type*} [Field K] [CommGroup A]
  (α : I ≃ J) (q : (J → Kˣ) →* A)

/-- The same quotient map in the ordered coordinates supplied by an equivalence. -/
def indexedTorus : (I → Kˣ) →* A :=
  q.comp (MulEquiv.arrowCongr α (MulEquiv.refl Kˣ)).toMonoidHom

theorem indexedTorus_surjective (hs : Function.Surjective q) :
    Function.Surjective (indexedTorus α q) :=
  hs.comp (MulEquiv.arrowCongr α (MulEquiv.refl Kˣ)).surjective

theorem indexedTorus_eq_one (hq : ∀ z, q z = 1 ↔ ∃ c : Kˣ, ∀ j, z j = c) (z : I → Kˣ) :
    indexedTorus α q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c := by
  change q (fun j => z (α.symm j)) = 1 ↔ _
  rw [hq]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun i => (congrArg z (α.symm_apply_apply i)).symm.trans (hc (α i))⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun j => hc (α.symm j)⟩

variable {J' F G : Type*} [Field F] [Algebra K F] [Field G] [Algebra K G]
  {e : Place K F ≃ Place K G} {P : J → Place K F} {Q : J' → Place K G}

/-- Corresponding principal divisors retain their boundary evaluations
under independent orderings of the two sets of marks. -/
theorem BoundaryTransport.reindex {q : (J → Kˣ) →* A} {p : (J' → Kˣ) →* A}
    (h : BoundaryTransport e P Q q p) (β : I ≃ J') :
    BoundaryTransport e (fun i => P (α i)) (fun i => Q (β i))
      (indexedTorus α q) (indexedTorus β p) := by
  intro f g z y hf hg ho hz hy
  refine h f g (fun j => z (α.symm j)) (fun j => y (β.symm j)) hf hg ho
    (fun j => ?_) (fun j => ?_)
  · simpa only [α.apply_symm_apply] using hz (α.symm j)
  · simpa only [β.apply_symm_apply] using hy (β.symm j)

end AlgebraicCurve.Modulus
