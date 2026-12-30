/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.SpectralComparison

/-! # Restriction of an equivariant additive isometry -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory GaloisLevel IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}
    {E : FiniteGaloisIntermediateField K A} {F : FiniteGaloisIntermediateField L B}
    {m : Matches φ D C} {n : Matches φ E F}

/-- Additive data over one matched pair. The direction agrees with that
of a field isomorphism realizing the original group isomorphism. -/
structure AdditiveAt (m : Matches φ D C) where
  /-- Underlying additive bijection. -/
  iso : C ≃+ D
  /-- The distinguished unit. -/
  one : iso 1 = 1
  /-- Both normalized valuations agree. -/
  value : ∀ x, levelValue K D (iso x) = levelValue L C x
  /-- Equivariance for the finite Galois action. -/
  action : ∀ (g : Gal(D/K)) (x : C), iso (m.equiv g x) = g (iso x)

/-- Inverting the additive equivalence puts it in the contravariant direction. -/
theorem FiniteUpper.additiveAt {X Y : Type*} [Field X] [Field Y]
    [Algebra K X] [Algebra L Y] [IsSepClosure K X] [IsSepClosure L Y]
    {ψ : Gal(X/K) ≃ₜ* Gal(Y/L)} (h : FiniteUpper ψ)
    {U : FiniteGaloisIntermediateField K X} {V : FiniteGaloisIntermediateField L Y}
    (r : Matches ψ U V) : Nonempty (AdditiveAt r) := by
  obtain ⟨e, he, hv, ha⟩ := h.matched_additive r
  refine ⟨⟨e.symm, e.symm_apply_eq.mpr he.symm, fun x ↦ ?_, fun g x ↦ ?_⟩⟩
  · rw [← hv, e.apply_symm_apply]
  apply e.injective
  rw [e.apply_symm_apply, ha, e.apply_symm_apply]

namespace AdditiveAt

variable (u : AdditiveAt n)

/-- The action on the two ambient fields is intertwined by the given map. -/
theorem apply (g : Gal(A/K)) (x : F) :
    g (u.iso x) = (u.iso (n.equiv (AlgEquiv.restrictNormalHom E g) x) : A) := by
  rw [u.action]
  exact (g.restrictNormal_commutes E (u.iso x)).symm

/-- The underlying bijection respects any matched subextension. -/
theorem mem_iff (m : Matches φ D C) (x : F) :
    (x : B) ∈ C.toIntermediateField ↔ (u.iso x : A) ∈ D.toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup C.toIntermediateField,
    ← InfiniteGalois.fixedField_fixingSubgroup D.toIntermediateField,
    mem_fixedField_iff, mem_fixedField_iff]
  constructor
  · intro hx g hg
    rw [u.apply]
    have he : n.equiv (AlgEquiv.restrictNormalHom E g) x = x :=
      Subtype.ext ((n.equiv_apply g x).trans (hx _ ((m.mem g).mp hg)))
    rw [he]
  intro hx g hg
  obtain ⟨a, rfl⟩ := φ.surjective g
  have he := hx a ((m.mem a).mpr hg)
  rw [u.apply] at he
  rw [← n.equiv_apply a x, u.iso.injective (Subtype.ext he)]

end AdditiveAt

end Nyll.NeukirchUchida.Local
