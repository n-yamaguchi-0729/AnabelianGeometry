/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.SeparableGalois
public import Nyll.NeukirchUchida.MatchedOpen

/-! # Restriction to matched finite separable levels in imperfect characteristic -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B

/-- The given isomorphism expressed on the two separable closures. -/
def onSeparables (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : Gal(S/K) ≃ₜ* Gal(T/L) :=
  (separableGalois K A).symm.trans (φ.trans (separableGalois L B))

/-- Restriction of the original action to the second separable closure. -/
theorem onSeparables_apply (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (g : Gal(A/K)) :
    onSeparables φ (separableGalois K A g) = separableGalois L B (φ g) := by
  change separableGalois L B (φ ((separableGalois K A).symm (separableGalois K A g))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

section Restriction

variable {D C : Type*} [Field D] [Field C]
    [Algebra K D] [Algebra L C] [Algebra D A] [Algebra C B]
    [IsScalarTower K D A] [IsScalarTower L C B]
    [IsAlgClosure D A] [IsAlgClosure C B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (h : ∀ g : Gal(A/K),
      (∀ x : D, g (algebraMap D A x) = algebraMap D A x) ↔
        ∀ y : C, φ g (algebraMap C B y) = algebraMap C B y)

private theorem compact_absolute (K A : Type*) [Field K] [Field A] [Algebra K A]
    [IsAlgClosure K A] : CompactSpace Gal(A/K) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  exact (perfectionGalois K A).toHomeomorph.compactSpace

include h in
omit [IsAlgClosure K A] in
/-- Restriction of an isomorphism to corresponding fixed subgroups,
without any perfectness hypothesis on the fields. -/
theorem restrict_absolute :
    ∃ ψ : Gal(A/D) ≃ₜ* Gal(B/C), ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K) := by
  have : CompactSpace Gal(A/D) := compact_absolute D A
  have : CompactSpace Gal(B/C) := compact_absolute C B
  let e : Gal(A/D) ≃* Gal(B/C) :=
    { toFun := fun g ↦ AlgEquiv.ofCommutes (φ (g.restrictScalars K)).toRingEquiv
        ((h _).mp g.commutes)
      invFun := fun s ↦ AlgEquiv.ofCommutes (φ.symm (s.restrictScalars L)).toRingEquiv
        ((h _).mpr (by rw [φ.apply_symm_apply]; exact s.commutes))
      left_inv := fun g ↦ AlgEquiv.restrictScalarsHom_injective K
        (φ.symm_apply_apply (g.restrictScalars K))
      right_inv := fun s ↦ AlgEquiv.restrictScalarsHom_injective L
        (φ.apply_symm_apply (s.restrictScalars L))
      map_mul' := fun g t ↦ AlgEquiv.restrictScalarsHom_injective L
        (map_mul φ (g.restrictScalars K) (t.restrictScalars K)) }
  have hc : Continuous e.toEquiv := by
    have he := (InfiniteGalois.restrictScalarsHom_continuous L C B).isClosedEmbedding
      (AlgEquiv.restrictScalarsHom_injective L)
    exact he.isEmbedding.continuous_iff.mpr (φ.continuous.comp
      (InfiniteGalois.restrictScalarsHom_continuous K D A))
  exact ⟨⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩, fun _ ↦ rfl⟩

end Restriction

/-- The map of a finite separable level into the original algebraic closure. -/
def sepLevelMap (D : FiniteGaloisIntermediateField K (separableClosure K A)) : D →+* A :=
  (algebraMap (separableClosure K A) A).comp (algebraMap D (separableClosure K A))

private theorem fixes_level_iff (D : FiniteGaloisIntermediateField K (separableClosure K A))
    (g : Gal(A/K)) :
    (∀ x, g (sepLevelMap D x) = sepLevelMap D x) ↔ separableGalois K A g ∈ D.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    apply Subtype.ext
    rw [separableGalois_apply]
    exact h ⟨x, hx⟩
  · intro h x
    exact (separableGalois_apply K A g x).symm.trans
      (congrArg (fun z : S ↦ (z : A)) (h x x.property))

/-- The correspondence of finite Galois fields also identifies their
fixing subgroups in the full algebraic closures. -/
theorem fixes_level {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K (separableClosure K A)}
    {C : FiniteGaloisIntermediateField L (separableClosure L B)}
    (m : Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ) D C) (g : Gal(A/K)) :
    (∀ x, g (sepLevelMap D x) = sepLevelMap D x) ↔
      ∀ y, φ g (sepLevelMap C y) = sepLevelMap C y := by
  rw [fixes_level_iff, fixes_level_iff, m.mem, onSeparables_apply]

end Nyll.NeukirchUchida.Positive
