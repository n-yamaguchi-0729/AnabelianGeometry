/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PureOrbitBound
public import Nyll.NeukirchUchida.Positive.LevelNormRank

/-! # Geometric degree tests at a finite level of the perfection -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsAlgClosure K A] [IsAlgClosure L B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) A]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A) (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField (onPerfections φ) H

/-- Every element of the opposite fixed field obeys the geometric
conjugate bound for every rational projection of each finite model.
Models inside the closure have the universe of the closure itself. -/
def GeometricLevelBound : Prop :=
  ∀ (M : Type w) [Field M] [Algebra K M] [FiniteDimensional K M]
    [Algebra M A] [IsScalarTower K M A]
    [Algebra M F] [IsScalarTower M F A] [IsPurelyInseparable M F]
    [Algebra (ZMod p) M] (k : IntermediateField (ZMod p) M) [Finite k] (s : Set M),
    IsTranscendenceBasis k (Subtype.val : s → M) → ∀ x : D,
      ∃ S : Set A, S.Finite ∧ S.ncard ≤ finrank (adjoin k s) M ∧
        ∀ g : RingAut A, (∀ z : algebraicClosure (ZMod p) A, g z = z) →
          (∀ y ∈ s, g (algebraMap M A y) = algebraMap M A y) → g (e x) ∈ S

variable [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]

/-- Equivariance at the original fields gives all geometric bounds,
including those on nonseparable finite models. -/
theorem geometricLevelBound_of_realization
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) :
    GeometricLevelBound p φ e H := by
  intro M _ _ _ _ _ _ _ _ _ k _ s hs x
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsScalarTower (ZMod p) K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType (ZMod p) M := Algebra.EssFiniteType.comp (ZMod p) K M
  have : Algebra.EssFiniteType k M := Algebra.EssFiniteType.of_comp (ZMod p) k M
  have := finite_over_basis hs
  have hx : e x ∈ F := by
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    have h : φ (g.restrictScalars K) x = x :=
      (mem_fixedField_iff _ _).mp x.property (onPerfections φ g) ⟨g, hg, rfl⟩
    exact e.symm_apply_eq.mp ((he _ _).symm.trans h)
  apply geometric_bound_of_perfectClosure (k := k) s
  let q := ringExpChar M
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem M q (⟨e x, hx⟩ : F)
  refine (mem_perfectClosure_iff_pow_mem q).mpr ⟨n, y, ?_⟩
  rw [IsScalarTower.algebraMap_apply M F A, hy, map_pow]
  rfl

end Nyll.NeukirchUchida.Positive
