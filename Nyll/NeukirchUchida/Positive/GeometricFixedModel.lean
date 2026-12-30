/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricLevelBound
public import Nyll.NeukirchUchida.Positive.GeometricDegreeDescent
public import Nyll.NeukirchUchida.Positive.EmbeddedLevel

/-! # Descent of the opposite fixed field to the geometric perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

universe w

variable {K L B : Type*} {A : Type w}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsAlgClosure K A] [IsAlgClosure L B] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {e : B ≃+* A} {H : OpenSubgroup Gal(A/perfectClosure K A)}
    (M : Type w) [Field M] [Algebra K M] [FiniteDimensional K M]
    [Algebra M A] [IsScalarTower K M A]
    [Algebra M (fixedField H.toSubgroup)] [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)]

local notation "D" => imageFixedField (onPerfections φ) H

private theorem mem_of_opposite_model (hb : GeometricLevelBound p φ e H)
    {N : Type*} [Field N] [Algebra L N] [FiniteDimensional L N]
    [Algebra N B] [IsScalarTower L N B]
    (hn : ∀ y : N, algebraMap N B y ∈ D) (x : N) :
    e (algebraMap N B x) ∈ perfectClosure (constantExtension (ZMod p) M A) A := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure M A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) M⟩
  have : Algebra.IsAlgebraic N B := Algebra.IsAlgebraic.tower_top (K := L) N
  let _ : Algebra N A := (e.toRingHom.comp (algebraMap N B)).toAlgebra
  let j : B ≃ₐ[N] A := AlgEquiv.ofCommutes e fun _ ↦ rfl
  have : IsAlgClosure N A := ⟨inferInstance,
    Algebra.IsAlgebraic.of_injective j.symm.toAlgHom j.symm.injective⟩
  let _ : Algebra (ZMod p) M := Algebra.compHom M (algebraMap (ZMod p) K)
  let _ : Algebra (ZMod p) N := Algebra.compHom N (algebraMap (ZMod p) L)
  have : IsScalarTower (ZMod p) K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (ZMod p) L N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType (ZMod p) M := Algebra.EssFiniteType.comp (ZMod p) K M
  have : Algebra.EssFiniteType (ZMod p) N := Algebra.EssFiniteType.comp (ZMod p) L N
  refine geometric_degree_descent (K := M) (L := N) (A := A) (p := p) ?_ x
  intro k _ s hs y
  exact hb M k s hs ⟨_, hn y⟩

/-- A finite model on the opposite side can be chosen separately for
each element. Its embedding into the source closure comes from the
given closure isomorphism and does not assume equivariance. -/
theorem GeometricLevelBound.mem_geometric_model (hb : GeometricLevelBound p φ e H)
    (x : D) : e x ∈ perfectClosure (constantExtension (ZMod p) M A) A := by
  let J := target (onPerfections φ) H
  obtain ⟨N, _, _, _, _, _, _, _, _, hn⟩ :=
    exists_embedded_level_model J (s := {x}) (Set.finite_singleton x)
  obtain ⟨y, hy⟩ := hn x (Set.mem_singleton x)
  have ht (z : N) : algebraMap N B z ∈ D := by
    rw [IsScalarTower.algebraMap_apply N (fixedField J.toSubgroup) B]
    exact (algebraMap N (fixedField J.toSubgroup) z).property
  have h := mem_of_opposite_model M hb ht y
  rw [hy] at h
  exact h

end Nyll.NeukirchUchida.Positive
