/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import StacksFrontier.AlgebraicGeometry.Scheme.ClopenIdempotent

/-!
# Connectedness from integral global sections

A disconnection of a scheme produces a nontrivial idempotent global section
by gluing the constant sections zero and one. Consequently, a scheme whose
ring of global sections is a domain is connected. In particular, a scheme
over a field is connected when its actual global-sections map is an
isomorphism. This is the section-to-connectedness step used for the fibres
of the canonical relative normalization.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- Triviality of actual global idempotent sections makes a scheme preconnected. -/
lemma Scheme.preconnectedSpace_of_globalSections_idempotents (X : Scheme.{u})
    (h : ∀ e : Γ(X, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1) :
    PreconnectedSpace X := by
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  obtain ⟨e, he, heq⟩ := Scheme.exists_isIdempotentElem_basicOpen_eq s hs
  rcases h e he with rfl | rfl
  · exact Or.inl (by simpa only [Scheme.basicOpen_zero, Opens.coe_bot] using heq.symm)
  · exact Or.inr (by simpa only [Scheme.basicOpen_one, Opens.coe_top] using heq.symm)

/-- Nontrivial global sections with only trivial idempotents make a scheme connected. -/
lemma Scheme.connectedSpace_of_globalSections_idempotents (X : Scheme.{u})
    [Nontrivial Γ(X, ⊤)]
    (h : ∀ e : Γ(X, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1) : ConnectedSpace X := by
  have : PreconnectedSpace X := X.preconnectedSpace_of_globalSections_idempotents h
  have hNonempty : Nonempty X := by
    rcases isEmpty_or_nonempty X with hX | hX
    · have : Subsingleton Γ(X, ⊤) := inferInstance
      exact (zero_ne_one (Subsingleton.elim (0 : Γ(X, ⊤)) 1)).elim
    · exact hX
  exact { toNonempty := hNonempty }

/-- A bijective map from a field to the actual global sections makes the scheme connected. -/
lemma Scheme.connectedSpace_of_bijective_globalSections
    {K : Type u} [Field K] (X : Scheme.{u}) (φ : K →+* Γ(X, ⊤))
    (hφ : Function.Bijective φ) : ConnectedSpace X := by
  have : Nontrivial Γ(X, ⊤) := hφ.1.nontrivial
  refine X.connectedSpace_of_globalSections_idempotents fun e he => ?_
  obtain ⟨l, rfl⟩ := hφ.2 e
  have hl : IsIdempotentElem l := by
    apply hφ.1
    rw [map_mul]
    exact he
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hl with rfl | rfl
  · left
    exact map_zero φ
  · right
    exact map_one φ

/-- A scheme with an integral domain of global sections is connected. -/
lemma Scheme.connectedSpace_of_isDomain_globalSections (X : Scheme.{u})
    [IsDomain Γ(X, ⊤)] : ConnectedSpace X :=
  X.connectedSpace_of_globalSections_idempotents
    fun _ he => IsIdempotentElem.iff_eq_zero_or_one.mp he

/-- If the actual global-sections map of a scheme over a field is an
isomorphism, the scheme is connected. -/
lemma connectedSpace_of_isIso_appTop_to_field
    {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsIso f.appTop] : ConnectedSpace X := by
  let e : Γ(X, ⊤) ≅ CommRingCat.of K :=
    (asIso f.appTop).symm ≪≫ Scheme.ΓSpecIso (CommRingCat.of K)
  have : IsDomain Γ(X, ⊤) :=
    MulEquiv.isDomain K e.commRingCatIsoToRingEquiv.toMulEquiv
  exact X.connectedSpace_of_isDomain_globalSections

end AlgebraicGeometry
