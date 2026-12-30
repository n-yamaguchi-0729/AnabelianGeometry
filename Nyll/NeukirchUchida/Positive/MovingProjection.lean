/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.NormProjection
public import Nyll.NeukirchUchida.Horizontal.GenericFamily

/-! # Uniform representatives along a generic family of divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing KummerMap GaloisCohomology Filter
open Horizontal (GenericFamily)
open scoped Horizontal

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    [Algebra (ZMod p) A] [CharP A p] [IsAlgClosed A]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))

local notation "C" => algebraicClosure (ZMod p) A
local notation "inclC" => algebraMap (algebraicClosure (ZMod p) A) A

variable [IsAlgClosed (algebraicClosure (ZMod p) A)]
    {b : algebraicClosure (ZMod p) A →+* B}
    (h : Horizontal.Aligned φ (algebraMap (algebraicClosure (ZMod p) A) A) b)
    (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "D" => imageFixedField (onPerfections φ) H
local notation "ι" => Units.map
  (RingHom.toMonoidHom (algebraMap (imageFixedField (onPerfections φ) H) B))

variable {M : Type w} [Field M] [Algebra K M] [FiniteDimensional K M]
    [Algebra M A] [IsScalarTower K M A]
    [Algebra M (fixedField H.toSubgroup)] [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)]
    {k : Type w} [Field k] [Finite k] [Algebra k M]
    {s : Set M} (hs : IsTranscendenceBasis k (Subtype.val : s → M)) [Finite s]

local notation "R" => adjoin k s

variable [Algebra (adjoin k s) A]
    [Algebra.IsAlgebraic (adjoin k s) A]
    {E : IntermediateField (adjoin k s) A} [FiniteDimensional (adjoin k s) E]
    {I : Type w} [Fintype I] (g : I → RingAut A)
    (σ : I → M →ₐ[adjoin k s] E) (hσ : ∀ i y, algebraMap E A (σ i y) = g i (algebraMap M A y))
    (hprod : ∀ y : M, algebraMap (adjoin k s) E (Algebra.norm (adjoin k s) y) = ∏ i, σ i y)

variable {J : Type*} {l : Filter J} {U : J → ValuationSubring A}
    (P : ∀ (g : RingAut A) (j : J), DivisorMatch φ ((U j).comap g.toRingHom) p d)
    (hU : ∀ j, IsDivisorial (ZMod p) ((U j).comap (algebraMap K A)))
    (hu : GenericFamily l U) (hw : ∀ g, GenericFamily l (fun j ↦ (P g j).W))

local notation "Q" j:max => fun i ↦ P (g i) j

include ih hK hL h hs hσ hprod hU hu hw in
/-- A single exceptional set of indices suffices for all coefficient
automorphisms, since all representatives belong to the same lattice. -/
theorem exists_moving_projection {x : B} (hx : x ∈ D) (hn : x ≠ 0) :
    ∃ S : Set (C ≃+* C), S.Finite ∧ ∃ (m : (C ≃+* C) → ℕ) (y : (C ≃+* C) → (R)ˣ),
      (∀ e, m e ≠ 0) ∧ (∀ e, y e ≠ 1 → ∃ r ∈ S, SameFrobeniusOrbit p r e) ∧
      ∀ᶠ j in l, ∀ e, ∃ z : U j, (z : A) = algebraMap R A (y e) ∧ IsUnit z ∧ ∃ c : C,
        (∏ i ∈ orbitPart inclC b (U j) g (Q j) e,
          normalizedValue (U j) (g i) (P (g i) j) inclC b e x) ^ m e =
          residue (U j) z * constantReduction (ZMod p) (U j) c := by
  let X : (D)ˣ := Units.mk0 ⟨x, hx⟩ (fun h0 ↦ hn (congrArg Subtype.val h0))
  obtain ⟨t, ht, S, hS, he⟩ :=
    exists_norm_projection ih hK hL h H hs g σ hσ hprod X
  choose m y hm hy hp using he
  refine ⟨S, hS, m, y, hm, hy, ?_⟩
  have ht' : ∀ᶠ j in l, ∀ v ∈ t, v ∈ ((U j).comap (algebraMap R A)).unitGroup :=
    (eventually_all_finite ht).mpr fun v _ ↦ (hu.comap _).units v
  have hx' : ∀ᶠ j in l, ∀ i, ι X ∈ (P (g i) j).W.unitGroup :=
    eventually_all.mpr fun i ↦ (hw (g i)).units _
  filter_upwards [ht', hx'] with j hj hX
  intro e
  exact hp e (U j) (hU j) (fun {_} h' ↦ hj _ h') (Q j) hX

end Nyll.NeukirchUchida.Positive
