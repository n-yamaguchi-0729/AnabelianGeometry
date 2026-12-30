/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.MovingProjection

/-! # A common finite orbit support for a family of translated products -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing KummerMap GaloisCohomology Filter
open Horizontal (GenericFamily)
open scoped Horizontal

private theorem collect_translates {W E D J : Type*} [Finite W] [One D]
    {l : Filter J} (s : E → E → Prop) (F : W → E → ℕ → D → J → Prop)
    (h : ∀ c : W, ∃ S : Set E, S.Finite ∧ ∃ (m : E → ℕ) (y : E → D),
      (∀ e, m e ≠ 0) ∧ (∀ e, y e ≠ 1 → ∃ r ∈ S, s r e) ∧
      ∀ᶠ j in l, ∀ e, F c e (m e) (y e) j) :
    ∃ S : Set E, S.Finite ∧ ∃ (m : W → E → ℕ) (y : W → E → D),
      (∀ c e, m c e ≠ 0) ∧ (∀ c e, y c e ≠ 1 → ∃ r ∈ S, s r e) ∧
      ∀ᶠ j in l, ∀ c e, F c e (m c e) (y c e) j := by
  choose S hS m y hm hy hp using h
  refine ⟨⋃ c, S c, Set.finite_iUnion hS, m, y, hm, ?_, eventually_all.mpr hp⟩
  intro c e hne
  obtain ⟨r, hr, he⟩ := hy c e hne
  exact ⟨r, Set.mem_iUnion.mpr ⟨c, hr⟩, he⟩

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

variable (w₀ : Finset (algebraicClosure (ZMod p) A))
    (hwe : ∀ (e : algebraicClosure (ZMod p) A ≃+* algebraicClosure (ZMod p) A)
      (c : algebraicClosure (ZMod p) A), e c ∈ w₀ ↔ c ∈ w₀)
    (hb : ∀ c ∈ w₀, b c ∈ imageFixedField (onPerfections φ) H)
    (hg : ∀ i, ∀ c ∈ w₀, g i (algebraMap (algebraicClosure (ZMod p) A) A c) =
      algebraMap (algebraicClosure (ZMod p) A) A c)

include ih hK hL h hs hσ hprod hU hu hw hwe hb hg in
/-- The translates are chosen from a finite field preserved by the
coefficient actions. This lets the orbit and the translate vary even
after the place has been selected. -/
theorem exists_shifted_projection {x : B} (hx : x ∈ D) (hn : ∀ c ∈ w₀, x ≠ b c) :
    ∃ S : Set (C ≃+* C), S.Finite ∧
      ∃ (m : (C ≃+* C) → w₀ → ℕ) (y : (C ≃+* C) → w₀ → (R)ˣ),
      (∀ e c, m e c ≠ 0) ∧
      (∀ e c, y e c ≠ 1 → ∃ r ∈ S, SameFrobeniusOrbit p r e) ∧
      ∀ᶠ j in l, ∀ (e : C ≃+* C) (c : w₀),
        ∃ z : U j, (z : A) = algebraMap R A (y e c) ∧ IsUnit z ∧ ∃ v : C,
          (∏ i ∈ orbitPart inclC b (U j) g (Q j) e,
            (normalizedValue (U j) (g i) (P (g i) j) inclC b e x -
              constantReduction (ZMod p) (U j) c)) ^ m e c =
            residue (U j) z * constantReduction (ZMod p) (U j) v := by
  let F (c : w₀) (e : C ≃+* C) (m : ℕ) (y : (R)ˣ) (j : J) :=
    ∃ z : U j, (z : A) = algebraMap R A y ∧ IsUnit z ∧ ∃ v : C,
      (∏ i ∈ orbitPart inclC b (U j) g (Q j) e,
        normalizedValue (U j) (g i) (P (g i) j) inclC b e (x - b c)) ^ m =
        residue (U j) z * constantReduction (ZMod p) (U j) v
  obtain ⟨S, hS, m, y, hm, hy, hp⟩ := collect_translates (l := l)
    (SameFrobeniusOrbit p) F (fun c ↦
      exists_moving_projection ih hK hL h H hs g σ hσ hprod P hU hu hw
        ((D).sub_mem hx (hb c c.property)) (sub_ne_zero.mpr (hn c c.property)))
  let τ (e : C ≃+* C) (c : w₀) : w₀ := ⟨e c, (hwe e c).mpr c.property⟩
  refine ⟨S, hS, fun e c ↦ m (τ e c) e, fun e c ↦ y (τ e c) e,
    fun e c ↦ hm _ _, fun e c ↦ hy _ _, ?_⟩
  have hmem : ∀ᶠ j in l, ∀ i, x ∈ (P (g i) j).W :=
    eventually_all.mpr fun i ↦ hw (g i) x
  filter_upwards [hp, hmem] with j hj hX
  intro e c
  obtain ⟨z, hz, hu', v, hres⟩ := hj (τ e c) e
  refine ⟨z, hz, hu', v, ?_⟩
  refine Eq.trans (congrArg (· ^ m (τ e c) e) (Finset.prod_congr rfl ?_)) hres
  intro i hi
  exact (normalizedValue_sub_constant (U j) (g i) (P (g i) j) inclC b e
    ((mem_orbitPart (P := Q j) (e := e) inclC b).mp hi) (hX i) c (hg i c c.property)).symm

end Nyll.NeukirchUchida.Positive
