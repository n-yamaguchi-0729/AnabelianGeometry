/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ShiftedProjection
public import Nyll.NeukirchUchida.Positive.Rank.ProjectedResidue

/-! # A projected residue function on a prescribed model -/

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

variable {J : Type*} {l : Ultrafilter J} {U : J → ValuationSubring A}
    (P : ∀ (g : RingAut A) (j : J), DivisorMatch φ ((U j).comap g.toRingHom) p d)
    (hU : ∀ j, IsDivisorial (ZMod p) ((U j).comap (algebraMap K A)))
    (hu : GenericFamily l.toFilter U) (hw : ∀ g, GenericFamily l.toFilter (fun j ↦ (P g j).W))

local notation "Q" j:max => fun i ↦ P (g i) j

variable (w₀ : Finset (algebraicClosure (ZMod p) A))
    (hwe : ∀ (e : algebraicClosure (ZMod p) A ≃+* algebraicClosure (ZMod p) A)
      (c : algebraicClosure (ZMod p) A), e c ∈ w₀ ↔ c ∈ w₀)
    (hb : ∀ c ∈ w₀, b c ∈ imageFixedField (onPerfections φ) H)
    (hg : ∀ i, ∀ c ∈ w₀, g i (algebraMap (algebraicClosure (ZMod p) A) A c) =
      algebraMap (algebraicClosure (ZMod p) A) A c)

include ih hK hL h hs hσ hprod hU hu hw hwe hb hg in
/-- For a fixed orbit representative, every translate of the identity
factor is tested by products of at most the degree of the projection
many factors. Only the identity coordinate must stay in the orbit. -/
theorem projected_value_of_orbit (o : I) (ho : g o = 1) {n : ℕ} (hn : Fintype.card I ≤ n)
    (hcard : 2 * Fintype.card I < w₀.card) (e : C ≃+* C)
    (he : ∀ᶠ j in l, SameFrobeniusOrbit p ((P 1 j).weight inclC b) e)
    (G : RingAut A → Prop)
    (hfix : ∀ r : RingAut A, (∀ z : C, r z = z) → G r →
      ∀ v : R, r (algebraMap R A v) = algebraMap R A v)
    {x : B} (hx : x ∈ D) (hne : ∀ c ∈ w₀, x ≠ b c) :
    ProjectedResidue p l U (fun j ↦ (P 1 j).W)
      (fun j ↦ adjustedEmbedding (U j) 1 (P 1 j) inclC b e) x n G := by
  obtain ⟨_, -, m, y, hm, -, hp⟩ := exists_shifted_projection ih hK hL h H hs
    g σ hσ hprod P hU hu hw w₀ hwe hb hg hx hne
  let f (j : J) (g' : RingAut A) := normalizedValue (U j) g' (P g' j) inclC b e x
  refine ⟨I, R, inferInstance, inferInstance, inferInstance, o,
    fun j ↦ orbitPart inclC b (U j) g (Q j) e, fun j i ↦ f j (g i),
    w₀, hn, hcard, hfix, ?_, ?_, ?_⟩
  · filter_upwards [he] with j hj
    apply (mem_orbitPart (P := Q j) inclC b).mpr
    rwa [ho]
  · filter_upwards [hw 1 x] with j hj
    refine ⟨hj, ?_⟩
    change f j (g o) = _
    rw [ho]
    exact normalizedValue_of_mem (U j) 1 (P 1 j) inclC b e hj
  intro c hc
  exact ⟨m e ⟨c, hc⟩, y e ⟨c, hc⟩, hm _ _, hp.mono fun _ hj ↦ hj e ⟨c, hc⟩⟩

end Nyll.NeukirchUchida.Positive
