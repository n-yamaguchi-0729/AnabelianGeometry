/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ShiftedProjection
public import Nyll.NeukirchUchida.Positive.Rank.ProjectionSupport

/-! # Detecting one coefficient orbit along a moving family -/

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
/-- The coefficient action at the identity coordinate stays in one
orbit along the ultrafilter. At each place the detecting translate
can be different, as can the subset of conjugates in that orbit. -/
theorem exists_anchor_orbit (o : I) (ho : g o = 1) (hcard : Fintype.card I < w₀.card)
    {x : B} (hx : x ∈ D) (hn : ∀ c ∈ w₀, x ≠ b c)
    (hx' : ∀ᶠ j in l, AperiodicResidue p (P 1 j).W x) :
    ∃ e : C ≃+* C, ∀ᶠ j in l, SameFrobeniusOrbit p ((P 1 j).weight inclC b) e := by
  obtain ⟨S, hS, m, y, hm, hy, hp⟩ := exists_shifted_projection ih hK hL h H hs
    g σ hσ hprod P hU hu hw w₀ hwe hb hg hx hn
  let ρ (j : J) := (P 1 j).weight inclC b
  refine exists_eventual_frobenius_orbit S hS ρ ?_
  filter_upwards [hx', hp] with j hj hP
  let s := orbitPart inclC b (U j) g (Q j) (ρ j)
  let f (g' : RingAut A) := normalizedValue (U j) g' (P g' j) inclC b (ρ j) x
  have ho' : o ∈ s := by
    apply (mem_orbitPart (P := Q j) inclC b).mpr
    rw [ho]
    exact ⟨0, 0, fun _ ↦ rfl⟩
  have hf : Aperiodic p (f (g o)) := by
    rw [ho]
    exact normalizedValue_aperiodic (U j) 1 (P 1 j) inclC b (ρ j) hj
  refine supported_of_translated_projections («R» := R) (U j) (ρ j) S s
    (fun i ↦ f (g i)) w₀ ((Finset.card_le_univ s).trans_lt hcard) ho' hf ?_
  intro c hc
  exact ⟨m (ρ j) ⟨c, hc⟩, y (ρ j) ⟨c, hc⟩, hm _ _, hy _ _, hP (ρ j) ⟨c, hc⟩⟩

end Nyll.NeukirchUchida.Positive
