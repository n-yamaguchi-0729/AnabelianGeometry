/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ProjectedNormRatio
public import Nyll.NeukirchUchida.Positive.NormFamily
public import Nyll.NeukirchUchida.Positive.LevelSpecialization
public import Nyll.NeukirchUchida.Positive.NormResidueFields

/-! # Projecting a finite-level norm along a Frobenius orbit -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing KummerMap GaloisCohomology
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

include ih hK hL h hs hσ hprod in
/-- One rational representative for every orbit, with a common finite
set of unit tests. Both are chosen before any of the places or matches.
The representative is trivial outside finitely many orbits. -/
theorem exists_norm_projection (x : (D)ˣ) :
    ∃ t : Set (R)ˣ, t.Finite ∧ ∃ S : Set (C ≃+* C), S.Finite ∧ ∀ e : C ≃+* C,
      ∃ (m : ℕ) (y : (R)ˣ), m ≠ 0 ∧ (y ≠ 1 → ∃ r ∈ S, SameFrobeniusOrbit p r e) ∧
      ∀ (U : ValuationSubring A), IsDivisorial (ZMod p) (U.comap (algebraMap K A)) →
        t ⊆ (U.comap (algebraMap R A)).unitGroup →
        ∀ P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d,
          (∀ i, ι x ∈ (P i).W.unitGroup) →
          ∃ z : U, (z : A) = algebraMap R A y ∧ IsUnit z ∧ ∃ c : C,
            (∏ i ∈ orbitPart inclC b U g P e, normalizedValue U (g i) (P i) inclC b e (ι x)) ^ m =
              residue U z * constantReduction (ZMod p) U c := by
  let c := coefficientsOfAligned h
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
  obtain ⟨T, hT, f, t, ht, hf, hu⟩ := exists_level_norm_family φ ih hK hL c H hs x
  obtain ⟨S, hS, he⟩ := exists_normalized_orbit_support.{w,w,w,w}
    (p := p) (d := d) (I := I) inclC b f φ
  refine ⟨t, ht, S, hS, fun e ↦ ?_⟩
  obtain ⟨m, q, hm, hq, hr⟩ := he e
  refine ⟨m, q.val.toMul, hm, fun hn ↦ hq (fun h0 ↦ hn (by rw [h0]; rfl)), ?_⟩
  intro U hU htU P hx
  let V := U.comap (algebraMap E A)
  let W := V.comap (algebraMap R E)
  have hw : t ⊆ W.unitGroup := by
    rw [show W = U.comap (algebraMap R A) from by
      unfold W V
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]]
    exact htU
  have : Algebra.IsAlgebraic E A := Algebra.IsAlgebraic.tower_top (K := R) E
  obtain ⟨_, _, iV, hV, _, _⟩ := hU.norm_residues k R E
  obtain ⟨v, hv, hpow⟩ := specialize_level_norm_family H c R U g σ hσ hprod P
    (ρ := fun i ↦ (P i).weight inclC b)
    (fun n _ r hρ i ↦ (P i).weight_roots inclC b h n (r i) (hρ i)) x hx
    (a := f) hf (hu W hw)
  obtain ⟨z, hz, hunit, hz'⟩ := lift_norm_reduction («R» := R) (E := E) U (hv q)
  obtain ⟨c', hres⟩ := hr U g P (ι x) hx v hpow
  rw [← IsScalarTower.algebraMap_apply R E A] at hz
  exact ⟨z, hz, hunit, c', hres.trans (congrArg (· * constantReduction (ZMod p) U c') hz')⟩

end Nyll.NeukirchUchida.Positive
