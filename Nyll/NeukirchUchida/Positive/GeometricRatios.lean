/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch
public import Nyll.NeukirchUchida.Positive.PrimeResiduePower
public import Nyll.NeukirchUchida.Positive.PrimeResidueQuotient

/-! # Power ratios along matched divisors at intermediate fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Horizontal KummerMap
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A}
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    {C : IntermediateField K A} {D : IntermediateField L B}
    {ψ : Gal(A/C) ≃ₜ* Gal(B/D)}
    (hψ : ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K))

include hψ in
private theorem match_geometric_action (P : DivisorMatch φ U p d)
    (t : P.W.decompositionSubgroup D) :
    ∃ s : U.decompositionSubgroup K, s.val = (ψ.symm t.val).restrictScalars K ∧
      ∀ x, P.e.symm (residueAction K U s x) = residueAction D P.W t (P.e.symm x) := by
  let t' : P.W.decompositionSubgroup L := ⟨t.val.restrictScalars L, t.property⟩
  have ht : t'.val = φ ((ψ.symm t.val).restrictScalars K) := by
    exact (congrArg (fun g : Gal(B/D) ↦ g.restrictScalars L)
      (ψ.apply_symm_apply t.val).symm).trans (hψ _)
  let s : U.decompositionSubgroup K :=
    ⟨(ψ.symm t.val).restrictScalars K, (P.decomp _).mpr (by rw [← ht]; exact t'.property)⟩
  refine ⟨s, rfl, fun x ↦ ?_⟩
  have he (z : ResidueField P.W) : residueAction D P.W t z = residueAction L P.W t' z := by
    obtain ⟨a, rfl⟩ := residue_surjective z
    rfl
  rw [he, RingEquiv.symm_apply_eq, P.action s t' ht, P.e.apply_symm_apply]

variable [IsAlgClosure K A] [IsAlgClosure L B] {ℓ : ℕ} [Fact ℓ.Prime]

include hψ in
/-- After restricting the group isomorphism to corresponding intermediate
fields, each matched divisor has a common adjusting exponent for all
integral Kummer pairs. The quotient uses the ambient residue field. -/
theorem DivisorMatch.geometric_ratios (P : DivisorMatch φ U p d)
    (χ : rootsOfUnity ℓ B ≃* rootsOfUnity ℓ A) :
    ∃ r : ℕ, r.Coprime ℓ ∧ ∀ (x : A) (y : B), Rel ψ ⊤ χ y x →
      ∀ (hx : x ∈ U) (hy : y ∈ P.W), ∃ z : ResidueField P.W,
        z ∈ perfectClosure (ResidueField (P.W.comap (algebraMap D B))) (ResidueField P.W) ∧
        z ^ ℓ = P.e.symm (residue U ⟨x, hx⟩) / (residue P.W ⟨y, hy⟩) ^ r := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : IsAlgClosure D B := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := L) D⟩
  obtain ⟨r, hr, he⟩ := exists_residue_coefficient_power p P.e.symm χ
  refine ⟨r, hr, fun x y h hx hy ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hp⟩ := h
  refine residue_quotient_in_perfection (K := K) (L := D) p P.e.symm χ he
    ⟨y, hy⟩ ⟨x, hx⟩ hu hv ?_
  intro t
  obtain ⟨s, hs, hs'⟩ := match_geometric_action hψ P t
  obtain ⟨ζ, h₁, h₂⟩ := hp (ψ.symm t.val) trivial
  rw [ψ.apply_symm_apply] at h₁
  refine ⟨s, hs', ζ, h₁, ?_⟩
  rw [hs]
  exact h₂

end Nyll.NeukirchUchida.Positive
