/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerResidueRoots

/-! # Specialization of the Kummer relation at matched decomposition groups -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap Horizontal
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsAlgClosed A] [IsAlgClosed B]
    (p : ℕ) [Fact p.Prime] [CharP A p] [CharP B p]
    {U : ValuationSubring A} {W : ValuationSubring B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {n : ℕ} [NeZero n]
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

local notation "V" => U.comap (algebraMap K A)
local notation "T" => W.comap (algebraMap L B)

local notation "G" k:max E:max R:max =>
  Gal(ResidueField R/ResidueField (ValuationSubring.comap R (algebraMap k E)))

/-- The transported residual coefficients are equivariant for the induced
isomorphism of residue Galois groups. -/
theorem residueCoefficients_equivariant
    {ψ : (G K A U) ≃ₜ* (G L B W)}
    (hD : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hψ : ∀ (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L),
      t.val = φ s.val → ψ (residueAction K U s) = residueAction L W t)
    (hχ : Equivariant φ ⊤ χ) :
    Equivariant (K := ResidueField V) (L := ResidueField T) ψ ⊤
      (residueCoefficients p U W χ) := by
  intro σ _ ζ
  obtain ⟨s, rfl⟩ := residueAction_surjective K U σ
  let t : W.decompositionSubgroup L := ⟨φ s.val, (hD _).mp s.property⟩
  obtain ⟨x, rfl⟩ := (residueRoots p W n).surjective ζ
  rw [hψ s t rfl, ← residueRoots_action, residueCoefficients_apply, residueCoefficients_apply,
    ← residueRoots_action]
  exact congrArg (residueRoots p U n) (hχ s.val trivial x)

/-- For two integral radicands whose Kummer multipliers agree, reduction gives
the Kummer relation with the specialized coefficient map. -/
theorem residue_rel
    {ψ : (G K A U) ≃ₜ* (G L B W)}
    (hD : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hψ : ∀ (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L),
      t.val = φ s.val → ψ (residueAction K U s) = residueAction L W t)
    {a : T} {b : V}
    (h : Rel φ ⊤ χ (algebraMap L B (a : L)) (algebraMap K A (b : K))) :
    Rel (K := ResidueField V) (L := ResidueField T) ψ ⊤ (residueCoefficients p U W χ)
      (algebraMap (ResidueField T) (ResidueField W) (residue T a))
      (algebraMap (ResidueField V) (ResidueField U) (residue V b)) := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  let x : W := ⟨u, mem_of_pow_mem W (n := n) (hu.symm ▸ a.property)⟩
  let y : U := ⟨v, mem_of_pow_mem U (n := n) (hv.symm ▸ b.property)⟩
  refine ⟨residue W x, residue U y, ?_, ?_, fun σ _ ↦ ?_⟩
  · have hx : x ^ n = W.comapHom _ a := Subtype.ext hu
    rw [← map_pow, hx, residue_algebraMap]
  · have hy : y ^ n = U.comapHom _ b := Subtype.ext hv
    rw [← map_pow, hy, residue_algebraMap]
  obtain ⟨s, rfl⟩ := residueAction_surjective K U σ
  let t : W.decompositionSubgroup L := ⟨φ s.val, (hD _).mp s.property⟩
  obtain ⟨ζ, h₁, h₂⟩ := hp s.val trivial
  have hx : t • x = integralRoot W ζ * x := Subtype.ext h₁
  have hy : s • y = integralRoot U (χ ζ) * y := Subtype.ext h₂
  refine ⟨residueRoots p W n ζ, ?_, ?_⟩
  · rw [hψ s t rfl, residueAction_apply, hx, map_mul, residueRoots_apply]
  · rw [residueAction_apply, hy, map_mul, residueCoefficients_apply, residueRoots_apply]

end Nyll.NeukirchUchida.Positive
