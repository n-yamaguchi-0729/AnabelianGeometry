/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PrimeResidueQuotient
public import Nyll.NeukirchUchida.Positive.KummerResidueRoots
public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch

/-! # Radicals with a weight on the transported coordinate -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open Horizontal (residueAction integralRoot)
open scoped Horizontal

variable {A B : Type*} [Field A] [Field B] {p n r : ℕ} [Fact p.Prime] [NeZero n]
    {U : ValuationSubring A} {W : ValuationSubring B}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

include p in
private theorem inverse_coefficients [IsAlgClosed A] [IsAlgClosed B] [CharP A p] [CharP B p]
    (e : ResidueField W ≃+* ResidueField U)
    (hr : ∀ ζ, e (residue W (integralRoot W ζ)) ^ r = residue U (integralRoot U (χ ζ))) :
    ∃ θ : rootsOfUnity n A ≃* rootsOfUnity n B,
      (∀ ξ, e (residue W (integralRoot W (θ ξ))) = residue U (integralRoot U ξ) ^ 1) ∧
      ∀ ζ, θ (χ ζ) = ζ ^ r := by
  let i := residueRoots p U n
  let j := (residueRoots p W n).trans (e.toMulEquiv.restrictRootsOfUnity n)
  have hj (ζ) : (j ζ).val.val = e (residue W (integralRoot W ζ)) :=
    congrArg e (residueRoots_apply p W n ζ)
  refine ⟨i.trans j.symm, fun ξ ↦ ?_, fun ζ ↦ ?_⟩
  · rw [← hj, MulEquiv.trans_apply i j.symm, MulEquiv.apply_symm_apply, pow_one]
    exact residueRoots_apply p U n ξ
  apply j.injective
  rw [MulEquiv.trans_apply i j.symm, MulEquiv.apply_symm_apply, map_pow]
  apply rootsOfUnity.coe_injective
  change (residueRoots p U n (χ ζ)).val.val = ((j ζ).val ^ r : (ResidueField U)ˣ)
  rw [Units.val_pow_eq_pow_val, hj, hr, residueRoots_apply]

variable {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Algebra K M] [Algebra M A] [IsScalarTower K M A] [IsAlgClosure M A]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ} (P : DivisorMatch φ U p d)
    {H : OpenSubgroup Gal(A/perfectClosure K A)}

/-- For a matched class defined at a finite model, the weighted transported
residue and the residue of any integral representative have a quotient
which is a power in the perfected residue of that model. -/
theorem DivisorMatch.weighted_radical
    (hM : ∀ g : Gal(A/M), (perfectionGalois K A).symm (g.restrictScalars K) ∈ H)
    (hr : ∀ ζ, P.e (residue P.W (integralRoot P.W ζ)) ^ r = residue U (integralRoot U (χ ζ)))
    (x : P.W) (y : U) (h : Rel (onPerfections φ) H χ (x : B) (y : A)) :
    ∃ z : ResidueField U,
      z ∈ perfectClosure (ResidueField (U.comap (algebraMap M A))) (ResidueField U) ∧
      z ^ n = P.e (residue P.W x) ^ r / residue U y := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  obtain ⟨θ, hθ, ht⟩ := inverse_coefficients (p := p) P.e hr
  obtain ⟨u, v, hu, hv, hm⟩ := h
  have hu' : (u ^ r) ^ n = ((x ^ r : P.W) : B) := by
    rw [pow_right_comm, hu]
    rfl
  rw [← map_pow, ← map_pow, ← pow_one (residue U y)]
  refine residue_quotient_in_perfection (K := L) (L := M) p P.e θ hθ y (x ^ r) hv hu' ?_
  intro t
  let t' : U.decompositionSubgroup K := ⟨t.val.restrictScalars K, t.property⟩
  let s : P.W.decompositionSubgroup L := ⟨φ t'.val, (P.decomp _).mp t'.property⟩
  obtain ⟨ζ, h₁, h₂⟩ := hm _ (hM t.val)
  refine ⟨s, fun a ↦ ?_, χ ζ, h₂, ?_⟩
  · rw [P.action t' s rfl]
    obtain ⟨b, hb⟩ := residue_surjective (P.e a)
    rw [← hb]
    rfl
  · have h₁' : s.val u = ζ.val.val * u := h₁
    rw [map_pow, h₁', mul_pow, ht, rootsOfUnity.coe_pow]

end Nyll.NeukirchUchida.Positive
