/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.LevelWeights
public import Nyll.NeukirchUchida.Positive.NormReduction

/-! # Specializing a finite-rank norm family at one divisor -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing KummerMap
open Horizontal (integralRoot)
open scoped Horizontal

/-- Lift an evaluated norm representative through the two restrictions of
the ambient valuation. This applies to every linear combination of the
chosen family, including the elements obtained by projection. -/
theorem lift_norm_reduction {R E A : Type*} [Field R] [Field E] [Field A]
    [Algebra R E] [Algebra E A] (U : ValuationSubring A)
    {x : R} {y : ResidueField (U.comap (algebraMap E A))}
    (h :
      let V := U.comap (algebraMap E A)
      let W := V.comap (algebraMap R E)
      ∃ b : W, (b : R) = x ∧ IsUnit b ∧
        y = algebraMap (ResidueField W) (ResidueField V) (residue W b)) :
    ∃ c : U, (c : A) = algebraMap E A (algebraMap R E x) ∧ IsUnit c ∧
      algebraMap (ResidueField (U.comap (algebraMap E A))) (ResidueField U) y = residue U c := by
  obtain ⟨b, rfl, hu, rfl⟩ := h
  let f := (U.comap (algebraMap E A)).comapHom (algebraMap R E)
  let l := U.comapHom (algebraMap E A)
  exact ⟨l (f b), rfl, (hu.map f).map l, rfl⟩

variable {K A M : Type*} [Field K] [Field A] [Field M]
    [Algebra K A] [IsAlgClosure K A] [Algebra K M] [Algebra M A] [IsScalarTower K M A]
    (H : OpenSubgroup Gal(A/perfectClosure K A))
    [Algebra M (fixedField H.toSubgroup)] [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)]

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Infinite K] [Infinite L] [Algebra.EssFiniteType (ZMod p) K]
    [Algebra.EssFiniteType (ZMod p) L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} (c : Coefficients (onPerfections φ))
    (R : Type*) {E : Type*} [Field R] [Field E]
    [Algebra R M] [Algebra R E] [Algebra E A]
    {I : Type*} [Fintype I] (U : ValuationSubring A) (g : I → RingAut A)
    (σ : I → M →ₐ[R] E) (hσ : ∀ i y, algebraMap E A (σ i y) = g i (algebraMap M A y))
    (hprod : ∀ y : M, algebraMap R E (Algebra.norm R y) = ∏ i, σ i y)
    (P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d)

local notation "V" => U.comap (algebraMap E A)
local notation "U'" i:max => U.comap (RingEquiv.toRingHom (g i))
local notation "D" => imageFixedField (onPerfections φ) H
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap D B))

local notation "W" => ValuationSubring.comap V (algebraMap R E)

include hσ hprod in
/-- The same integral family represents every prime-to-characteristic
weighted product after specialization, with weights independent of the
input family. Its value map lifts through the restricted rational place. -/
theorem specialize_level_norm_family {Ω : Type*} [Field Ω] {ρ : I → Ω ≃+* Ω}
    (he : ∀ (n : ℕ) [NeZero n] (r : I → ℕ), (∀ i x, x ^ n = 1 → ρ i x = x ^ r i) →
      ∀ i ζ, (P i).e (residue (P i).W (integralRoot (P i).W ζ)) ^ r i =
        residue (U' i) (integralRoot (U' i) (c.roots n ζ)))
    (x : (D)ˣ) (hx : ∀ i, ι x ∈ (P i).W.unitGroup)
    {T : Submodule ℤ (Additive Rˣ)} {a : ℕ → T}
    (ha :
      letI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
      letI : IsAlgClosed B := IsAlgClosure.isAlgClosed L
      letI := closure_perfection K A
      letI := closure_perfection L B
      letI : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
      letI : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
      ∀ n hn, descendedNorm R M p hn (c.levelSystem p H x n hn) = classOf n (a n).val.toMul)
    (ht : ∀ t : T, t.val.toMul ∈ (W).unitGroup) :
    ∃ v : T →ₗ[ℤ] Additive (ResidueField V)ˣ,
      (∀ t : T, ∃ b : W, (b : R) = (t.val.toMul : R) ∧ IsUnit b ∧
        ((v t).toMul : ResidueField V) =
          algebraMap (ResidueField W) (ResidueField V) (residue W b)) ∧
      ∀ n : ℕ, p.Coprime n → ∀ r : I → ℕ, (∀ i y, y ^ n = 1 → ρ i y = y ^ r i) →
        ∃ z : ResidueField U, z ∈ perfectClosure (ResidueField V) (ResidueField U) ∧
          (∏ i, conjugateResidue U (g i) (P i)
            ((P i).W.unitGroupMulEquiv ⟨ι x, hx i⟩ : (P i).W) ^ r i) /
            algebraMap (ResidueField V) (ResidueField U) ((v (a n)).toMul : ResidueField V) =
              z ^ n := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
  obtain ⟨v, hv⟩ := exists_norm_reduction V ht
  refine ⟨v, hv, fun n hn r hr ↦ ?_⟩
  have := Coefficients.neZero_of_coprime p hn
  obtain ⟨b, hb, hu, hb'⟩ := lift_norm_reduction (R := R) (E := E) U (hv (a n))
  obtain ⟨z, hz, hz'⟩ := level_weighted_norm H c R U g σ hσ hprod P hn r (he n r hr)
    x hx (a n).val.toMul (ha n hn) b hb hu
  refine ⟨z, hz, ?_⟩
  rw [hb']
  exact hz'.symm

end Nyll.NeukirchUchida.Positive
