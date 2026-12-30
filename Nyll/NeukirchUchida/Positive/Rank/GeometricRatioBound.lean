/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricSpecialization
public import Nyll.NeukirchUchida.Positive.Rank.Translates
public import Nyll.NeukirchUchida.Positive.KummerDescent
public import Nyll.NeukirchUchida.Gonality.Power.GeometricRatios

/-! # Uniform bounds on distinct translates reducing to powers -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField Module
open scoped Horizontal
open Horizontal (fiberConstants)

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]

variable (P : DivisorMatch φ U p d) (F : IntermediateField (ZMod p) L)

local notation "R" => ResidueField P.place
local notation "Ω" => ResidueField P.W
local notation "baseK" => fiberConstants F P.place
local notation "D" => constantExtension (ZMod p) L B
local notation "C" => algebraicClosure (ZMod p) A

/-- If the transported residue is transcendental, the number of
distinct power ratios is bounded independently of the purely
inseparable depth of the transported coordinate or of the roots. -/
theorem DivisorMatch.geometric_ratio_bound {t : K} (ht : algebraMap K A t ∈ U)
    (hs : ¬ P.specializes F t) {m : ℕ}
    (hg : ∃ z : R, Transcendental baseK z ∧ FiniteDimensional baseK⟮z⟯ R ∧ finrank baseK⟮z⟯ R ≤ m)
    {ℓ : ℕ} (hℓ : 1 < ℓ) (hn : p.Coprime ℓ) {ι : Type*} [Fintype ι]
    {a : ι → C} {b : C} (ha : Function.Injective a) (hb : ∀ i, a i ≠ b)
    (hr : ∀ i, let x := (algebraMap K A t - (a i : A)) / (algebraMap K A t - (b : A))
      ∀ h : x ∈ U, IsUnit (⟨_, h⟩ : U) →
        letI := fibreAlgebra F P.W
        ∃ c : Ω, IsAlgebraic baseK c ∧ c ≠ 0 ∧
          ∃ y ∈ perfectClosure (ResidueField (P.W.comap (algebraMap D B))) Ω,
            y ^ ℓ = P.e.symm (residue U ⟨x, h⟩) / c) :
    Fintype.card ι ≤ 3 * ℓ * m := by
  let _ := fibreAlgebra F P.W
  have hT : IsScalarTower baseK R Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have : CharP R p := residue_charP P.place
  have : CharP baseK p := (algebraMap baseK R).charP (algebraMap baseK R).injective p
  have hc : (ℓ : baseK) ≠ 0 := (neZero_cast baseK hn).out
  obtain ⟨z, hz, hf, hm⟩ := hg
  let j := translateConstants (k := ZMod p) U P.e.symm baseK
  have ht' := P.transcendental_of_not_specializes F hs ht
  refine le_trans (@Gonality.power_ratios_geometric baseK ι R Ω _ _ _ _ _ _ _ hT ℓ hℓ hc z hz hf
    _ (P.geometric_mem F ht) ht' (j ∘ a) (j.injective.comp ha) (j b)
    (fun i ↦ j.injective.ne (hb i)) ?_) (Nat.mul_le_mul_left _ hm)
  intro i
  obtain ⟨h, hu, he⟩ := translate_ratio U P.e.symm baseK ⟨algebraMap K A t, ht⟩ ht' (a i) b
  obtain ⟨c, hc', hc₀, y, hy, hy'⟩ := hr i h hu
  let c' : algebraicClosure baseK Ω := ⟨c, mem_algebraicClosure_iff.mpr hc'⟩
  refine ⟨c', fun h ↦ hc₀ (congrArg Subtype.val h), y⁻¹,
    inv_mem (geometric_residue_mem (ZMod p) P.W baseK p hy), ?_⟩
  rw [inv_pow, hy', inv_div, he]
  rfl

end Nyll.NeukirchUchida.Positive
