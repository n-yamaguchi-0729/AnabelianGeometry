/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.WeightedRadicals
public import Nyll.NeukirchUchida.Positive.ResidueCoordinate
public import Nyll.NeukirchUchida.KummerMap.UnitClasses

/-! # A weighted coordinate in a common residue field -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open Horizontal (integralRoot)
open scoped Horizontal

variable {K L A B M E : Type*} [Field K] [Field L] [Field A] [Field B] [Field M] [Field E]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Algebra K M] [Algebra M A] [IsScalarTower K M A] [IsAlgClosure M A] [Algebra E A]
    {p d n r : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L] [NeZero n]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/perfectClosure K A)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}
    (U : ValuationSubring A) (g : RingAut A) (σ : M →+* E)

local notation "T" => U.comap g.toRingHom
local notation "V" => U.comap (algebraMap E A)

/-- A matched unit class has a representative whose value in a specified
coordinate realizes the weighted congruence. -/
theorem weighted_coordinate (hσ : ∀ y, algebraMap E A (σ y) = g (algebraMap M A y))
    (P : DivisorMatch φ T p d)
    (hM : ∀ s : Gal(A/M), (perfectionGalois K A).symm (s.restrictScalars K) ∈ H)
    (hr : ∀ ζ, P.e (residue P.W (integralRoot P.W ζ)) ^ r = residue T (integralRoot T (χ ζ)))
    {q : Classes n M} (hq : q ∈ unitClasses ((T).comap (algebraMap M A)) n)
    (x : P.W) (h : ∀ y : Mˣ, q = classOf n y →
      Rel (onPerfections φ) H χ (x : B) (algebraMap M A y)) :
    ∃ y : Mˣ, q = classOf n y ∧
      ∃ a : U, (a : A) = algebraMap E A (σ y) ∧ IsUnit a ∧
        ∃ z : ResidueField U, z ∈ perfectClosure (ResidueField V) (ResidueField U) ∧
          z ^ n = ResidueField.map (U.comapHom g.toRingHom) (P.e (residue P.W x)) ^ r /
            residue U a := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
  obtain ⟨y, hy, he⟩ := hq
  have hy' : (T).valuation (algebraMap M A y) = 1 :=
    ((T).valuation_comap_isEquiv (algebraMap M A)).eq_one_iff_eq_one.mpr hy
  let b : T := ⟨_, ((T).valuation_le_one_iff _).mp hy'.le⟩
  obtain ⟨z, hz, hz'⟩ := P.weighted_radical hM hr x b (h y he.symm)
  obtain ⟨a, ha, hu, hres⟩ := residue_coordinate U g σ hσ b (y := y) rfl
    (((T).valuation_eq_one_iff _).mpr hy')
  refine ⟨y, he.symm, a, ha, hu, _, map_perfected_residue U g σ hσ p hz, ?_⟩
  rw [← map_pow, hz', map_div₀, map_pow, hres]

end Nyll.NeukirchUchida.Positive
