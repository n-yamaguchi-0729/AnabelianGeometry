/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricRatios
public import Nyll.NeukirchUchida.Positive.GeometricKernel
public import Nyll.NeukirchUchida.Positive.PrimeClassTransport

/-! # Transport of prime power classes on the geometric fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open scoped Horizontal

private theorem geometric_fixes_root {k K A : Type*} [Field k] [Field K] [Field A]
    [Algebra K A] [Algebra k A] {n : ℕ} [NeZero n]
    (g : Gal(A/constantExtension k K A)) (ζ : rootsOfUnity n A) :
    restrictRootsOfUnity g n ζ = ζ := by
  apply rootsOfUnity.coe_injective
  exact g.commutes ⟨ζ.val.val, root_mem_constantExtension (NeZero.pos n)
    ((mem_rootsOfUnity' _ _).mp ζ.property)⟩

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    [IsScalarTower (ZMod p) K A] [IsScalarTower (ZMod p) L B]

local notation "C" => constantExtension (ZMod p) K A
local notation "D" => constantExtension (ZMod p) L B

/-- One identification of prime power classes over the constant extensions
works for every matched divisor. The correcting exponent may depend on the
match and is uniform in the representatives, including ratios and changes
by powers. No perfection is taken in the two source fields. -/
theorem exists_geometric_transport (hne : ℓ ≠ p) :
    ∃ f : Classes ℓ C ≃* Classes ℓ D,
      ∀ {U : ValuationSubring A} {d : ℕ} (P : DivisorMatch φ U p d),
      ∃ r : ℕ, r.Coprime ℓ ∧ ∀ (x : (C)ˣ) (y : (D)ˣ),
        f (classOf ℓ x) = classOf ℓ y →
        ∀ (hx : algebraMap C A x ∈ U) (hy : algebraMap D B y ∈ P.W),
        IsUnit (⟨_, hx⟩ : U) → IsUnit (⟨_, hy⟩ : P.W) →
        ∃ z : ResidueField P.W,
          z ∈ perfectClosure (ResidueField (P.W.comap (algebraMap D B))) (ResidueField P.W) ∧
          z ^ ℓ = P.e.symm (residue U ⟨_, hx⟩) / (residue P.W ⟨_, hy⟩) ^ r := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have : IsAlgClosure C A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) C⟩
  have : IsAlgClosure D B := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := L) D⟩
  obtain ⟨ψ, hψ, -⟩ := restrict_geometric (ZMod p) (ZMod p) φ
  let Ω := AlgebraicClosure (ZMod p)
  let i := (IsAlgClosed.lift : Ω →ₐ[ZMod p] A).toRingHom
  let j := (IsAlgClosed.lift : Ω →ₐ[ZMod p] B).toRingHom
  let χ := (rootsFromConstants j ℓ).symm.trans (rootsFromConstants i ℓ)
  have hχ : Equivariant ψ ⊤ χ := by
    intro g _ ζ
    rw [geometric_fixes_root, geometric_fixes_root]
  have hc := (Nat.coprime_primes hp.out hℓ.out).mpr hne.symm
  obtain ⟨f, hf⟩ := exists_prime_transport hc hχ
  refine ⟨f, fun {U d} P ↦ ?_⟩
  obtain ⟨r, hr, he⟩ := DivisorMatch.geometric_ratios hψ P χ
  exact ⟨r, hr, fun x y h hx hy _ _ ↦ he _ _ ((hf x y).mp h) hx hy⟩

end Nyll.NeukirchUchida.Positive
