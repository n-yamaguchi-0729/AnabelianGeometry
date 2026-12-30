/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Conjugation

/-!
# Transport of a cyclotomic test across an absolute Galois isomorphism

The first nontrivial radical is transported by Hilbert 90 at the bottom
exponent. The conjugation relation then forces the same action at a higher
exponent, without a prescribed matching of the higher roots of unity.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Cyclotomic

open IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n p k a : ℕ} {σ τ : Gal(A/K)}

/-- The open subgroup acting trivially on the `n`-th roots of unity. -/
def rootStabilizer (K A : Type*) [Field K] [Field A] [Algebra K A] [Algebra.IsIntegral K A]
    (n : ℕ) [NeZero n] : OpenSubgroup Gal(A/K) :=
  ⟨⨅ ζ : rootsOfUnity n A, MulAction.stabilizer Gal(A/K) ζ.val.val, by
    change IsOpen (↑(⨅ ζ : rootsOfUnity n A,
      MulAction.stabilizer Gal(A/K) ζ.val.val) : Set Gal(A/K))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite (fun ζ ↦ stabilizer_isOpen_of_isIntegral ζ.val.val)⟩

theorem mem_rootStabilizer [Algebra.IsIntegral K A] [NeZero n] :
    σ ∈ rootStabilizer K A n ↔ Fixes σ n := by
  change σ ∈ ⨅ ζ : rootsOfUnity n A, MulAction.stabilizer Gal(A/K) ζ.val.val ↔ _
  rw [Subgroup.mem_iInf]
  exact ⟨fun h z hz ↦ h (rootsOfUnity.mkOfPowEq z hz),
    fun h ζ ↦ h ζ.val.val ((mem_rootsOfUnity' _ _).mp ζ.property)⟩

theorem Fixes.restrict (h : Fixes σ n) (ζ : rootsOfUnity n A) :
    restrictRootsOfUnity σ n ζ = ζ :=
  rootsOfUnity.coe_injective (h _ ((mem_rootsOfUnity' _ _).mp ζ.property))

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]

/-- Transport a moved radical simultaneously for two elements. It suffices that
both elements act trivially on the coefficient group on both sides. -/
theorem transfer_moved (φ : Gal(A/K) ≃ₜ* Gal(B/L)) [NeZero n]
    (hs : Fixes σ n) (ht : Fixes τ n)
    (hs' : Fixes (φ σ) n) (ht' : Fixes (φ τ) n)
    {u : A} (hsu : σ (u ^ n) = u ^ n) (htu : τ (u ^ n) = u ^ n) (hu : τ u ≠ u) :
    ∃ v : B, φ σ (v ^ n) = v ^ n ∧ φ τ (v ^ n) = v ^ n ∧ φ τ v ≠ v := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  let U : OpenSubgroup Gal(A/K) :=
    ⟨MulAction.stabilizer Gal(A/K) (u ^ n), stabilizer_isOpen_of_isIntegral _⟩
  let V := (rootStabilizer L B n).comap φ.toMulEquiv.toMonoidHom (map_continuous φ)
  let H := U ⊓ (rootStabilizer K A n ⊓ V)
  have hσ : σ ∈ H := ⟨hsu, mem_rootStabilizer.mpr hs, mem_rootStabilizer.mpr hs'⟩
  have hτ : τ ∈ H := ⟨htu, mem_rootStabilizer.mpr ht, mem_rootStabilizer.mpr ht'⟩
  let χ : rootsOfUnity n B ≃* rootsOfUnity n A := mulEquivOfCyclicCardEq
    ((HasEnoughRootsOfUnity.natCard_rootsOfUnity B n).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity A n).symm)
  have hχ : Equivariant φ H χ := by
    intro g hg ζ
    have hB : Fixes (φ g) n := mem_rootStabilizer.mp hg.2.2
    have hA : Fixes g n := mem_rootStabilizer.mp hg.2.1
    rw [hB.restrict, hA.restrict]
  have hu₀ : u ≠ 0 := fun h ↦ hu (by rw [h, map_zero])
  obtain ⟨v, hv, hp⟩ := hχ.symm.exists_pair u hu₀ (by
    rintro _ ⟨g, hg, rfl⟩
    change φ.symm (φ g) _ = _
    rw [φ.symm_apply_apply]
    exact hg.1)
  have hpow (g : Gal(A/K)) (hg : g ∈ H) : φ g (v ^ n) = v ^ n :=
    (mem_fixedField_iff _ _).mp hp.pow_mem (φ g) ⟨g, hg, rfl⟩
  refine ⟨v, hpow σ hσ, hpow τ hτ, fun h ↦ hu ?_⟩
  have e := (hp.fixed_iff hu₀ hv (g := φ τ) ⟨τ, hτ, rfl⟩).mpr h
  rwa [φ.symm_apply_apply] at e

omit [CharZero K] [IsAlgClosure K A] in
theorem Fixes.mono {m : ℕ} (h : Fixes σ m) (d : n ∣ m) : Fixes σ n := by
  obtain ⟨i, rfl⟩ := d
  exact fun z hz ↦ h z (by rw [pow_mul, hz, one_pow])

/-- A power congruence detected by a nontrivial Kummer character at exponent
`p` forces the same cyclotomic exponent on both sides at exponent `p^(k+1)`. -/
theorem PowerCongruence.both (h : PowerCongruence σ τ a (p ^ (k + 1)))
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hp : p.Prime)
    (hs : Fixes σ p) (hs' : Fixes (φ σ) p)
    (ht : Fixes τ (p ^ (k + 1))) (ht' : Fixes (φ τ) (p ^ (k + 1)))
    {u : A} (hsu : σ (u ^ p) = u ^ p) (htu : τ (u ^ p) = u ^ p) (hu : τ u ≠ u) :
    (∀ z : A, z ^ (p ^ (k + 1)) = 1 → σ z = z ^ a) ∧
      ∀ z : B, z ^ (p ^ (k + 1)) = 1 → φ σ z = z ^ a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have d : p ∣ p ^ (k + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
  obtain ⟨v, hsv, htv, hv⟩ := transfer_moved φ hs (ht.mono d) hs' (ht'.mono d) hsu htu hu
  exact ⟨h.cyclotomic hp ht hsu htu hu, (h.map φ).cyclotomic hp ht' hsv htv hv⟩

end Nyll.NeukirchUchida.Cyclotomic
