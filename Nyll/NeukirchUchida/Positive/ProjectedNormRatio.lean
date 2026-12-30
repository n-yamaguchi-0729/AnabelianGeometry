/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.NormalizedValues
public import Nyll.NeukirchUchida.Positive.OrbitSupport
public import Nyll.NeukirchUchida.Positive.Rank.PowerRatio

/-! # Integral representatives of normalized norm factors on one Frobenius orbit -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing GaloisCohomology

universe u v w z

variable {K L B Ω : Type*} {A : Type w} [Field K] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra K A] [Algebra L B] {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [IsAlgClosed Ω] [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {I : Type u} [Fintype I] (a : Ω →+* A) (b : Ω →+* B)

open scoped Classical in
/-- Conjugates whose coefficient action can be adjusted to the same representative. -/
def orbitPart (U : ValuationSubring A) (g : I → RingAut A)
    (P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d) (e : Ω ≃+* Ω) : Finset I :=
  Finset.univ.filter fun i ↦ SameFrobeniusOrbit p ((P i).weight a b) e

open scoped Classical in
theorem mem_orbitPart {U : ValuationSubring A} {g : I → RingAut A}
    {P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d} {e : Ω ≃+* Ω} {i : I} :
    i ∈ orbitPart a b U g P e ↔ SameFrobeniusOrbit p ((P i).weight a b) e :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

variable [Algebra (ZMod p) A] [CharP A p] [IsAlgClosed A]
    [IsAlgClosure (ZMod p) Ω] {T : Type z} [AddCommGroup T] [Module.Finite ℤ T]

local notation "C" => algebraicClosure (ZMod p) A

/-- One element of the initial lattice gives the projected product at
every subsequent place. The finite support is chosen before the place,
the conjugates and the exponent of the Frobenius adjustment. -/
theorem exists_normalized_orbit_support (t : ℕ → T) (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    ∃ S : Set (Ω ≃+* Ω), S.Finite ∧ ∀ e : Ω ≃+* Ω,
      ∃ (D : ℕ) (q : T), D ≠ 0 ∧ (q ≠ 0 → ∃ s ∈ S, SameFrobeniusOrbit p s e) ∧
      ∀ {R : Type v} [Field R] [Algebra (ZMod p) R] [Algebra.EssFiniteType (ZMod p) R]
        (U : ValuationSubring A) [Algebra R (ResidueField U)]
        (g : I → RingAut A) (P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d)
        (x : Bˣ) (hx : ∀ i, x ∈ (P i).W.unitGroup)
        (v : T →ₗ[ℤ] Additive Rˣ),
        (∀ n : ℕ, p.Coprime n → ∀ r : I → ℕ,
          (∀ i y, y ^ n = 1 → (P i).weight a b y = y ^ r i) →
          ∃ z ∈ perfectClosure R (ResidueField U),
            (∏ i, conjugateResidue U (g i) (P i)
              ((P i).W.unitGroupMulEquiv ⟨x, hx i⟩ : (P i).W) ^ r i) /
              algebraMap R (ResidueField U) ((v (t n)).toMul : R) = z ^ n) →
        ∃ c : C, (∏ i ∈ orbitPart a b U g P e,
          normalizedValue U (g i) (P i) a b e x) ^ D =
            algebraMap R (ResidueField U) ((v q).toMul : R) * constantReduction (ZMod p) U c := by
  obtain ⟨S, hS, he⟩ := exists_orbit_support.{v,w,u} Ω p t
  refine ⟨S, hS, fun e ↦ ?_⟩
  obtain ⟨D, q, hD, hq, ht⟩ := he e
  refine ⟨D, q, hD, hq, ?_⟩
  intro R _ _ _ U _ g P x hx v h
  have : CharP (ResidueField U) p := residue_charP _
  have := perfectField_residue p U
  let _ : Algebra (ZMod p) (ResidueField U) := ZMod.algebra _ _
  let ρ (i : I) := (P i).weight a b
  let y (i : I) := Units.map (conjugateResidue U (g i) (P i)).toMonoidHom
    ((P i).W.unitGroupMulEquiv ⟨x, hx i⟩)
  obtain ⟨m, r, hr, hz⟩ := simultaneous_adjustments p e (ResidueField U) ρ
  have hp := ht v y ρ m r hr h
  refine normalize_product_ratio U (orbitPart a b U g P e) (fun i ↦ (y i : ResidueField U))
    (fun i ↦ normalizedValue U (g i) (P i) a b e x) r m D ?_ ?_ hp
  · intro i _
    rw [normalizedValue_unit U (g i) (P i) a b e x (hx i)]
    exact hz i (y i)
  exact (map_ne_zero (algebraMap R (ResidueField U))).mpr (v q).toMul.ne_zero

end Nyll.NeukirchUchida.Positive
