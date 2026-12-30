/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.WeightedCoordinate
public import Nyll.NeukirchUchida.Positive.WeightedProduct

/-! # Evaluating a norm at matched divisors with different coefficient actions -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open Horizontal (integralRoot)
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Specialization at a matched divisor, followed by the change of coordinates
that realizes this factor of the norm in the common residue field. -/
noncomputable def conjugateResidue (U : ValuationSubring A) (g : RingAut A)
    (P : DivisorMatch φ (U.comap g.toRingHom) p d) : P.W →+* ResidueField U :=
  (ResidueField.map (U.comapHom g.toRingHom)).comp (P.e.toRingHom.comp (residue P.W))

variable [IsAlgClosure K A] [IsAlgClosure L B]
    (R : Type*) {M E : Type*} [Field R] [Field M] [Field E]
    [Algebra K M] [Algebra M A] [IsScalarTower K M A] [IsAlgClosure M A]
    [Algebra R M] [Algebra R E] [Algebra E A]
    {I : Type*} [Fintype I] (U : ValuationSubring A) (g : I → RingAut A)
    (σ : I → M →ₐ[R] E) (hσ : ∀ i y, algebraMap E A (σ i y) = g i (algebraMap M A y))
    (hprod : ∀ y : M, algebraMap R E (Algebra.norm R y) = ∏ i, σ i y)
    (P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d)
    {H : OpenSubgroup Gal(A/perfectClosure K A)}

local notation "V" => U.comap (algebraMap E A)
local notation "T" i:max => U.comap (RingEquiv.toRingHom (g i))

include hσ hprod in
/-- The product of all weighted conjugate residues agrees with the specialized
norm class modulo powers in the perfected residue field of the common extension.
No unramifiedness or separability is required at the chosen place. -/
theorem weighted_norm
    (hM : ∀ s : Gal(A/M), (perfectionGalois K A).symm (s.restrictScalars K) ∈ H)
    {n : ℕ} [NeZero n] {χ : rootsOfUnity n B ≃* rootsOfUnity n A}
    (r : I → ℕ) (hr : ∀ i ζ, (P i).e (residue (P i).W (integralRoot (P i).W ζ)) ^ r i =
      residue (T i) (integralRoot (T i) (χ ζ)))
    {q : Classes n M} (hq : ∀ i, q ∈ unitClasses ((T i).comap (algebraMap M A)) n)
    (x : Bˣ) (hx : ∀ i, x ∈ (P i).W.unitGroup)
    (h : ∀ y : Mˣ, q = classOf n y → Rel (onPerfections φ) H χ x (algebraMap M A y))
    {w : Rˣ} (hw : Horizontal.classNorm R n q = classOf n w)
    {b : U} (hb : (b : A) = algebraMap E A (algebraMap R E w)) (hu : IsUnit b) :
    ∃ z : ResidueField U,
      z ∈ perfectClosure (ResidueField V) (ResidueField U) ∧
      z ^ n = (∏ i, conjugateResidue U (g i) (P i)
        ((P i).W.unitGroupMulEquiv ⟨x, hx i⟩ : (P i).W) ^ r i) / residue U b := by
  refine weighted_residue_product R (fun i ↦ (σ i).toRingHom) hprod U _ ?_ hw hb hu
  intro i
  exact weighted_coordinate U (g i) (σ i).toRingHom (hσ i) (P i) hM (hr i) (hq i)
    ((P i).W.unitGroupMulEquiv ⟨x, hx i⟩ : (P i).W) h

end Nyll.NeukirchUchida.Positive
