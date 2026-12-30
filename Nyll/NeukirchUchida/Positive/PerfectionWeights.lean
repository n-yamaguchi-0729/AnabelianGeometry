/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.WeightedNorm
public import Nyll.NeukirchUchida.Positive.MatchedUnitSystems

/-! # Weighted specialization after descent from the perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open Horizontal (integralRoot)
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} (c : Coefficients (onPerfections φ))
    (R : Type*) {E : Type*} [Field R] [Field E]
    [Algebra R K] [Algebra R E] [Algebra E A]
    {I : Type*} [Fintype I] (U : ValuationSubring A) (g : I → RingAut A)
    (σ : I → K →ₐ[R] E) (hσ : ∀ i y, algebraMap E A (σ i y) = g i (algebraMap K A y))
    (hprod : ∀ y : K, algebraMap R E (Algebra.norm R y) = ∏ i, σ i y)
    (P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d)

local notation "V" => U.comap (algebraMap E A)
local notation "T" i:max => U.comap (RingEquiv.toRingHom (g i))
local notation "F" => perfectClosure K A
local notation "D" => perfectClosure L B
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap D B))

include hσ hprod in
/-- A system of Kummer classes on the perfection, descended to the original
field and normed to the rational subfield, can be evaluated directly at
every matched divisor where the opposite element is a unit. -/
theorem perfection_weighted_norm
    {n : ℕ} [NeZero n] (hn : p.Coprime n)
    (r : I → ℕ) (hr : ∀ i ζ, (P i).e (residue (P i).W (integralRoot (P i).W ζ)) ^ r i =
      residue (T i) (integralRoot (T i) (c.roots n ζ)))
    (x : (D)ˣ) (hx : ∀ i, ι x ∈ (P i).W.unitGroup) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    let : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
    ∀ w : Rˣ, descendedNorm R K p hn (c.baseSystem p x n hn) = classOf n w →
      ∀ b : U, (b : A) = algebraMap E A (algebraMap R E w) → IsUnit b →
        ∃ z : ResidueField U,
          z ∈ perfectClosure (ResidueField V) (ResidueField U) ∧
          z ^ n = (∏ i, conjugateResidue U (g i) (P i)
            ((P i).W.unitGroupMulEquiv ⟨ι x, hx i⟩ : (P i).W) ^ r i) / residue U b := by
  intro closedA closedB perfA perfB charK
  let q := (pureEquiv K F p hn).symm (c.baseSystem p x n hn)
  have hq (i : I) : q ∈ unitClasses ((T i).comap (algebraMap K A)) n := by
    have h := (P i).baseSystem_units c x (hx i) n hn
    have h' := (pureEquiv_mem_unitClasses_iff K F p hn ((T i).comap (algebraMap F A)) q).mp
      (by unfold q; rw [MulEquiv.apply_symm_apply]; exact h)
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at h'
    exact h'
  intro w hw b hb hu
  refine weighted_norm R U g σ hσ hprod P (H := ⊤) (fun _ ↦ trivial)
    r hr hq (ι x) hx ?_ (w := w) hw hb hu
  intro y hy
  unfold q at hy
  rw [MulEquiv.symm_apply_eq, pureEquiv_classOf] at hy
  exact ((c.equivariant n).baseEquiv_apply_iff x _).mp hy

end Nyll.NeukirchUchida.Positive
