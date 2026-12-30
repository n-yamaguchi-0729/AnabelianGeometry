/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.WeightedNorm
public import Nyll.NeukirchUchida.Positive.MatchedUnitSystems

/-! # Weighted specialization at an open level using a finite model -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing KummerMap
open Horizontal (integralRoot)
open scoped Horizontal

variable {K A M : Type*} [Field K] [Field A] [Field M]
    [Algebra K A] [IsAlgClosure K A] [Algebra K M] [Algebra M A] [IsScalarTower K M A]
    (H : OpenSubgroup Gal(A/perfectClosure K A))
    [Algebra M (fixedField H.toSubgroup)] [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)]

local notation "F" => fixedField H.toSubgroup

/-- Passing from the open fixed field to a purely inseparable model does
not enlarge its absolute Galois subgroup. -/
theorem restrict_mem_of_model (s : Gal(A/M)) :
    (perfectionGalois K A).symm (s.restrictScalars K) ∈ H := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  have he : (F).fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  refine he.le ((mem_fixingSubgroup_iff _ _).mpr ?_)
  intro x hx
  let q := ringExpChar M
  have : ExpChar A q := expChar_of_injective_algebraMap (algebraMap M A).injective q
  obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem M q (⟨x, hx⟩ : F)
  have hy' : algebraMap M A y = x ^ q ^ m := by
    rw [IsScalarTower.algebraMap_apply M F A, hy, map_pow]
    rfl
  change s x = x
  apply iterateFrobenius_inj A q m
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hy', s.commutes]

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
local notation "T" i:max => U.comap (RingEquiv.toRingHom (g i))
local notation "D" => imageFixedField (onPerfections φ) H
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap D B))

include hσ hprod in
/-- After descent to a finite model of an open level, each weighted
specialization is a power-class formula over the same common extension.
The weights can be taken from `exists_residue_weights` independently of
the level and the model. -/
theorem level_weighted_norm
    {n : ℕ} [NeZero n] (hn : p.Coprime n)
    (r : I → ℕ) (hr : ∀ i ζ, (P i).e (residue (P i).W (integralRoot (P i).W ζ)) ^ r i =
      residue (T i) (integralRoot (T i) (c.roots n ζ)))
    (x : (D)ˣ) (hx : ∀ i, ι x ∈ (P i).W.unitGroup) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    let : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
    let : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
    ∀ w : Rˣ, descendedNorm R M p hn (c.levelSystem p H x n hn) = classOf n w →
      ∀ b : U, (b : A) = algebraMap E A (algebraMap R E w) → IsUnit b →
        ∃ z : ResidueField U,
          z ∈ perfectClosure (ResidueField V) (ResidueField U) ∧
          z ^ n = (∏ i, conjugateResidue U (g i) (P i)
            ((P i).W.unitGroupMulEquiv ⟨ι x, hx i⟩ : (P i).W) ^ r i) / residue U b := by
  intro closedA closedB perfA perfB charK charM
  have : IsAlgClosure M A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) M⟩
  let q := (pureEquiv M F p hn).symm (c.levelSystem p H x n hn)
  have hq (i : I) : q ∈ unitClasses ((T i).comap (algebraMap M A)) n := by
    have h := (P i).levelSystem_units c H x (hx i) n hn
    have h' := (pureEquiv_mem_unitClasses_iff M F p hn ((T i).comap (algebraMap F A)) q).mp
      (by unfold q; rw [MulEquiv.apply_symm_apply]; exact h)
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at h'
    exact h'
  intro w hw b hb hu
  refine weighted_norm R U g σ hσ hprod P (restrict_mem_of_model H)
    r hr hq (ι x) hx ?_ (w := w) hw hb hu
  intro y hy
  unfold q at hy
  rw [MulEquiv.symm_apply_eq, pureEquiv_classOf] at hy
  rw [IsScalarTower.algebraMap_apply M F A]
  exact (((c.equivariant n).mono (le_top : H ≤ ⊤)).equiv_apply_iff x _).mp hy

end Nyll.NeukirchUchida.Positive
