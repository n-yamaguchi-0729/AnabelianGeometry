/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectionNormRank
public import Nyll.NeukirchUchida.Positive.FinitePureLevel
import Mathlib.Algebra.Algebra.ZMod

/-! # Finite-rank norm representatives at every finite level -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))
    (c : Coefficients (onPerfections φ)) (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "P" => perfectClosure K A
local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField (onPerfections φ) H

omit [Infinite K] in
/-- Every open level has a finite model containing any given finite list
of elements. The remaining extension is purely inseparable. -/
theorem exists_open_level_model {s : Set (fixedField H.toSubgroup)} (hs : s.Finite) :
    let _ : Algebra K F := Algebra.compHom F (algebraMap K P)
    ∃ M : IntermediateField K F, FiniteDimensional K M ∧ IsPurelyInseparable M F ∧
      s ⊆ (M : Set F) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  have : FiniteDimensional P F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  intro algKF
  have : IsScalarTower K P F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact exists_finite_pure_level K P hs

include ih hK hL in
/-- Any finite model of a finite extension of the perfection can be used
to take norms. The exceptional set is uniform in all prime-to-characteristic
exponents and is valid for every choice of a transcendence basis. -/
theorem finiteRank_level_norm {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
    [Algebra M A] [IsScalarTower K M A]
    [Algebra M F] [IsScalarTower M F A] [IsPurelyInseparable M F]
    {k : Type*} [Field k] [Finite k] [Algebra k M]
    {s : Set M} (hs : IsTranscendenceBasis k (Subtype.val : s → M)) (x : (D)ˣ) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    let : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
    let : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
    ∃ T : Submodule ℤ (Additive (adjoin k s)ˣ), T.FG ∧
      ∀ n hn, ∃ y : T, descendedNorm (adjoin k s) M p hn (c.levelSystem p H x n hn) =
        classOf n y.val.toMul := by
  intro closedA closedB perfA perfB charK charM
  let _ : Algebra (ZMod p) M := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType (ZMod p) M := Algebra.EssFiniteType.comp (ZMod p) K M
  have : Algebra.IsAlgebraic M A := Algebra.IsAlgebraic.tower_top (K := K) M
  have he := lift_trdeg_add_eq (ZMod p) K M
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, hK, Cardinal.lift_natCast] at he
  have hM : Algebra.trdeg (ZMod p) M = ↑(d + 1) := Cardinal.lift_eq_natCast_iff.mp he.symm
  exact finiteRank_of_matched_units φ ih hK hL hM hs (c.levelSystem p H x)
    (c.reduce_levelSystem p H x) (Units.map (algebraMap D B).toMonoidHom x)
    (fun {_} N ↦ N.levelSystem_units c H x)

end Nyll.NeukirchUchida.Positive
