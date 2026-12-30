/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.LevelNormRank

/-! # A uniform norm family with finitely many unit tests -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

/-- To keep a finitely generated multiplicative subgroup inside the
units of a valuation ring, it suffices to test a finite list of elements. -/
theorem exists_finite_unit_test {R : Type*} [Field R]
    {T : Submodule ℤ (Additive Rˣ)} (hT : T.FG) :
    ∃ s : Set Rˣ, s.Finite ∧ ∀ V : ValuationSubring R, s ⊆ V.unitGroup →
      ∀ t : T, t.val.toMul ∈ V.unitGroup := by
  obtain ⟨s, hs⟩ := hT
  refine ⟨Additive.toMul '' (s : Set _), s.finite_toSet.image _, fun V h t ↦ ?_⟩
  have hle : T ≤ V.unitGroup.toAddSubgroup.toIntSubmodule := by
    rw [← hs]
    exact Submodule.span_le.mpr fun y hy ↦ h ⟨y, hy, rfl⟩
  exact hle t.property

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))
    (c : Coefficients (onPerfections φ)) (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField (onPerfections φ) H

include ih hK hL in
/-- Representatives for every prime-to-characteristic exponent are chosen
before the place. A common finite set ensures all representatives can be
reduced at any subsequent specialization. -/
theorem exists_level_norm_family {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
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
    ∃ T : Submodule ℤ (Additive (adjoin k s)ˣ), Module.Finite ℤ T ∧
      ∃ (a : ℕ → T) (t : Set (adjoin k s)ˣ), t.Finite ∧
        (∀ n hn, descendedNorm (adjoin k s) M p hn (c.levelSystem p H x n hn) =
          classOf n (a n).val.toMul) ∧
        ∀ V : ValuationSubring (adjoin k s), t ⊆ V.unitGroup →
          ∀ y : T, y.val.toMul ∈ V.unitGroup := by
  intro closedA closedB perfA perfB charK charM
  obtain ⟨T, hT, ha⟩ := finiteRank_level_norm φ ih hK hL c H hs x
  obtain ⟨t, ht, h⟩ := exists_finite_unit_test hT
  choose! a he using ha
  exact ⟨T, Module.Finite.iff_fg.mpr hT, a, t, ht, he, h⟩

end Nyll.NeukirchUchida.Positive
