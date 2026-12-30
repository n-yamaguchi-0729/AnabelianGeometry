/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerCoefficients
public import Nyll.NeukirchUchida.Positive.Alignment
public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence

/-! # Compatible Kummer equivalences over finitely generated fields of positive characteristic -/

public section

universe u

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "P" => perfectClosure K A
local notation "ψ" => onPerfections φ

include k l in
/-- The common characteristic and the alignment of constants supply compatible
coefficients. The coefficient fields need not be given as subfields of each other. -/
theorem nonempty_coefficients : Nonempty (Coefficients ψ) := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  let _ : Algebra (ZMod p) A := ZMod.algebra _ _
  let _ : Algebra (ZMod p) B := ZMod.algebra _ _
  let Ω := AlgebraicClosure (ZMod p)
  let i := (IsAlgClosed.lift : Ω →ₐ[ZMod p] A).toRingHom
  let j := (IsAlgClosed.lift : Ω →ₐ[ZMod p] B).toRingHom
  exact ⟨coefficientsOfAligned (align_constants k l (ZMod p) i j φ)⟩

include k l in
/-- One multiplicative identification for all finite levels over the perfections
and all positive exponents, including multiples of the characteristic. Its graph
is the radical relation, and it respects both restriction and exponent reduction. -/
theorem exists_kummer_equivalences :
    ∃ (c : Coefficients ψ)
        (e : ∀ (H : OpenSubgroup Gal(A/P)) (n : ℕ), [NeZero n] →
          Classes n (imageFixedField ψ H) ≃* Classes n (fixedField H.toSubgroup)),
      (∀ H n [NeZero n] (x : (imageFixedField ψ H)ˣ) (y : (fixedField H.toSubgroup)ˣ),
        e H n (classOf n x) = classOf n y ↔
          Rel ψ H (c.roots n) (x : imageFixedField ψ H) (y : fixedField H.toSubgroup)) ∧
      (∀ H m n [NeZero m] [NeZero n] (d : m ∣ n) (x : Classes n (imageFixedField ψ H)),
        reduce d (e H n x) = e H m (reduce d x)) ∧
      ∀ (H J : OpenSubgroup Gal(A/P)) (h : J ≤ H) (n : ℕ) [NeZero n]
        (x : Classes n (imageFixedField ψ H)),
        extend n (fixedField_le (show J.toSubgroup ≤ H.toSubgroup from h)) (e H n x) =
          e J n (extend n (fixedField_le
            (Subgroup.map_mono (show J.toSubgroup ≤ H.toSubgroup from h))) x) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  obtain ⟨c⟩ := nonempty_coefficients k l φ
  refine ⟨c, c.transport, ?_, ?_, ?_⟩
  · intro H n _ x y
    exact ((c.equivariant n).mono (le_top : H ≤ ⊤)).equiv_apply_iff x y
  · intro H m n _ _ d x
    simpa only [extend_refl] using c.restrict_reduce d (le_refl H) x
  · intro H J h n _ x
    exact ((c.equivariant n).mono (le_top : H ≤ ⊤)).extend_equiv h x

end Nyll.NeukirchUchida.Positive
