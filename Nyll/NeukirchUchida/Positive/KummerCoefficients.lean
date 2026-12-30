/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Coefficients
public import Nyll.NeukirchUchida.Positive.Criterion
public import Nyll.NeukirchUchida.Horizontal.Constants
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Kummer coefficients over perfections from aligned algebraic constants -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

variable {Ω A B : Type*} [Field Ω] [IsAlgClosed Ω] [Field A] [Field B]

/-- An algebraically closed subfield contains all roots of unity, even when
the exponent is divisible by the characteristic. -/
def rootsFromConstants (i : Ω →+* A) (n : ℕ) [NeZero n] :
    rootsOfUnity n Ω ≃* rootsOfUnity n A := by
  refine MulEquiv.ofBijective (restrictRootsOfUnity i n) ⟨?_, ?_⟩
  · intro a b h
    apply rootsOfUnity.coe_injective
    exact i.injective (congrArg (fun z : rootsOfUnity n A ↦ z.val.val) h)
  · intro ζ
    let _ : Algebra Ω A := i.toAlgebra
    have hz := (mem_rootsOfUnity' _ _).mp ζ.property
    have h : ζ.val.val ∈ algebraicClosure Ω A :=
      mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (NeZero.pos n) (hz.symm ▸ isAlgebraic_one))
    rw [(algebraicClosure Ω A).eq_bot_of_isAlgClosed_of_isAlgebraic] at h
    obtain ⟨x, hx⟩ := mem_bot.mp h
    have hx' : x ^ n = 1 := (algebraMap Ω A).injective (by rw [map_pow, hx, hz, map_one])
    exact ⟨rootsOfUnity.mkOfPowEq x hx', rootsOfUnity.coe_injective hx⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K A] [Algebra L B]
    [IsAlgClosure K A] [IsAlgClosure L B]
    {i : Ω →+* A} {j : Ω →+* B} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Use the action on constants for the original isomorphism. Restricting
scalars from a perfection leaves the underlying automorphism unchanged. -/
def coefficientsOfAligned (h : Horizontal.Aligned φ i j) : Coefficients (onPerfections φ) where
  roots := by
    intro n _
    exact (rootsFromConstants j n).symm.trans (rootsFromConstants i n)
  equivariant := by
    intro n _ g _ ζ
    obtain ⟨x, rfl⟩ := (rootsFromConstants j n).surjective ζ
    obtain ⟨y, hy, hy'⟩ := h (g.restrictScalars K) x.val.val
    let t := (rootsFromConstants j n).symm
      (restrictRootsOfUnity (onPerfections φ g) n (rootsFromConstants j n x))
    have ht : t.val.val = y := by
      apply j.injective
      exact (congrArg (fun z : rootsOfUnity n B ↦ z.val.val)
        ((rootsFromConstants j n).apply_symm_apply _)).trans hy'
    apply rootsOfUnity.coe_injective
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    change i t.val.val = g (i x.val.val)
    rw [ht]
    exact hy.symm
  coherent := by
    intro m n _ _ d
    apply MulEquiv.ext
    intro ζ
    obtain ⟨x, rfl⟩ := (rootsFromConstants j m).surjective ζ
    have he : incl d (rootsFromConstants j m x) = rootsFromConstants j n (incl d x) :=
      rootsOfUnity.coe_injective rfl
    apply rootsOfUnity.coe_injective
    change (rootsFromConstants i n
      ((rootsFromConstants j n).symm (incl d (rootsFromConstants j m x)))).val.val = _
    rw [he, MulEquiv.symm_apply_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl

end Nyll.NeukirchUchida.Positive
