/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch

/-! # Symmetry and the diagonal divisor match -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]

/-- View the same local identification in the opposite direction. -/
def DivisorMatch.symm (P : DivisorMatch φ U p d)
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1)) : DivisorMatch φ.symm P.W p d where
  W := U
  left := P.right
  right := P.left
  degree := hd
  decomp g := by rw [P.decomp, φ.apply_symm_apply]
  inertia g := by rw [P.inertia, φ.apply_symm_apply]
  e := P.e.symm
  action s t h x := by
    apply P.e.injective
    rw [P.e.apply_symm_apply, P.action t s (by rw [h, φ.apply_symm_apply]),
      P.e.apply_symm_apply]

/-- The diagonal match allows single-field residue bounds to be
applied without any transport of the coordinates. -/
def DivisorMatch.refl (hu : IsDivisorial (ZMod p) (U.comap (algebraMap K A)))
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1)) :
    DivisorMatch (ContinuousMulEquiv.refl Gal(A/K)) U p d where
  W := U
  left := hu
  right := hu
  degree := hd
  decomp _ := Iff.rfl
  inertia _ := Iff.rfl
  e := RingEquiv.refl _
  action s t h x := by
    have e : t = s := Subtype.ext h
    subst t
    rfl

end Nyll.NeukirchUchida.Positive
