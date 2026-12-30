/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch
public import Nyll.NeukirchUchida.Positive.Rank.IndependentAt
public import Nyll.NeukirchUchida.Horizontal.AlgebraicSpecialization

/-! # Algebraicity of transported specializations at algebraic levels -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField
open scoped Horizontal
open Horizontal (fiberConstants GenericFamily)

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    {U : ι → ValuationSubring A} {u : Ultrafilter ι}
    (F : IntermediateField (ZMod p) L)

/-- Algebraicity of the transported residue of an element of the
closure over the relative constants of the matched divisor. -/
def DivisorMatch.algebraicAt {T : ValuationSubring A} (P : DivisorMatch φ T p d) (x : A) :
    Prop :=
  letI := ((algebraMap (ResidueField P.place) (ResidueField P.W)).comp
    (algebraMap (fiberConstants F P.place) (ResidueField P.place))).toAlgebra
  ∃ hx : x ∈ T, IsAlgebraic (fiberConstants F P.place) (P.e.symm (residue T ⟨x, hx⟩))

variable [Algebra.IsAlgebraic K A]

/-- Only finitely many coefficients of one algebraic relation
must specialize to algebraic constants. Genericity keeps a nonzero
coefficient nonzero. This works for inseparable elements as well. -/
theorem specializes_lifts (P : ∀ i, DivisorMatch φ (U i) p d) (hg : GenericFamily u U)
    (h : ∀ t : K, ∀ᶠ i in u, (P i).specializes F t)
    (x : A) : ∀ᶠ i in u, (P i).algebraicAt F x := by
  let D := fun i ↦ ↥(fiberConstants F (P i).place)
  let R := fun i ↦ ResidueField (P i).W
  let _ : ∀ i, Algebra (D i) (R i) := fun i ↦ ((algebraMap (ResidueField (P i).place)
    (R i)).comp (algebraMap (D i) (ResidueField (P i).place))).toAlgebra
  exact Horizontal.algebraic_specialization (R := R) D (fun i ↦ (P i).e.symm.toRingHom)
    hg h x

end Nyll.NeukirchUchida.Positive
