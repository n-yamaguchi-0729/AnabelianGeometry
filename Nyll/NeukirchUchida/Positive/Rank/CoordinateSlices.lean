/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorSlices
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.AlgebraicCoordinate

/-! # Slices preserving a prescribed basis of independent coordinates -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField AlgebraicCurve
open Horizontal (GenericFamily line_slices)

variable {A : Type*} [Field A] {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A]

local notation "C" => algebraicClosure (ZMod p) A

/-- Prescribe a complete basis. The first coordinate specializes
to the given constant, and the same remaining coordinates are
independent at every member of the generic family. -/
theorem basis_slices {t : A} {x : Fin d → A}
    (h : IsTranscendenceBasis C (Fin.cons t x : Fin (d + 1) → A)) :
    ∃ U : C → ValuationSubring A, GenericFamily cofinite U ∧
      ∀ c, U c ≠ ⊤ ∧ IndependentAt p (U c) x ∧ t - (c : A) ∈ (U c).nonunits := by
  let F := adjoin C (Set.range x)
  let z : Fin (d + 1) → A := Fin.cons t x
  change IsTranscendenceBasis C z at h
  have hzx : z ∘ Fin.succ = x := funext fun i ↦ Fin.cons_succ ..
  have hi := h.1.comp Fin.succ (Fin.succ_injective d)
  rw [hzx] at hi
  have ht : Transcendental F t := by
    have hh := h.1.transcendental_adjoin (i := 0) (s := Set.range Fin.succ)
      (by rintro ⟨i, he⟩; exact Fin.succ_ne_zero i he)
    rw [← Set.range_comp, hzx] at hh
    exact transcendental_adjoin_iff.mpr hh
  have : Algebra.IsAlgebraic F⟮t⟯ A := by
    change Algebra.IsAlgebraic ((adjoin (adjoin C (Set.range x)) {t}).restrictScalars C) A
    have ha := h.isAlgebraic_field
    dsimp only [z] at ha
    rw [Fin.range_cons] at ha
    rw [adjoin_adjoin_left, Set.union_singleton]
    exact ha
  obtain ⟨a, h₁, h₂, he⟩ := algebraic_parameter ht
  obtain ⟨V, hg, hv⟩ := line_slices F A
  let f := algebraMap C F
  let y : Fin d → F := fun j ↦ ⟨x j, subset_adjoin _ _ (Set.mem_range_self j)⟩
  let _ : Algebra (ZMod p) F := (f.comp (algebraMap (ZMod p) C)).toAlgebra
  let g : F →ₐ[ZMod p] A :=
    { toRingHom := algebraMap F A, commutes' := DFunLike.congr_fun
        (RingHom.ext_zmod ((algebraMap F A).comp (algebraMap (ZMod p) F)) _) }
  have hy' : AlgebraicIndependent (ZMod p) y :=
    AlgebraicIndependent.of_comp g (hi.restrictScalars (algebraMap (ZMod p) C).injective)
  refine ⟨V ∘ f, fun b ↦ f.injective.tendsto_cofinite.eventually (hg b), fun c ↦ ?_⟩
  obtain ⟨hn, hm, hx⟩ := hv (f c)
  rw [he] at hx
  exact ⟨hn, independentAt_of_field p _ hm hy', hx⟩

variable {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra K A] [Algebra.IsAlgebraic K A]

/-- A finite transcendence basis survives passage to the algebraic
closure and extension of constants to the algebraic closure. -/
theorem lifted_basis (hd : Algebra.trdeg (ZMod p) K = d) {x : Fin d → K}
    (h : IsTranscendenceBasis (ZMod p) x) :
    IsTranscendenceBasis C (algebraMap K A ∘ x) := by
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have ha := lift_trdeg_add_eq (ZMod p) K A
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, hd, Cardinal.lift_natCast] at ha
  have hA : Algebra.trdeg (ZMod p) A = d := Cardinal.lift_eq_natCast_iff.mp ha.symm
  have hC : Algebra.trdeg C A = d := by
    rw [← hA, ← trdeg_add_eq (ZMod p) C, trdeg_eq_zero (R := ZMod p), zero_add]
  have hi : AlgebraicIndependent (ZMod p) (algebraMap K A ∘ x) :=
    h.1.map' (f := IsScalarTower.toAlgHom (ZMod p) K A) (algebraMap K A).injective
  apply (hi.extendScalars C).isTranscendenceBasis_of_lift_trdeg_le_of_finite
  simp only [hC, Cardinal.mk_fin, Cardinal.lift_natCast, le_refl]

end Nyll.NeukirchUchida.Positive
