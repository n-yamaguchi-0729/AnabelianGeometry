/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CanonicalPencilGauss
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CyclicConormalValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCycleTransport

/-! # Reduced Gauss flags in a moving canonical pencil -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open Filter ThetaCycle LSpace

universe u

variable {K F L : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W T D E H X Y Z : Divisor K F}

/-- The member D of the pencil with fixed part T represents a Gauss
section of the reduced regular theta class X. -/
def ReducedGaussMember (W T D X : Divisor K F) : Prop :=
  ReducedStar X ∧ ∃ α : LSpace W, IsGaussSection X α ∧ D + T = divOf α.val + W

omit [IsAlgClosed K] [Algebra.EssFiniteType K F] in
/-- A reduced Gauss flag retains the underlying regular theta class. -/
theorem ReducedGaussMember.reduced (h : ReducedGaussMember W T D X) : ReducedStar X :=
  h.1

/-- Equality of the cyclic products for the members is equivalent to
criticality at the three corresponding theta classes. -/
theorem ReducedGaussMember.cyclicAt_iff (hw : IsCanonicalClass W)
    (hx : ReducedGaussMember W T D X) (hy : ReducedGaussMember W T E Y)
    (hz : ReducedGaussMember W T H Z) {P Q R : Place K F}
    (hp : (H + T) P = 0) (hq : (H + T) Q = 0) (hr : (H + T) R = 0) :
    CyclicAt D E H P Q R ↔ IsCriticalCycle W ![X, Y, Z] ![P, Q, R] := by
  obtain ⟨hX, α, hα, hd⟩ := hx
  obtain ⟨hY, β, hβ, he⟩ := hy
  obtain ⟨hZ, γ, hγ, hh⟩ := hz
  have hn (v : Place K F) (h : (H + T) v = 0) : evalAtPoint W v γ ≠ 0 := by
    rw [Ne, evalAtPoint_zero_iff_pos v hγ.1, ← hh, h]
    exact lt_irrefl _
  exact (isCriticalCycle_iff_cyclicAt hw hX.1 hY.1 hZ.1 hα hβ hγ hd he hh
    (hn P hp) (hn Q hq) (hn R hr)).symm

variable [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (e : Place K F ≃ Place K L)
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)

include he in
/-- The flag passes through principal correspondences without an assumed
map on the space of regular differentials. -/
theorem ReducedGaussMember.domCongr (p : Place K F) (hw : IsCanonicalClass W)
    (h : ReducedGaussMember W T D X) :
    ReducedGaussMember (Finsupp.domCongr e W) (Finsupp.domCongr e T)
      (Finsupp.domCongr e D) (Finsupp.domCongr e X) := by
  obtain ⟨hx, α, ha, hd⟩ := h
  obtain ⟨β, hn, hz⟩ := exists_section_domCongr e he ha.1
  refine ⟨(reducedStar_domCongr_iff e he p X).mpr hx, β,
    IsGaussSection.domCongr e he p hw hx.1 ha hn hz, ?_⟩
  rw [hz, ← map_add, hd]

omit [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [IsCurveOver K L] [Algebra.EssFiniteType K L] in
/-- Avoidance of a fixed observation point passes to the corresponding section. -/
theorem add_apply_zero_domCongr {P : Place K F} (h : (D + T) P = 0) :
    (Finsupp.domCongr e D + Finsupp.domCongr e T) (e P) = 0 := by
  rw [← map_add]
  change (D + T) (e.symm (e P)) = 0
  rw [e.symm_apply_apply, h]

end AlgebraicCurve.Divisor
