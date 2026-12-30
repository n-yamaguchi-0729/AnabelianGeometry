/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Trace.Defs

/-! # Trace of Kähler differentials -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable (K F F' : Type*) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F']

open TensorProduct KaehlerDifferential

/-- Contract a pure tensor by applying field trace to its scalar. -/
def traceContraction : F' ⊗[F] Ω[F⁄K] →ₗ[F] Ω[F⁄K] :=
  TensorProduct.lift ((LinearMap.lsmul F Ω[F⁄K]).comp (Algebra.trace F F'))

omit [Algebra K F'] [IsScalarTower K F F'] in
theorem traceContraction_tmul (y : F') (ω : Ω[F⁄K]) :
    traceContraction K F F' (y ⊗ₜ[F] ω) = Algebra.trace F F' y • ω := by
  rw [traceContraction, TensorProduct.lift.tmul]; rfl

/-- Compatibility of a differential trace with scalar trace on simple tensors. -/
def IsTraceDiff (t : Ω[F'⁄K] →ₗ[F] Ω[F⁄K]) : Prop :=
  ∀ y : F', ∀ ω : Ω[F⁄K], t (y • KaehlerDifferential.map K K F F' ω) =
    traceContraction K F F' (y ⊗ₜ[F] ω)

open Classical in
/-- A choice of differential trace when one exists, and zero otherwise. -/
def traceDiff : Ω[F'⁄K] →ₗ[F] Ω[F⁄K] :=
  if h : Nonempty {T // IsTraceDiff K F F' T} then (Classical.choice h).val else 0

/-- The differential trace for a separable extension. -/
def traceDiffOfSeparable [Algebra.IsSeparable F F'] : Ω[F'⁄K] →ₗ[F] Ω[F⁄K] :=
  have : Algebra.FormallyEtale F F' := Algebra.FormallyEtale.of_isSeparable F F'
  (traceContraction K F F').comp
    ((tensorKaehlerEquivOfFormallyEtale K F F').symm.toLinearMap.restrictScalars F)

private theorem traceOnTensor [Algebra.IsSeparable F F']
    [Algebra.FormallyEtale F F'] (z : F' ⊗[F] Ω[F⁄K]) :
    traceDiffOfSeparable K F F' (tensorKaehlerEquivOfFormallyEtale K F F' z) =
      traceContraction K F F' z := by
  let E := tensorKaehlerEquivOfFormallyEtale K F F'
  change traceContraction K F F' (E.symm (E z)) = _
  rw [E.symm_apply_apply]

theorem traceDiffOfSeparable_apply [Algebra.IsSeparable F F'] (y : F') (ω : Ω[F⁄K]) :
    traceDiffOfSeparable K F F' (y • KaehlerDifferential.map K K F F' ω) =
      Algebra.trace F F' y • ω := by
  have : Algebra.FormallyEtale F F' := Algebra.FormallyEtale.of_isSeparable F F'
  simpa only [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul,
    traceContraction_tmul] using traceOnTensor K F F' (y ⊗ₜ[F] ω)

theorem isTraceDiff_traceDiff [Algebra.IsSeparable F F'] :
    IsTraceDiff K F F' (traceDiff K F F') := by
  have witness : Nonempty {T // IsTraceDiff K F F' T} := by
    refine ⟨⟨traceDiffOfSeparable K F F', fun y ω => ?_⟩⟩
    rw [traceDiffOfSeparable_apply, traceContraction_tmul]
  unfold traceDiff
  rw [dite_eq_left witness]
  exact (Classical.choice witness).property

theorem traceDiff_apply [Algebra.IsSeparable F F'] (y : F') (ω : Ω[F⁄K]) :
    traceDiff K F F' (y • KaehlerDifferential.map K K F F' ω) = Algebra.trace F F' y • ω := by
  exact (isTraceDiff_traceDiff K F F' y ω).trans (traceContraction_tmul K F F' y ω)

/-- To prove an additive property of differentials after a separable extension,
it suffices to check scalar multiples of forms from the base. -/
theorem induction_smul_map [Algebra.IsSeparable F F'] {motive : Ω[F'⁄K] → Prop}
    (η : Ω[F'⁄K]) (pure : ∀ (a : F') (ω : Ω[F⁄K]),
      motive (a • KaehlerDifferential.map K K F F' ω))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive η := by
  have : Algebra.FormallyEtale F F' := Algebra.FormallyEtale.of_isSeparable F F'
  exact IsTensorProduct.inductionOn (isBaseChange_of_formallyEtale K F F')
    (motive := motive) η pure add

theorem traceDiffOfSeparable_eq_traceDiff [Algebra.IsSeparable F F'] :
    traceDiffOfSeparable K F F' = traceDiff K F F' := by
  apply LinearMap.ext
  intro η
  induction η using induction_smul_map K F F' with
  | pure a ω => rw [traceDiffOfSeparable_apply, traceDiff_apply]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

end AlgebraicCurve
