/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Trace.Trace
public import Mathlib.RingTheory.Etale.Field

public import Nyll.AlgebraicCurves.Differentials.Basic

/-!
# Pullback and trace along an algebra homomorphism
-/

@[expose] public section

noncomputable section
open KaehlerDifferential

namespace AlgebraicCurve.Differential

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- Pullback of differentials along a field map. -/
def pullbackAlong (φ : F →ₐ[K] F') : Ω[F⁄K] →ₗ[K] Ω[F'⁄K] :=
  pullbackDiff φ

theorem pullbackAlong_D (φ : F →ₐ[K] F') (f : F) :
    pullbackAlong φ (D K F f) = D K F' (φ f) :=
  (differentialTransport φ).property.1 f

theorem pullbackAlong_smul (φ : F →ₐ[K] F') (f : F) (ω : Ω[F⁄K]) :
    pullbackAlong φ (f • ω) = φ f • pullbackAlong φ ω :=
  (differentialTransport φ).property.2 f ω

/-- Construct the trace and its evaluation on scalar multiples of pulled-back forms together. -/
def separableTraceData (φ : F →ₐ[K] F') (h : SeparableAlong K φ) :
    {T : Ω[F'⁄K] →ₗ[K] Ω[F⁄K] // ∀ (u : F') (ω : Ω[F⁄K]),
      T (u • pullbackAlong φ ω) =
        (let _ : Algebra F F' := algebraAlong φ;
          Algebra.trace F F' u) • ω} := by
  let := algebraAlong φ
  have := isScalarTower_along φ
  have : Algebra.IsSeparable F F' := h
  exact ⟨(traceDiffOfSeparable K F F').restrictScalars K,
    fun u ω => traceDiffOfSeparable_apply K F F' u ω⟩

open Classical in
/-- Trace of differentials along a field map. -/
def traceAlong (φ : F →ₐ[K] F') : Ω[F'⁄K] →ₗ[K] Ω[F⁄K] :=
  if h : SeparableAlong K φ then (separableTraceData φ h).val else 0

theorem traceAlong_smul_pullbackAlong (φ : F →ₐ[K] F') (h : SeparableAlong K φ) (u : F')
    (ω : Ω[F⁄K]) :
    traceAlong φ (u • pullbackAlong φ ω) =
      (letI := algebraAlong φ; Algebra.trace F F' u) • ω := by
  unfold traceAlong
  split
  · exact (separableTraceData φ h).property u ω
  · contradiction

theorem traceAlong_of_not (φ : F →ₐ[K] F') (h : ¬ SeparableAlong K φ) : traceAlong φ = 0 := by
  unfold traceAlong
  split
  · contradiction
  · rfl

/-- The action of a correspondence on differentials. -/
def correspondence (φ ψ : F →ₐ[K] F') : Ω[F⁄K] →ₗ[K] Ω[F⁄K] :=
  (traceAlong φ).comp (pullbackDiff ψ)

theorem correspondence_apply (φ ψ : F →ₐ[K] F') (ω : Ω[F⁄K]) :
    correspondence φ ψ ω = traceAlong φ (pullbackAlong ψ ω) :=
  rfl

end AlgebraicCurve.Differential

end
