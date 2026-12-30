module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.NormalizedCyclicCoverCoefficientChart

/-! # The geometric root coordinate aligned to the original arithmetic cover -/

@[expose] public section

noncomputable section

open AlgebraicCurve
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Polynomial.algebra

/-- The literal power square makes the original geometric cover coordinate
an algebra chart over the unchanged constant field. -/
def cyclicCoverAlgebraChart
    {k F L : Type} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    (n : ℕ+) (c : RatFunc k ≃ₐ[k] F) (C : RatFunc k ≃+* L)
    (hC : ∀ z, C.symm (algebraMap F L (c z)) = ratFuncPowerHom k n n.pos z) :
    RatFunc k ≃ₐ[k] L :=
  AlgEquiv.ofCommutes (e := C) (fun a => by
    apply C.symm.injective
    rw [C.symm_apply_apply, IsScalarTower.algebraMap_apply k F L, ← c.commutes,
      hC, (ratFuncPowerHom k n n.pos).commutes])

/-- Align a geometric cover chart to the actual arithmetic covering-field map.
This same chart retains both the original power inclusion and the native deck
scaling on its root, so the chart can be used at every extending place. -/
theorem exists_alignedCyclicCoverLabelChart
    {k κ F L A : Type} [Field k] [Field κ] [IsAlgClosed κ] [CharZero κ] [Algebra k κ]
    [Field F] [Field L] [Field A] [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    (n : ℕ+) (c : RatFunc κ ≃ₐ[κ] F) (C : RatFunc κ ≃ₐ[κ] L)
    (C₀ : RatFunc k ≃+* A) (f : A →+* L)
    (hC : ∀ z, C.symm (algebraMap F L (c z)) = ratFuncPowerHom κ n n.pos z)
    (hsquare : let φ := C.symm.toRingHom.comp (f.comp C₀.toRingHom)
      φ.comp (ratFuncPowerHom k n n.pos).toRingHom =
        (ratFuncPowerHom κ n n.pos).toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ))) :
    ∃ C' : RatFunc κ ≃ₐ[κ] L,
      C'.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) = f.comp C₀.toRingHom ∧
      (∀ z, C'.symm (algebraMap F L (c z)) = ratFuncPowerHom κ n n.pos z) ∧
      ∀ (δ : Gal(L/F)) (ζ : rootsOfUnity (n : ℕ) κ),
        δ (C RatFunc.X) = algebraMap κ L (ζ.val : κ) * C RatFunc.X →
        δ (C' RatFunc.X) = algebraMap κ L (ζ.val : κ) * C' RatFunc.X := by
  let φ := C.symm.toRingHom.comp (f.comp C₀.toRingHom)
  have hSquare' : φ.comp (ratFuncPowerHom k n n.pos).toRingHom =
      (ratFuncPowerHom κ n n.pos).toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) := hsquare
  obtain ⟨ζ₀, d, hX, hpower, hd⟩ :=
    exists_normalizedCyclicCover_coefficientChart n φ hSquare'
  let C' := d.trans C
  refine ⟨C', ?_, ?_, ?_⟩
  · apply RingHom.ext
    intro z
    apply C.symm.injective
    change C.symm (C (d (algebraMap (RatFunc k) (RatFunc κ) z))) = φ z
    rw [C.symm_apply_apply]
    exact (DFunLike.congr_fun hd z).symm
  · intro z
    change d.symm (C.symm (algebraMap F L (c z))) = _
    rw [hC]
    exact (congrArg d.symm (hpower z).symm).trans (d.symm_apply_apply _)
  · intro δ ζ hδ
    have hX' : C' RatFunc.X = algebraMap κ L (ζ₀.val : κ) * C RatFunc.X := by
      change C (d RatFunc.X) = _
      rw [hX, map_mul, C.commutes]
    rw [hX', map_mul, show δ (algebraMap κ L (ζ₀.val : κ)) =
      algebraMap κ L (ζ₀.val : κ) from (δ.restrictScalars κ).commutes _, hδ, mul_left_comm]

/-- A common pointed lift supplies the alignment from the actual two
power charts and the original commuting coefficient embeddings. -/
theorem exists_alignedCyclicCoverLabelChart_of_point
    {k κ F L A B Ω : Type} [Field k] [Field κ] [IsAlgClosed κ] [CharZero κ] [Algebra k κ]
    [Field F] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L] [Algebra B A]
    (n : ℕ+) (c : RatFunc κ ≃ₐ[κ] F) (C : RatFunc κ ≃ₐ[κ] L)
    (c₀ : RatFunc k ≃+* B) (C₀ : RatFunc k ≃+* A) (f : A →+* L)
    (hC : ∀ z, C.symm (algebraMap F L (c z)) = ratFuncPowerHom κ n n.pos z)
    (hC₀ : ∀ z, C₀.symm (algebraMap B A (c₀ z)) = ratFuncPowerHom k n n.pos z)
    (i₀ : B →+* Ω) (i : F →+* Ω) (j₀ : A →+* Ω) (j : L →+* Ω)
    (h₀ : j₀.comp (algebraMap B A) = i₀) (h : j.comp (algebraMap F L) = i)
    (hbase : (i.comp c.toRingHom).comp (algebraMap (RatFunc k) (RatFunc κ)) =
      i₀.comp c₀.toRingHom) (hcover : j.comp f = j₀) :
    ∃ C' : RatFunc κ ≃ₐ[κ] L,
      C'.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) = f.comp C₀.toRingHom ∧
      (∀ z, C'.symm (algebraMap F L (c z)) = ratFuncPowerHom κ n n.pos z) ∧
      ∀ (δ : Gal(L/F)) (ζ : rootsOfUnity (n : ℕ) κ),
        δ (C RatFunc.X) = algebraMap κ L (ζ.val : κ) * C RatFunc.X →
        δ (C' RatFunc.X) = algebraMap κ L (ζ.val : κ) * C' RatFunc.X := by
  have hPower₀ (z : RatFunc k) : j₀ (C₀ (ratFuncPowerHom k n n.pos z)) = i₀ (c₀ z) := by
    have hz : C₀ (ratFuncPowerHom k n n.pos z) = algebraMap B A (c₀ z) :=
      (C₀.symm_apply_eq.mp (hC₀ z)).symm
    exact (congrArg j₀ hz).trans (DFunLike.congr_fun h₀ (c₀ z))
  have hPower (z : RatFunc κ) : j (C (ratFuncPowerHom κ n n.pos z)) = i (c z) := by
    have hz : C (ratFuncPowerHom κ n n.pos z) = algebraMap F L (c z) :=
      (C.symm_apply_eq.mp (hC z)).symm
    exact (congrArg j hz).trans (DFunLike.congr_fun h (c z))
  have hSquare := normalizedCyclicCover_coefficientChart_square n
    (i₀.comp c₀.toRingHom) (i.comp c.toRingHom) C₀ C.toRingEquiv j₀ j f
    hbase hcover hPower₀ hPower
  exact exists_alignedCyclicCoverLabelChart n c C C₀ f hC hSquare

end AnabelianGeometry.KummerTheory
