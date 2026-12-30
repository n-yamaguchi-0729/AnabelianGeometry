/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedValuationScalarTowers

/-! # Compatible Frobenius and inertia on the retained original algebraic closure -/

public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

/-- The finite extension used for the split models does not change the
original coefficient field of the reconstruction. Transport the completed
coefficient embedding, Frobenius, and all inertia labels through the one
algebraic-closure comparison, shared by both curves. -/
theorem completedCoefficientActions_of_commonAlgebraicClosure
    {k F E K L : Type} [Field k] [Field F] [Field E] [Field K] [Field L]
    [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic k K] [Algebra E L]
    (b : F →+* E) (g : AlgebraicClosure F →+* L)
    (hb : (algebraMap E L).comp b = g.comp (algebraMap F (AlgebraicClosure F)))
    (α : L ≃+* L) (σ : Gal(AlgebraicClosure F/F))
    (hα : α.toRingHom.comp g = g.comp σ.toRingHom)
    {I : Type} [Monoid I] (i : I →* Gal(AlgebraicClosure F/F)) (l : I →* Gal(L/E))
    (hl : ∀ a z, l a (g z) = g (i a z)) :
    let _ : IsAlgClosure F K := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    let e := IsAlgClosure.equiv F K (AlgebraicClosure F)
    let _ : Algebra K L := (g.comp e.toRingHom).toAlgebra
    let q : Gal(AlgebraicClosure F/F) →* Gal(K/k) :=
      (AlgEquiv.restrictScalarsHom k : Gal(K/F) →* Gal(K/k)).comp
        (AlgEquiv.autCongr e.symm).toMonoidHom
    (algebraMap E L).comp b = (algebraMap K L).comp (algebraMap F K) ∧
      α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp (q σ).toRingHom ∧
      ∀ a z, l a (algebraMap K L z) = algebraMap K L ((q.comp i) a z) := by
  intro isAlgClosure e aKL q
  have hComm (τ : Gal(AlgebraicClosure F/F)) (z : K) : e (q τ z) = τ (e z) := by
    change e (e.symm (τ (e z))) = τ (e z)
    exact e.apply_symm_apply _
  refine ⟨hb.trans (RingHom.ext (fun z => (congrArg g (e.commutes z)).symm)), ?_, ?_⟩
  · apply RingHom.ext
    intro z
    change α (g (e z)) = g (e (q σ z))
    exact (RingHom.congr_fun hα (e z)).trans (congrArg g (hComm σ z)).symm
  · intro a z
    change l a (g (e z)) = g (e (q (i a) z))
    exact (hl a (e z)).trans (congrArg g (hComm (i a) z)).symm

end AnabelianGeometry.WeightFiltration
