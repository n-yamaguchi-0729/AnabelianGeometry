/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.OpenBoundarySemilinear

/-! # Fixed places and their actual semilinear rational points -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace AlgebraicCurve.CurveModel

universe u v

/-- A place is fixed by the curve's semilinear action exactly when its actual
rational point satisfies the corresponding coefficient square. -/
theorem pointEquivPlace_symm_semilinear_fixed_iff
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (θ : M.C ≅ M.C) (σ : K ≃+* K) (g : SemilinearAut K F)
    (hbase : θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    (hpoint : ∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
      y.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val →
        M.pointEquivPlace y = g • M.pointEquivPlace x)
    (p : Place K F) :
    let x := M.pointEquivPlace.symm p
    x.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val ↔ g • p = p := by
  intro x
  have hx : M.pointEquivPlace x = p := M.pointEquivPlace.apply_symm_apply p
  constructor
  · intro h
    exact (congrArg (fun t => g • t) hx).symm.trans ((hpoint x x h).symm.trans hx)
  · intro hp
    let e := Scheme.Spec.mapIso σ.toCommRingCatIso.op
    have hbase' : θ.inv ≫ M.toBase = M.toBase ≫ e.inv := by
      apply (cancel_mono e.hom).mp
      calc
        (θ.inv ≫ M.toBase) ≫ e.hom = θ.inv ≫ (M.toBase ≫ e.hom) :=
          Category.assoc _ _ _
        _ = θ.inv ≫ (θ.hom ≫ M.toBase) := congrArg (fun t => θ.inv ≫ t) hbase.symm
        _ = M.toBase := θ.inv_hom_id_assoc _
        _ = (M.toBase ≫ e.inv) ≫ e.hom := by
          rw [Category.assoc, e.inv_hom_id]
          exact (Category.comp_id M.toBase).symm
    let y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase :=
      ⟨e.hom ≫ x.val ≫ θ.inv, by
        calc
          (e.hom ≫ x.val ≫ θ.inv) ≫ M.toBase =
              e.hom ≫ x.val ≫ M.toBase ≫ e.inv := by simp only [Category.assoc, hbase']
          _ = e.hom ≫ e.inv := by
            rw [← Category.assoc x.val M.toBase e.inv, x.property, Category.id_comp]
          _ = 𝟙 _ := e.hom_inv_id⟩
    have hy : y.val ≫ θ.hom = e.hom ≫ x.val := by
      change (e.hom ≫ x.val ≫ θ.inv) ≫ θ.hom = _
      simp only [Category.assoc, θ.inv_hom_id, Category.comp_id]
    have hyx : y = x := M.pointEquivPlace.injective
      ((hpoint x y hy).trans ((congrArg (fun t => g • t) hx).trans (hp.trans hx.symm)))
    exact (congrArg (fun z : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase =>
      z.val ≫ θ.hom) hyx).symm.trans hy

end AlgebraicCurve.CurveModel
