/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverBoundaryComparison
public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspBoundaryEquivalence
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear

/-! # Realization of the cusp diagram on the points of the normalization -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AnabelianGeometry.CuspidalInertia

/-- The covering orbit chart realizes both the actual field action on
the boundary and the actual compactification map on geometric points. -/
theorem exists_coverCuspBoundary_realization
    {κ F L : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field L]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (M : CurveModel κ F) (N : CurveModel κ L)
    (d : N.C ⟶ M.C) {W : Scheme} (j : W ⟶ N.C) [IsOpenImmersion j]
    (hpoints : ∀ v : Place κ L, (M.pointEquivPlace.symm (v.restrict F)).val =
      (N.pointEquivPlace.symm v).val ≫ d)
    {Γ E T S B : Type*} [Group Γ] [Group E] [MulAction E T]
    (q : E →* Γ) (H : Subgroup E) (hH : Function.Surjective (q.comp H.subtype))
    (t : S → T) (hrep : ∀ x : T, ∃ (s : S) (g : q.ker), x = g • t s)
    (b : MulAction.orbitRel.Quotient q.ker T ≃ B) (s₀ : S → B)
    (hb : ∀ s, b (Quotient.mk (MulAction.orbitRel q.ker T) (t s)) = s₀ s)
    (label : B → Place κ F) (hσ : Γ → SemilinearAut κ L → Prop)
    (c : MulAction.orbitRel.Quotient (H.subgroupOf q.ker) T ≃ N.openBoundaryPlaces j)
    (hp : ∀ (s : S) (a : q.ker),
      (c (Quotient.mk (MulAction.orbitRel (H.subgroupOf q.ker) T) (a • t s))).val.restrict F =
        label (s₀ s)) :
    let : MulAction H T := MulAction.compHom T H.subtype
    let r := q.comp H.subtype
    let O := MulAction.orbitRel.Quotient r.ker T
    let : MulAction Γ O := cuspOrbitGaloisAction r hH
    let e := coverCuspKernelOrbitEquiv q H (T := T)
    (∀ σ, ∃ a : SemilinearAut κ L, hσ σ a ∧
      ∀ x : O, (c (e (σ • x))).val = a • (c (e x)).val) →
    ∃ (u : O ≃ N.openBoundaryPlaces j) (p : N.openBoundaryPlaces j → B),
      let : MulAction Γ (N.openBoundaryPlaces j) := cuspBoundaryTransportAction u
      u = e.trans c ∧
      (∀ σ, ∃ a : SemilinearAut κ L, hσ σ a ∧
        ∀ x : N.openBoundaryPlaces j, (σ • x).val = a • x.val) ∧
      (∀ x, (M.pointEquivPlace.symm (label (p x))).val =
        (N.pointEquivPlace.symm x.val).val ≫ d) ∧
      ∀ x : T, p (u (Quotient.mk (MulAction.orbitRel r.ker T) x)) =
        b (Quotient.mk (MulAction.orbitRel q.ker T) x) := by
  intro Hact r O Gact e ha
  obtain ⟨p, hrestrict, hproj⟩ := exists_coverCuspBoundaryProjection q H t hrep
    b s₀ hb label (fun x : N.openBoundaryPlaces j => x.val.restrict F) c hp
  let u := e.trans c
  refine ⟨u, p, rfl, ?_, ?_, hproj⟩
  · intro σ
    obtain ⟨g, hg, h⟩ := ha σ
    refine ⟨g, hg, fun x => ?_⟩
    have h₀ := h (u.symm x)
    change (u (σ • u.symm x)).val = g • (u (u.symm x)).val at h₀
    rwa [u.apply_symm_apply] at h₀
  · intro x
    exact (congrArg (fun v => (M.pointEquivPlace.symm v).val) (hrestrict x)).trans
      (hpoints x.val)

end AnabelianGeometry.CuspidalInertia
