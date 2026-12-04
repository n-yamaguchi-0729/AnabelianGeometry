/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverOrbitNaturality

/-! # The projection of the normalized covering boundary -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

/-- The projection from the orbits of the geometric covering subgroup
to the orbits of the original geometric fundamental group. -/
def coverCuspOrbitProjection
    {E Γ T : Type*} [Group E] [Group Γ] [MulAction E T] (q : E →* Γ) (H : Subgroup E) :
    (let : MulAction H T := MulAction.compHom T H.subtype
     MulAction.orbitRel.Quotient (q.comp H.subtype).ker T) →
      MulAction.orbitRel.Quotient q.ker T := by
  let : MulAction H T := MulAction.compHom T H.subtype
  apply Quotient.map' id
  intro a b hab
  obtain ⟨v, hv⟩ := MulAction.orbitRel_apply.mp hab
  exact MulAction.orbitRel_apply.mpr ⟨⟨(v : H).val, v.property⟩, hv⟩

/-- The projection on the orbit descriptions computes the original
restriction of each covering place to its base place. The fibre charts
need only give this equality on the original geometric representatives. -/
theorem exists_coverCuspBoundaryProjection
    {E Γ T S B C P : Type*} [Group E] [Group Γ] [MulAction E T]
    (q : E →* Γ) (H : Subgroup E) (t : S → T)
    (hrep : ∀ x : T, ∃ (s : S) (g : q.ker), x = g • t s)
    (b : MulAction.orbitRel.Quotient q.ker T ≃ B) (s₀ : S → B)
    (hb : ∀ s, b (Quotient.mk (MulAction.orbitRel q.ker T) (t s)) = s₀ s)
    (label : B → P) (restrict : C → P) :
    let : MulAction H T := MulAction.compHom T H.subtype
    let O₀ := MulAction.orbitRel.Quotient (H.subgroupOf q.ker) T
    let e := coverCuspKernelOrbitEquiv q H (T := T)
    ∀ c : O₀ ≃ C,
      (∀ (s : S) (g : q.ker),
        restrict (c (Quotient.mk (MulAction.orbitRel (H.subgroupOf q.ker) T) (g • t s))) =
          label (s₀ s)) →
      ∃ p : C → B,
        (∀ x, label (p x) = restrict x) ∧
        ∀ x : T, p ((e.trans c) (Quotient.mk (MulAction.orbitRel (q.comp H.subtype).ker T) x)) =
          b (Quotient.mk (MulAction.orbitRel q.ker T) x) := by
  intro hAct O₀ e c hc
  let d := e.trans c
  let p (x : C) := b (coverCuspOrbitProjection q H (d.symm x))
  have hp (x : T) : p (d (Quotient.mk (MulAction.orbitRel (q.comp H.subtype).ker T) x)) =
      b (Quotient.mk (MulAction.orbitRel q.ker T) x) :=
    congrArg (fun z => b (coverCuspOrbitProjection q H z)) (d.symm_apply_apply _)
  refine ⟨p, ?_, hp⟩
  intro x
  obtain ⟨z, rfl⟩ := d.surjective x
  refine Quotient.inductionOn z ?_
  intro y
  obtain ⟨s, g, rfl⟩ := hrep y
  have hq : Quotient.mk (MulAction.orbitRel q.ker T) (g • t s) =
      Quotient.mk (MulAction.orbitRel q.ker T) (t s) :=
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
  have ht : d (Quotient.mk (MulAction.orbitRel (q.comp H.subtype).ker T) (g • t s)) =
      c (Quotient.mk (MulAction.orbitRel (H.subgroupOf q.ker) T) (g • t s)) :=
    congrArg c (coverCuspKernelOrbitEquiv_mk q H (g • t s))
  exact (congrArg label ((hp _).trans ((congrArg b hq).trans (hb s)))).trans
    ((hc s g).symm.trans (congrArg restrict ht.symm))

/-- Geometric connectedness makes every Galois label lift to the
stabilizer of the chosen arithmetic point. -/
theorem surjective_stabilizer_projection_of_geometric_transitivity
    {E Δ Γ T : Type*} [Group E] [Group Δ] [Group Γ] [MulAction E T]
    (q : E →* Γ) (hq : Function.Surjective q)
    (g : Δ →* E) (hg : ∀ u, q (g u) = 1)
    (htrans : ∀ x y : T, ∃ u : Δ, g u • x = y) (w : T) :
    Function.Surjective (q.comp (MulAction.stabilizer E w).subtype) := by
  intro σ
  obtain ⟨a, ha⟩ := hq σ
  obtain ⟨u, hu⟩ := htrans (a • w) w
  have h : g u * a ∈ MulAction.stabilizer E w :=
    MulAction.mem_stabilizer_iff.mpr ((mul_smul (g u) a w).trans hu)
  refine ⟨⟨g u * a, h⟩, ?_⟩
  change q (g u * a) = σ
  rw [map_mul, hg, one_mul, ha]

end AnabelianGeometry.CuspidalInertia
