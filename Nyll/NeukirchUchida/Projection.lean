/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Descent along arithmetic projections

For an arithmetic fundamental group the projection to the absolute Galois group is a
continuous surjection. Identifying the geometric kernels is precisely the condition for an
isomorphism of fundamental groups to induce a continuous isomorphism on the base. The
group-theoretic recognition of those kernels is a separate step.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

variable {P Q G H : Type*} [Group P] [Group Q] [Group G] [Group H]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace G] [TopologicalSpace H]
  [CompactSpace P] [T2Space G] [T2Space H]
  (p : P →ₜ* G) (q : Q →ₜ* H) (hp : Function.Surjective p) (hq : Function.Surjective q)
  (φ : P ≃ₜ* Q)

include hp hq in
/-- A continuous isomorphism descends uniquely exactly when it identifies the kernels.
Both projections out of the compact source are quotient maps, giving continuity in
both directions without assuming the existence of a continuous section. -/
theorem existsUnique_projectionEquiv_iff :
    (∃! θ : G ≃ₜ* H, ∀ x, θ (p x) = q (φ x)) ↔ ∀ x, p x = 1 ↔ q (φ x) = 1 := by
  constructor
  · rintro ⟨θ, hθ, -⟩ x
    rw [← hθ, ← θ.injective.eq_iff (a := p x) (b := 1), map_one]
  intro hker
  let f : P →* H := q.toMonoidHom.comp φ.toMulEquiv.toMonoidHom
  have hf : Function.Surjective f := hq.comp φ.surjective
  have hcf : Continuous f := (map_continuous q).comp (map_continuous φ)
  have heq : p.toMonoidHom.ker = f.ker := Subgroup.ext fun x ↦ hker x
  let a := QuotientGroup.liftEquiv p.toMonoidHom.ker (φ := p.toMonoidHom) hp rfl
  let b := QuotientGroup.liftEquiv p.toMonoidHom.ker hf heq
  let e := a.symm.trans b
  have he (x : P) : e (p x) = f x :=
    congrArg b (a.symm_apply_apply (x : P ⧸ p.toMonoidHom.ker))
  have hc : Continuous e := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hp (map_continuous p)).continuous_iff.mpr
    rwa [show e ∘ p = f from funext he]
  have hci : Continuous e.symm := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hf hcf).continuous_iff.mpr
    rw [← show e ∘ p = f from funext he, ← Function.comp_assoc, e.symm_comp_self,
      Function.id_comp]
    exact map_continuous p
  refine ⟨⟨e, hc, hci⟩, he, fun θ hθ ↦ ContinuousMulEquiv.ext fun g ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hp g
  exact (hθ x).trans (he x).symm

variable (hker : ∀ x, p x = 1 ↔ q (φ x) = 1)

/-- The induced isomorphism of the base groups of two arithmetic projections. -/
noncomputable def projectionEquiv : G ≃ₜ* H :=
  ((existsUnique_projectionEquiv_iff p q hp hq φ).mpr hker).choose

/-- The induced isomorphism makes the projection square commute. -/
@[simp]
theorem projectionEquiv_apply (x : P) :
    projectionEquiv p q hp hq φ hker (p x) = q (φ x) :=
  ((existsUnique_projectionEquiv_iff p q hp hq φ).mpr hker).choose_spec.1 x

/-- The inverse is compatible with the projections in the opposite direction. -/
@[simp]
theorem projectionEquiv_symm_apply (y : Q) :
    (projectionEquiv p q hp hq φ hker).symm (q y) = p (φ.symm y) := by
  rw [ContinuousMulEquiv.symm_apply_eq, projectionEquiv_apply, φ.apply_symm_apply]

end Nyll.NeukirchUchida
