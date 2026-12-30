/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionNeighborhoods

/-!
# Transport of arithmetic sections and their neighborhoods

A marked topological group isomorphism transports actual continuous sections
and all their covering neighborhoods. The arithmetic projection and the open
arithmetic domain remain the original ones. Applied to `firstEquivOfMarked`,
this transports sections of the full first quotient using the Sigma mixed
quotient, without discarding any prime in the first abelian layer.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w

variable {P : Type u} {Q : Type v} {Γ : Type w} [Group P] [Group Q] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {π' : Q →ₜ* Γ} {G : OpenSubgroup Γ}

/-- Sections are determined by their original continuous homomorphisms. -/
@[ext] theorem ext {s t : ArithmeticSection π G} (h : s.hom = t.hom) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- Transport by a topological group isomorphism over the arithmetic projection. -/
def transport (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (s : ArithmeticSection π G) : ArithmeticSection π' G where
  hom := (ContinuousMonoidHom.ofClass e).comp s.hom
  over g := (he (s.hom g)).trans (s.over g)

/-- The transported section is the original section followed by the given isomorphism. -/
@[simp] theorem transport_apply (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (s : ArithmeticSection π G) (g : G) : (transport e he s).hom g = e (s.hom g) := rfl

/-- Marked isomorphisms give a bijection of sections over each original open domain. -/
def transportEquiv (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) :
    ArithmeticSection π G ≃ ArithmeticSection π' G where
  toFun := transport e he
  invFun := transport e.symm (fun x => (he (e.symm x)).symm.trans
    (congrArg π' (e.apply_symm_apply x)))
  left_inv s := by
    apply ext
    apply ContinuousMonoidHom.ext
    intro g
    exact e.symm_apply_apply (s.hom g)
  right_inv s := by
    apply ext
    apply ContinuousMonoidHom.ext
    intro g
    exact e.apply_symm_apply (s.hom g)

/-- The original open neighborhood transported by the given marked isomorphism. -/
def transportNeighborhood (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (s : ArithmeticSection π G) (H : s.Neighborhood) : (transport e he s).Neighborhood :=
  ⟨H.val.comap e.symm.toMonoidHom e.symm.continuous, by
    rintro y ⟨g, rfl⟩
    change e.symm (e (s.hom g)) ∈ H.val
    rw [e.symm_apply_apply]
    exact H.property ⟨g, rfl⟩⟩

/-- Membership in a transported neighborhood is computed using the original isomorphism. -/
@[simp] theorem mem_transportNeighborhood (e : P ≃ₜ* Q)
    (he : ∀ x, π' (e x) = π x) (s : ArithmeticSection π G)
    (H : s.Neighborhood) (x : P) :
    e x ∈ (transportNeighborhood e he s H).val ↔ x ∈ H.val := by
  change e.symm (e x) ∈ H.val ↔ x ∈ H.val
  rw [e.symm_apply_apply]

/-- Every target neighborhood is the transport of an original one. -/
theorem transportNeighborhood_surjective (e : P ≃ₜ* Q)
    (he : ∀ x, π' (e x) = π x) (s : ArithmeticSection π G) :
    Function.Surjective (transportNeighborhood e he s) := by
  intro H
  let K : s.Neighborhood := ⟨H.val.comap e.toMonoidHom e.continuous, by
    rintro x ⟨g, rfl⟩
    exact H.property ⟨g, rfl⟩⟩
  refine ⟨K, Subtype.ext ?_⟩
  apply SetLike.ext
  intro x
  change e (e.symm x) ∈ H.val ↔ x ∈ H.val
  rw [e.apply_symm_apply]

/-- The neighborhood transport preserves and reflects the original inclusion order. -/
theorem transportNeighborhood_le_iff (e : P ≃ₜ* Q)
    (he : ∀ x, π' (e x) = π x) (s : ArithmeticSection π G)
    (H K : s.Neighborhood) :
    transportNeighborhood e he s H ≤ transportNeighborhood e he s K ↔ H ≤ K := by
  constructor
  · intro h x hx
    exact (mem_transportNeighborhood e he s K x).mp
      (h ((mem_transportNeighborhood e he s H x).mpr hx))
  · intro h x hx
    exact h hx

end AnabelianGeometry.FiniteField.ArithmeticSection
