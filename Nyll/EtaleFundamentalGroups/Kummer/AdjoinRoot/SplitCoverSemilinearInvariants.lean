/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SplitCoverInvariants
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SplitCoverSemilinearAction
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower

/-! # Invariants of a normalization with a semilinear action and a splitting -/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u v w

private def forgetScalars (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (A ≃ₐ[R] A) →* (A ≃+* A) where
  toFun := AlgEquiv.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Under a splitting of a semilinear algebra, its fixed subalgebra
becomes the equivariant tuples for the actual permutation of the factors. -/
theorem exists_semilinearInvariantsAlgEquiv_of_split
    {R D E : Type u} [CommRing R] [CommRing D] [IsDomain D] [CommRing E]
    [Algebra R D] [Algebra R E] [Algebra D E] [IsScalarTower R D E]
    {G : Type v} [Group G] {I : Type w} [Finite I] (s : E ≃ₐ[D] (I → D))
    (τ : G →* (D ≃ₐ[R] D)) (ρ : G →* (E ≃ₐ[R] E))
    (hρ : ∀ g d, ρ g (algebraMap D E d) = algebraMap D E (τ g d)) :
    let S := ⨅ g : G, AlgHom.equalizer (ρ g).toAlgHom (AlgHom.id R E)
    ∃ action : MulAction G I, letI := action
      ∃ e : S ≃ₐ[R] equivariantFunctionsSubalgebra (I := I) τ,
        ∀ x : S, (e x).val = s x.val := by
  intro S
  let sR := s.restrictScalars R
  let γ := sR.autCongr.toMonoidHom.comp ρ
  have apply_s (g : G) (x : E) : γ g (s x) = s (ρ g x) := by
    change s (ρ g (s.symm (s x))) = _
    rw [s.symm_apply_apply]
  have hγ (g : G) (d : D) (i : I) : γ g (algebraMap D (I → D) d) i = τ g d := by
    rw [← s.commutes, apply_s, hρ, s.commutes]
    rfl
  obtain ⟨action, haction⟩ := exists_mulAction_of_split_semilinear
    ((forgetScalars R D).comp τ) ((forgetScalars R (I → D)).comp γ) hγ
  let : MulAction G I := action
  have apply_moved (g : G) (x : E) (i : I) : s (ρ g x) (g • i) = τ g (s x i) := by
    rw [← apply_s]
    exact haction g (s x) i
  have mem_iff (x : E) : x ∈ S ↔ s x ∈ equivariantFunctionsSubalgebra (I := I) τ := by
    change (x ∈ ⨅ g : G, AlgHom.equalizer (ρ g).toAlgHom (AlgHom.id R E)) ↔
      ∀ g : G, ∀ i : I, s x (g • i) = τ g (s x i)
    rw [Algebra.mem_iInf]
    constructor
    · intro hx g i
      have hfix : ρ g x = x := hx g
      simpa only [hfix] using apply_moved g x i
    · intro hx g
      change ρ g x = x
      apply s.injective
      funext j
      have hj := (apply_moved g x (g⁻¹ • j)).trans (hx g (g⁻¹ • j)).symm
      simpa only [smul_inv_smul] using hj
  refine ⟨action, ?_⟩
  let e : S ≃ₐ[R] equivariantFunctionsSubalgebra (I := I) τ :=
    { toFun := fun x ↦ ⟨s x.val, (mem_iff _).mp x.property⟩
      invFun := fun y ↦ ⟨s.symm y.val, (mem_iff _).mpr
        (by simp only [s.apply_symm_apply, y.property])⟩
      left_inv := fun x ↦ Subtype.ext (s.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (s.apply_symm_apply y.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul s x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add s x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul sR r x.val) }
  exact ⟨e, fun _ ↦ rfl⟩

end EtaleFundamentalGroups.Kummer
