/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitModels
public import Nyll.NeukirchUchida.MatchedConjugation

/-! # Recovery of units with their finite Galois action -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open GaloisLevel

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}
    [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem over_sep (E : IntermediateField K A) : IsSepClosure E A :=
  ⟨IsSepClosure.sep_closed K, ⟨fun x ↦
    IsSeparable.tower_top E (Algebra.IsSeparable.isSeparable K x)⟩⟩

/-- For every matched pair, the upper filtration alone determines an
equivariant isomorphism of filtered unit groups. -/
theorem FiniteUpper.matched_units (h : FiniteUpper φ) (m : Matches φ D C) :
    ∃ θ : 𝒪[D]ˣ ≃* 𝒪[C]ˣ,
      (∀ (n : ℕ) (x : 𝒪[D]ˣ), x ∈ principalUnits D n ↔ θ x ∈ principalUnits C n) ∧
      ∀ (g : Gal(D/K)) (x y : 𝒪[D]ˣ), ((y : 𝒪[D]) : D) = g x →
        ((θ y : 𝒪[C]) : C) = m.equiv g (θ x) := by
  have := over_sep D.toIntermediateField
  have := over_sep C.toIntermediateField
  have ho : FiniteUpper m.openEquiv := h.over m.openEquiv m.openEquiv_apply
  obtain ⟨θ, hθ, ht⟩ := ho.exists_units
  refine ⟨θ, hθ, fun g x y hy ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective A) g
  have hr := ht _ _ _ _ _ _ (m.openEquiv_conjugation s⁻¹) x y
  change ((y : 𝒪[D]) : D) = (AlgEquiv.restrictNormalHom D s⁻¹)⁻¹ x →
    ((θ y : 𝒪[C]) : C) = (AlgEquiv.restrictNormalHom C (φ s⁻¹))⁻¹ (θ x) at hr
  rw [map_inv, inv_inv, map_inv, map_inv, inv_inv] at hr
  rw [m.equiv_restrict]
  exact hr hy

end Nyll.NeukirchUchida.Local
