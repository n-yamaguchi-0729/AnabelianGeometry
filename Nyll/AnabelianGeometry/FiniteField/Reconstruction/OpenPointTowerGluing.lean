/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel
public import Nyll.ProCGroups.GroupTheory.EquivalenceOfSurjectiveFamilies

/-! # Gluing compatible rational-point maps of the original opens -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [Algebra.IsAlgebraic k κ]
  {X₁ X₂ : Scheme.{u}} (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [LocallyOfFinitePresentation c₁] [LocallyOfFinitePresentation c₂]
  (B : IntermediateField k κ) [FiniteDimensional k B]

local notation "T[" E "]" => Over.mk (Spec.algebraMap k E)
local notation "O₁" => Over.mk c₁
local notation "O₂" => Over.mk c₂

/-- Compatible bijections on a cofinal family of finite coefficient
extensions determine the unique geometric-point bijection. -/
theorem existsUnique_openPointEquiv_of_compatibleStages
    (e : ∀ (E : IntermediateField k κ), FiniteDimensional k E → B ≤ E →
      (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂))
    (he : ∀ (E F : IntermediateField k κ) (hE : FiniteDimensional k E)
      (hF : FiniteDimensional k F) (hBE : B ≤ E) (hEF : E ≤ F) (P : T[E] ⟶ O₁),
      e F hF (hBE.trans hEF) (intermediateFieldPointInclusion hEF ≫ P) =
        intermediateFieldPointInclusion hEF ≫ e E hE hBE P) :
    ∃! u : (T[κ] ⟶ O₁) ≃ (T[κ] ⟶ O₂),
      ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E)
        (P : T[E] ⟶ O₁), u (intermediateFieldPointMap E ≫ P) =
          intermediateFieldPointMap E ≫ e E hE hBE P := by
  let I := {E : IntermediateField k κ // FiniteDimensional k E ∧ B ≤ E}
  let A (E : I) := T[E.val] ⟶ O₁
  let f (E : I) (P : A E) : T[κ] ⟶ O₁ := intermediateFieldPointMap E.val ≫ P
  let g (E : I) (P : A E) : T[κ] ⟶ O₂ :=
    intermediateFieldPointMap E.val ≫ e E.val E.property.1 E.property.2 P
  let fl (a : Σ i, A i) := f a.1 a.2
  let gl (a : Σ i, A i) := g a.1 a.2
  have hf : Function.Surjective fl := by
    intro P
    obtain ⟨E, hE, hBE, P', _, hP', _⟩ := exists_finiteIntermediateField_point_pair_above c₁ B P P
    exact ⟨⟨⟨E, hE, hBE⟩, P'⟩, hP'⟩
  have hg : Function.Surjective gl := by
    intro Q
    obtain ⟨E, hE, hBE, Q', _, hQ', _⟩ := exists_finiteIntermediateField_point_pair_above c₂ B Q Q
    let v := e E hE hBE
    exact ⟨⟨⟨E, hE, hBE⟩, v.symm Q'⟩,
      (congrArg (intermediateFieldPointMap E ≫ ·) (v.apply_symm_apply Q')).trans hQ'⟩
  have hmove (E F : I) (hEF : E.val ≤ F.val) (P : A E) :
      f F (intermediateFieldPointInclusion hEF ≫ P) = f E P ∧
      g F (intermediateFieldPointInclusion hEF ≫ P) = g E P := by
    refine ⟨intermediateFieldPointMap_comp_inclusion_assoc hEF P, ?_⟩
    change intermediateFieldPointMap F.val ≫
      e F.val F.property.1 F.property.2 (intermediateFieldPointInclusion hEF ≫ P) = _
    rw [he E.val F.val E.property.1 F.property.1 E.property.2 hEF P]
    exact intermediateFieldPointMap_comp_inclusion_assoc hEF _
  have hrel (x y : Σ i, A i) : fl x = fl y ↔ gl x = gl y := by
    obtain ⟨E, P⟩ := x
    obtain ⟨F, Q⟩ := y
    let M : I := ⟨E.val ⊔ F.val,
      @IntermediateField.finiteDimensional_sup k κ _ _ _ E.val F.val
        E.property.1 F.property.1, E.property.2.trans le_sup_left⟩
    change f E P = f F Q ↔ g E P = g F Q
    rw [← (hmove E M le_sup_left P).1, ← (hmove F M le_sup_right Q).1,
      ← (hmove E M le_sup_left P).2, ← (hmove F M le_sup_right Q).2]
    have hfM : Function.Injective (f M) := intermediateFieldPointMap_comp_injective M.val
    have hgM : Function.Injective (g M) :=
      (intermediateFieldPointMap_comp_injective M.val).comp
        (e M.val M.property.1 M.property.2).injective
    exact ⟨fun h => congrArg (g M) (hfM h), fun h => congrArg (f M) (hgM h)⟩
  obtain ⟨u, hu, huniq⟩ := Equiv.existsUnique_of_surjective_fiber_iff fl gl hf hg hrel
  exact ⟨u, fun E hE hBE P => hu ⟨⟨E, hE, hBE⟩, P⟩,
    fun u' hu' => huniq u' (fun a => hu' a.1.val a.1.property.1 a.1.property.2 a.2)⟩

end EtaleFundamentalGroups.Tame
