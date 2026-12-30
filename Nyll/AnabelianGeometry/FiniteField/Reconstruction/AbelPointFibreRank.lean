/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointFibreBijection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointFibreLifts
public import Nyll.SchemeTheory.Morphisms.PointFibreDegree

/-! # Detecting ramification by counting points in a finite fibre -/

public section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.PointFibre

open Scheme.TwoAffineOpenCover

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {K : Type u} [Field K]
  [IsAlgClosed K] (s : X ⟶ Spec (.of K)) (t : Y ⟶ Spec (.of K))
  (f : X ⟶ Y)

/-- For a dominant proper morphism of smooth integral varieties, equality with the
generic degree is equivalent to triviality of every vertical tangent vector. -/
theorem card_eq_degree_iff [Smooth s] [Smooth t] [IsProper f] (hf : f ≫ t = s)
    (hd : DenseRange f) (y : SchemeHomOver (𝟙 _) t)
    [Nonempty (Points s f y)] [Finite (Points s f y)] :
    let := (f.denseFieldMap hd).toAlgebra
    Nat.card (Points s f y) ≤ Module.finrank Y.functionField X.functionField ∧
      (Nat.card (Points s f y) = Module.finrank Y.functionField X.functionField ↔
        ∀ x : Points s f y, ∀ v : TangentPoints s x.val.val K,
          v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f) →
          v.val = SquareZero.toBase K K ≫ x.val.val) := by
  intro alg
  obtain ⟨U, hy, hu, hv, hfin⟩ := exists_finite_chart s f hf y
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := (chart_nonempty s f y hy).to_subtype
  have hy' : ⊤ ≤ y.val ⁻¹ᵁ U := by
    intro z _
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hy
  let := algebraOfHom t U
  let := algebraOfHom s (f ⁻¹ᵁ U)
  let := (f.app U).hom.toAlgebra
  let q := affineMarkedSectionEvaluation t y.val y.property U hy'
  let Z := Algebra.FiniteFibre.Points Γ(X, f ⁻¹ᵁ U) q K
  let e : Points s f y ≃ Z :=
    Equiv.ofBijective _ (chart_bijective s f y hu hv hy' hf)
  have : Finite Z := Finite.of_surjective e e.surjective
  obtain ⟨hle, he⟩ := chart_count s f hf hd hu hv hfin q
  rw [Nat.card_congr e]
  refine ⟨hle, he.trans ?_⟩
  refine (Equiv.forall_congr_right e (q := fun z =>
    Subsingleton (Algebra.FiniteFibre.Lifts z))).symm.trans ?_
  exact
    (forall_congr' (lifts_subsingleton_iff s f y hu hv hy'))

end AlgebraicGeometry.PointFibre
