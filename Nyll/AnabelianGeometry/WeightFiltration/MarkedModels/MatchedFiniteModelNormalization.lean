module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GenusZeroFiniteModelCoordinateChange

/-!
# Simultaneous normalization of a matched finite boundary

The same three matched labels become zero, infinity, and one. The original
boundary equivalence commutes pointwise with the actual coordinate changes.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

/-- Any three distinct labels can be chosen from the original model. -/
theorem nonempty_genusZeroFiniteRationalModel_orderedTriple
    (k E : Type) [Field k] [Field E] [Algebra k E]
    {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens)
    (M : GenusZeroFiniteRationalModel k E c U) : Nonempty (Fin 3 ↪ M.labels) := by
  classical
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_fin, Fintype.card_coe] using M.card_ge_three

/-- Normalize both actual finite models at a matched triple, preserving the
original label correspondence and the actual proper coordinate changes. -/
theorem exists_genusZeroFiniteRationalModel_matchedNormalization
    (k E : Type) [Field k] [Field E] [Algebra k E] [Infinite E]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens)
    (M : GenusZeroFiniteRationalModel k E c U) (N : GenusZeroFiniteRationalModel k E d V)
    (σ : M.labels ≃ N.labels)
    (x y z : M.labels) (hxy : x ≠ y) (hzy : z ≠ y) (hzx : z ≠ x) :
    ∃ (M' : GenusZeroFiniteRationalModel k E c U) (N' : GenusZeroFiniteRationalModel k E d V)
      (r : M.labels ≃ M'.labels) (s : N.labels ≃ N'.labels) (σ' : M'.labels ≃ N'.labels)
      (F G : (E × E) ≃ₗ[E] (E × E)),
      M'.properIso = M.properIso ≪≫ pairLinearCoordinateIso F ∧
      N'.properIso = N.properIso ≪≫ pairLinearCoordinateIso G ∧
      (∀ j : M.labels, projectiveLinearEquiv F j.val = (r j).val) ∧
      (∀ j : N.labels, projectiveLinearEquiv G j.val = (s j).val) ∧
      (∀ j : M.labels, σ' (r j) = s (σ j)) ∧
      (r x).val = affinePoint 0 ∧ (r y).val = infinityPoint ∧ (r z).val = affinePoint 1 ∧
      (σ' (r x)).val = affinePoint 0 ∧ (σ' (r y)).val = infinityPoint ∧
      (σ' (r z)).val = affinePoint 1 := by
  obtain ⟨hx, hy, hz, F, hF, M', hM', hMF⟩ :=
    exists_genusZeroFiniteRationalModel_normalized k E c U M x y z hxy hzy hzx
  obtain ⟨hx', hy', hz', G, hG, N', hN', hNG⟩ :=
    exists_genusZeroFiniteRationalModel_normalized k E d V N (σ x) (σ y) (σ z)
      (σ.injective.ne hxy) (σ.injective.ne hzy) (σ.injective.ne hzx)
  let r : M.labels ≃ M'.labels := (Finset.equivMap _ M.labels).trans (Finset.equivOfEq hM'.symm)
  let s : N.labels ≃ N'.labels := (Finset.equivMap _ N.labels).trans (Finset.equivOfEq hN'.symm)
  let σ' := r.symm.trans (σ.trans s)
  have hσ (j : M.labels) : σ' (r j) = s (σ j) := by
    simp only [σ', Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨M', N', r, s, σ', F, G, hMF, hNG, hF, hG, hσ, hx, hy, hz,
    (congrArg Subtype.val (hσ x)).trans hx',
    (congrArg Subtype.val (hσ y)).trans hy',
    (congrArg Subtype.val (hσ z)).trans hz'⟩

end AnabelianGeometry.WeightFiltration
