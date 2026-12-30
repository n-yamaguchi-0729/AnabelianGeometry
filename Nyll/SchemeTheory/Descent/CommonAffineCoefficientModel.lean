/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.FgSubalgebraHomPullback

/-! # Common coefficient descent of affine charts -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- A finite family of affine generic charts spreads to one common
coefficient subalgebra containing the prescribed coefficients. -/
theorem exists_fg_subalgebra_common_affine_pullback
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {I : Type u} [Finite I] {W : I → Scheme.{u}} (f : ∀ i, W i ⟶ Spec (.of R))
    [∀ i, QuasiCompact (f i)] [∀ i, QuasiSeparated (f i)]
    [∀ i, IsAffine (pullback (f i) (Spec.algebraMap R K))]
    (s : Finset K) :
    ∃ T : Subalgebra R K, T.FG ∧ (↑s : Set K) ⊆ T ∧
      ∀ i, IsAffine (pullback (f i) (Spec.algebraMap R T)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  choose T hFG _ hAffine using
    fun i => exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback (f i) (∅ : Finset K)
  have hSup (J : Finset I) : (J.sup T).FG := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (Subalgebra.fg_bot : (⊥ : Subalgebra R K).FG)
    | insert j J hj ih => rw [Finset.sup_insert]; exact (hFG j).sup ih
  let C := (Finset.univ.sup T) ⊔ Algebra.adjoin R (↑s : Set K)
  refine ⟨C, (hSup Finset.univ).sup (Subalgebra.fg_adjoin_finset s), fun _ h =>
    (show Algebra.adjoin R (↑s : Set K) ≤ C from le_sup_right) (Algebra.subset_adjoin h), ?_⟩
  intro i
  let S : Subalgebra R K →o Subalgebra R K := OrderHom.id
  have hle : T i ≤ C := (Finset.le_sup (f := T) (Finset.mem_univ i)).trans le_sup_left
  let : IsAffine (pullback (f i) (SubalgebraStages.specHom S (T i))) := hAffine i
  exact IsAffine.of_isPullback (SubalgebraStages.isPullback_trans S (f i) hle)

end AlgebraicGeometry
