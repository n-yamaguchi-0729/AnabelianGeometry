/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianComparisonModulus

/-! # One comparison modulus for the actual geometric open-curve isomorphisms -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A comparison modulus for the finite set of isomorphisms of the two actual
schemes over the coefficient field. The resulting test applies to any
comparison of the geometric fibres of an isomorphism. -/
theorem exists_curveIso_abelianComparisonModulus
    {K Ω Λ : Type} [Field K] [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    {U V : Scheme} [ConnectedSpace V] (f : U ⟶ Spec (.of K)) (g : V ⟶ Spec (.of K))
    [Finite {I : U ≅ V // I.hom ≫ g = f}]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (A : TopologicalAbelianization (Aut (fiber x)) → TopologicalAbelianization (Aut (fiber y)))
    (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧
      ∀ (I : U ≅ V) (_hI : I.hom ≫ g = f) (t : fiber (x ≫ I.hom) ≅ fiber y),
        let q := QuotientGroup.mk'
          (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) n).range
        (∀ a, q (geometricAbelianMap x y I.hom t a) = q (A a)) →
          ∀ a, geometricAbelianMap x y I.hom t a = A a := by
  let : TotallyDisconnectedSpace (TopologicalAbelianization (Aut (fiber y))) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator (Aut (fiber y))) (Subgroup.isClosed_closedCommutator _)
  let maps : {I : U ≅ V // I.hom ≫ g = f} →
      TopologicalAbelianization (Aut (fiber x)) →ₜ*
        TopologicalAbelianization (Aut (fiber y)) := fun I =>
    geometricAbelianMap x y I.val.hom (nonempty_fiber_iso (x ≫ I.val.hom) y).some
  obtain ⟨n, hn, hmn, htest⟩ := exists_abelianComparisonModulus
    (fun I a => maps I a) A m hm
  refine ⟨n, hn, hmn, ?_⟩
  intro I hI t q h
  let J : {I : U ≅ V // I.hom ≫ g = f} := ⟨I, hI⟩
  have ht : geometricAbelianMap x y I.hom t = maps J := by
    apply TopologicalAbelianization.hom_ext
    intro a
    exact abelianization_mk_conjAut_eq (nonempty_fiber_iso (x ≫ I.hom) y).some t
      (fundamentalGroupHom I.hom x a)
  have hmod : ∀ a, q (maps J a) = q (A a) := by simpa only [ht] using h
  have hfull : (fun a => maps J a) = A := htest J hmod
  intro a
  rw [ht]
  exact congrFun hfull a

end AnabelianGeometry.ArithmeticIsomorphisms
