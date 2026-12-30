/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.InverseLimitHom
public import Mathlib.CategoryTheory.Filtered.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleOverLimit

/-!
# Finite-etale objects descend along general qcqs inverse limits

Stacks 0BTV supplies a model over a stage. The equivalence with Stacks finite
étale schemes transports its recovery isomorphism to the native pullback.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

/-- Every finite-etale object over the actual inverse limit of qcqs schemes
with affine transition maps descends to an original stage. The recovery
isomorphism is along the literal native finite-etale pullback functor. -/
theorem exists_inverse_limit_model
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (X : FiniteEtale c.pt) :
    ∃ (i : I) (N : FiniteEtale (D.obj i)),
      Nonempty ((FiniteEtale.pullback (c.π.app i)).obj N ≅ X) := by
  obtain ⟨j, N, ⟨e⟩⟩ := exists_finiteEtale_model D c hc ((equivStacks c.pt).functor.obj X)
  exact ⟨j, (equivStacks (D.obj j)).inverse.obj N,
    ⟨(equivStacks c.pt).inverse.mapIso e.symm⟩⟩

/-- A model can be chosen over a stage mapping to any prescribed stage.
No choice of local charts or overlap descent data is needed. -/
theorem exists_inverse_limit_model_over_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i : I, CompactSpace (D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (i : I) (X : FiniteEtale c.pt) :
    ∃ (j : I) (_ : j ⟶ i) (N : FiniteEtale (D.obj j)),
      Nonempty ((FiniteEtale.pullback (c.π.app j)).obj N ≅ X) := by
  obtain ⟨k, M, ⟨e⟩⟩ := exists_inverse_limit_model D c hc X
  obtain ⟨j, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs i k
  exact ⟨j, f, (FiniteEtale.pullback (D.map g)).obj M,
    ⟨((inverseLimitPullbackComparison D c g).app M).symm ≪≫ e⟩⟩

end AlgebraicGeometry.FiniteEtale
