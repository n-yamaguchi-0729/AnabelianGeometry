/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ArtinSchreierPolynomial
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.GaloisCohomology.ArtinSchreier.RootCharacter
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.RootExtraction

/-!
# The actual affine Artin–Schreier cover of a coefficient

Every coefficient in a ring of characteristic `p` gives the original finite
étale cover defined by `T^p - T - a`. Its geometric fiber is identified with
the roots of that equation through the literal algebra homomorphisms from
the adjoined-root algebra. The cover need not be connected.

The root algebra properties use the Stacks Project [Artin–Schreier sequence](https://stacks.math.columbia.edu/tag/0A3J).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open ValuationTheory.DiscreteValuationField

namespace EtaleFundamentalGroups.Cohomology

universe u

variable (R : Type u) [CommRing R] [Nontrivial R]
  (p : ℕ) [Fact p.Prime] [CharP R p] (a : R)

/-- The actual root algebra of the given affine coefficient. -/
abbrev ArtinSchreierAlgebra := AdjoinRoot (artinSchreierPolynomial p a)

theorem artinSchreierAlgebra_charP : CharP (ArtinSchreierAlgebra R p a) p := by
  have : Module.FaithfullyFlat R (ArtinSchreierAlgebra R p a) :=
    Stacks.ArtinSchreier.faithfullyFlat_adjoinRootAS a (Fact.out : p.Prime).one_lt
  exact charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective R (ArtinSchreierAlgebra R p a)) p

omit [Nontrivial R] in
/-- The polynomial construction gives an actual finite étale scheme morphism. -/
theorem artinSchreierAlgebra_isFiniteEtale :
    IsFiniteEtale (Spec.algebraMap R (ArtinSchreierAlgebra R p a)) := by
  have : Module.Finite R (ArtinSchreierAlgebra R p a) :=
    Stacks.ArtinSchreier.finite_adjoinRootAS a (Fact.out : p.Prime).one_lt
  have : Algebra.Etale R (ArtinSchreierAlgebra R p a) :=
    Stacks.ArtinSchreier.etale_adjoinRootAS a (Fact.out : p.Prime).one_lt (CharP.cast_eq_zero R p)
  have : IsFinite (Spec.algebraMap R (ArtinSchreierAlgebra R p a)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale (Spec.algebraMap R (ArtinSchreierAlgebra R p a)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  exact ⟨⟩

/-- The finite étale cover over the original affine base. -/
def artinSchreierCover : FiniteEtale (Spec (CommRingCat.of R)) := by
  have := artinSchreierAlgebra_isFiniteEtale R p a
  exact FiniteEtale.mk (Spec.algebraMap R (ArtinSchreierAlgebra R p a))

variable {Ω : Type u} [Field Ω] [Algebra R Ω]

omit [Nontrivial R] [Fact p.Prime] [CharP R p] in
/-- Field-valued points of the original root algebra are the actual roots. -/
def artinSchreierAlgebraHomEquivRoots :
    (ArtinSchreierAlgebra R p a →ₐ[R] Ω) ≃
      {β : Ω // β ^ p - β = algebraMap R Ω a} where
  toFun f := ⟨f (AdjoinRoot.root _), by
    rw [← map_pow, ← map_sub]
    exact (congrArg f (Stacks.ArtinSchreier.root_pow_sub_root (p := p) a)).trans (f.commutes a)⟩
  invFun β := AdjoinRoot.liftAlgHom _ (Algebra.ofId R Ω) β.val (by
    change (X ^ p - X - C a : Polynomial R).eval₂ (algebraMap R Ω) β.val = 0
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, β.property, sub_self])
  left_inv f := by
    apply AdjoinRoot.algHom_ext
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  right_inv β := Subtype.ext (AdjoinRoot.liftAlgHom_root _ _ _ _)

variable [IsSepClosed Ω]

/-- The actual geometric fiber consists of the roots, through the original
finite-étale fiber-to-morphism equivalence and the affine Spec equivalence. -/
def artinSchreierFiberEquivRoots :
    (FiniteEtale.fiber (Spec.algebraMap R Ω)).obj (artinSchreierCover R p a) ≃
      {β : Ω // β ^ p - β = algebraMap R Ω a} :=
  (FiniteEtale.fiberObjEquivHom (Spec.algebraMap R Ω) (artinSchreierCover R p a)).trans
    (({ toFun := fun f => ⟨f.left, f.w⟩
        invFun := fun f => Over.homMk f.val f.property
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } :
      (Over.mk (Spec.algebraMap R Ω) ⟶ (artinSchreierCover R p a).toComma) ≃
        {f : Spec (CommRingCat.of Ω) ⟶
            Spec (CommRingCat.of (ArtinSchreierAlgebra R p a)) //
          f ≫ Spec.algebraMap R (ArtinSchreierAlgebra R p a) = Spec.algebraMap R Ω}).trans
      (Spec.homEquivAlgHom.trans (artinSchreierAlgebraHomEquivRoots R p a)))

end EtaleFundamentalGroups.Cohomology
