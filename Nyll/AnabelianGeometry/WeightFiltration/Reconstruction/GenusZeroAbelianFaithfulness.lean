module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FullAbelianBoundaryFixed
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianBoundaryFixing

/-!
# Full abelian faithfulness for a rational open curve

An automorphism of an actual rational open curve with at least three boundary places is the
identity if its action on the full geometric abelianization is the identity. The hypothesis
concerns the original fundamental-group map and one specified geometric fiber comparison.

The separate `FullAbelianBoundaryFixed` consumer uses the inertia-naturality theorem in
arbitrary genus and fixes each original boundary place. Compactification and three-point
rigidity give the identity of the open scheme.

No finite-generation hypothesis on the algebraically closed coefficient field is used. The
proper model is explicitly a model of `RatFunc K`; this theorem does not assert faithfulness
for positive genus.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.Abelian
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

variable
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (M : CurveModel K (RatFunc K))
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra (RatFunc K) U.functionField]
    (hfield : algebraMap (RatFunc K) U.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower (RatFunc K) U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure (RatFunc K) Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring (RatFunc K) Ω]
    [Algebra K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

local notation "xi" => U.genericExtensionMorphism Ω
local notation "G" => Aut (fiber xi)

include hj hfield Q in
/-- Trivial action on the full abelianization, for one actual fiber comparison of the specified
open-curve automorphism, forces that original automorphism to be the identity. -/
theorem openCurveIso_eq_refl_of_fullAbelianAction_eq_id
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t₀ : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G)) :
    I = Iso.refl U := by
  have : IsCurveOver K (RatFunc K) := AlgebraicCurve.instIsCurveOverRatFunc K
  apply openCurveIso_eq_refl_of_boundary_place_equiv M j I hI hthree
  intro C hC hcomm v
  exact boundaryPlaceEquiv_eq_self_of_fullAbelianAction_eq_id
    M j hj hfield Q hthree I t₀ hAb C hC hcomm v

end AnabelianGeometry.WeightFiltration
