module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TameOpenPlaceIndices
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeMonodromyComposition
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup

/-! # Arithmetic tame covers and their literal boundary indices -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory SchemeTheory

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt

/-- A connected cover whose pointed subgroup contains the original tame
kernel is tame at the original arithmetic boundary. -/
theorem isTame_of_tameProjection_ker_le_stabilizer
    {k : Type} [Field k] {C X : Scheme} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] (W : FiniteEtale X) [IsConnected W]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (z : (fiber xi).obj W)
    (h : (tameProjection c j xi).toMonoidHom.ker ≤ MulAction.stabilizer π₁ᵉᵗ(xi) z) :
    IsTame c j W := by
  let η := X.genericExtensionMorphism (SeparableClosure X.functionField)
  let N := boundaryWildKernel k X.functionField (SeparableClosure X.functionField)
    c j (X.fromSpecStalk (genericPoint X))
  have hn : (tameProjection c j η).toMonoidHom.ker = N := tameProjection_ker c j
  have hker : (tameProjection c j xi).toMonoidHom.ker.Normal := MonoidHom.normal_ker _
  have hfix := trivialMonodromy_of_normal_le_stabilizer
    (fiber xi) (tameProjection c j xi).toMonoidHom.ker W z h
  obtain ⟨t⟩ := nonempty_fiber_iso η xi
  change trivialMonodromy (fiber η) N W
  apply (trivialMonodromy_iff (fiber η) N W).mpr
  intro g hg a
  have hgker : g ∈ (tameProjection c j η).toMonoidHom.ker := by
    rw [hn]
    exact hg
  have hη : tameProjection c j η g = 1 := hgker
  have hxi : tameProjection c j xi (continuousConjAut t g) = 1 := by
    rw [← tameBasepointChange_projection c j t g, hη, map_one]
  have ht : t.hom.app W (g • a) = (continuousConjAut t g) • t.hom.app W a := by
    change t.hom.app W (g.asIso.hom.app W a) =
      t.hom.app W (g.asIso.hom.app W (t.inv.app W (t.hom.app W a)))
    exact (congrArg (fun b => t.hom.app W (g.asIso.hom.app W b))
      (FintypeCat.hom_inv_id_apply (t.app W) a)).symm
  apply (ConcreteCategory.bijective_of_isIso (t.hom.app W)).injective
  exact ht.trans ((trivialMonodromy_iff (fiber xi) _ W).mp hfix _ hxi (t.hom.app W a))

/-- At the literal arithmetic function fields, a place above the omitted
boundary has index prime to the positive characteristic. -/
theorem ramificationIndex_coprime_of_isTame
    {k : Type} [Field k] {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [Algebra k X.functionField]
    (M : CurveModel k X.functionField) (j : X ⟶ M.C) [IsOpenImmersion j]
    (hgeneric : X.fromSpecStalk (genericPoint X) ≫ j =
      Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
        M.C.fromSpecStalk (genericPoint M.C))
    (W : FiniteEtale X) [IsConnected W] (htame : IsTame M.toBase j W)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let : Algebra.IsIntegral X.functionField W.left.functionField :=
      let : FiniteDimensional X.functionField W.left.functionField :=
        finiteDimensional_functionField_of_finiteEtale_isConnected W
      Algebra.IsIntegral.of_finite _ _
    ∀ [Algebra k W.left.functionField] [IsScalarTower k X.functionField W.left.functionField]
      (w : Place k W.left.functionField),
      w.restrict X.functionField ∈ M.openBoundaryPlaces j →
      p.Coprime (w.ramificationIndex X.functionField) := by
  intro integral algL intL algkL tower w hw
  let F := X.functionField
  let L := W.left.functionField
  let s := X.fromSpecStalk (genericPoint X)
  let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected W
  let : Algebra.IsSeparable F L := isSeparable_functionField_of_finiteEtale_isConnected W
  let : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  let v := w.restrict F
  let x := M.placeEquiv.symm v
  have hx : x.val ∉ Set.range j := hw
  have hrestrict : w.restrict F = M.placeOfPoint x := (M.placeEquiv.apply_symm_apply v).symm
  have hs : genericFieldSourceRingEquiv (L := F) (s ≫ j) = M.ffEquiv.symm := by
    apply RingEquiv.toRingHom_injective
    have he : CommRingCat.ofHom (genericFieldSourceRingEquiv (L := F) (s ≫ j)).toRingHom =
        CommRingCat.ofHom M.ffEquiv.symm.toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono (M.C.fromSpecStalk (genericPoint M.C))).mp
      exact (genericFieldSourceIso_hom_fromSpecStalk (s ≫ j)).trans hgeneric
    exact congrArg CommRingCat.Hom.hom he
  let A := M.C.presheaf.stalk x.val
  let : Algebra A F := genericFieldSourceStalkAlgebra (L := F) (s ≫ j) x.val
  let : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have ht : ∀ (q : Ideal (integralClosure A L)) [q.IsMaximal],
      p.Coprime ((IsLocalRing.maximalIdeal A).ramificationIdx' q) :=
    connected_original_boundary_ramification_coprime_of_isTame
      M.toBase j W htame x.val x.property hx p
  let e := M.stalkValuationEquiv x
  have hcompat : (algebraMap (M.placeOfPoint x).toValuationSubring L).comp e.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap A L) := by
    ext a
    change algebraMap F L ((e a : (M.placeOfPoint x).toValuationSubring) : F) =
      algebraMap F L (genericFieldSourceRingEquiv (s ≫ j)
        (algebraMap A M.C.functionField a))
    rw [M.stalkValuationEquiv_coe, hs]
  let q := Place.fiberCenter L (M.placeOfPoint x) hrestrict
  let : q.asIdeal.IsMaximal := q.isMaximal
  rw [Place.ramificationIndex_eq_ramificationIdx_fiberCenter (M.placeOfPoint x) hrestrict]
  exact coprime_normalization_ramification_of_compatible e (RingEquiv.refl L) hcompat p ht q.asIdeal

end EtaleFundamentalGroups.Tame
