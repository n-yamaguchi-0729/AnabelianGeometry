/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.ProperMixedFiniteCriterion
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFiniteCriterionTransport

/-! # The mixed finite quotient criterion at the actual closed point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem finiteSpecializationFactorCriterion_mixed_map_postcomp_equiv
    {G H J : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    (sigma : Set ℕ) (s : G →ₜ* H) (e : H ≃ₜ* J)
    (h : FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma s)) :
    FiniteSpecializationFactorCriterion
      (MixedAbelianProSigma.map sigma ((ContinuousMonoidHom.toContinuousMonoidHom e).comp s)) := by
  let E := MixedAbelianProSigma.congr sigma e
  let m := MixedAbelianProSigma.map sigma s
  have hMap : (ContinuousMonoidHom.toContinuousMonoidHom E).comp m =
      MixedAbelianProSigma.map sigma ((ContinuousMonoidHom.toContinuousMonoidHom e).comp s) := by
    apply ContinuousMonoidHom.ext
    intro q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) q
    rfl
  exact hMap ▸ finiteSpecializationFactorCriterion_postcomp_equiv m E h

/-- The finite quotient condition holds for the specialization between
the chosen original geometric generic and closed points of the proper
complete strict DVR family. -/
theorem properComplete_geometricSpecialization_mixed_finiteCriterion
    (B K Ω : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra B K] [IsFractionRing B K]
    [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    (c : ℕ) [CharP (IsLocalRing.ResidueField B) c]
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (f : X ⟶ Spec (.of B)) [IsProper f] [Smooth f] [GeometricallyConnected f]
    {k E F : Type u} [Field k] [IsSepClosed k] [Field E] [IsSepClosed E] [Field F]
    (s : Spec (.of k) ⟶ Spec (.of B)) (ι : IsLocalRing.ResidueField B →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))
    (x : Spec (.of E) ⟶ pullback f (Spec.algebraMap B Ω))
    (y : Spec (.of F) ⟶ pullback f s)
    (t : fiber (x ≫ pullback.fst f (Spec.algebraMap B Ω)) ≅ fiber (y ≫ pullback.fst f s))
    (sigma : Set ℕ) (hc : c = 0 ∨ c ∉ sigma) :
    let sp := properCompleteGeometricSpecializationHom B f s ι hs (Spec.algebraMap B Ω) x y t
    FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma sp) :=
  let e := (continuousConjAut t).trans
    (fundamentalGroupEquivProperCompleteGeometricClosedFiber B f s ι hs y).symm
  finiteSpecializationFactorCriterion_mixed_map_postcomp_equiv sigma
    (fundamentalGroupHom (pullback.fst f (Spec.algebraMap B Ω)) x) e
    (properComplete_geometricGeneric_mixed_finiteCriterion B K Ω c f x sigma hc)

end AnabelianGeometry.WeightFiltration
