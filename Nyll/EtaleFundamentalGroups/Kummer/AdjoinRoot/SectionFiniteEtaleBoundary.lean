/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineRootChartBoundary
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.EtaleReducedBoundaryBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.EtaleSourceDescent

/-! # Finite étale descent for the original reduced section of a normalization -/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The reduced inverse image of a section in a finite algebra is finite
over the section. Its étaleness can be checked on an étale chart that
covers the whole inverse image. -/
theorem finiteEtale_reducedBoundary_of_etale_chart
    {B R N W : Type u} [CommRing B] [CommRing R] [CommRing N] [CommRing W]
    [IsNoetherianRing B] [IsNoetherianRing R]
    [Algebra B R] [Algebra R N] [Algebra B N] [IsScalarTower B R N] [Module.Finite R N]
    [Algebra N W] [Algebra B W] [IsScalarTower B N W] [Algebra.Etale N W]
    (a : R) (s : R →ₐ[B] B) (hs : RingHom.ker s.toRingHom = Ideal.span {a})
    (cover : ∀ p : PrimeSpectrum N, algebraMap R N a ∈ p.asIdeal →
      ∃ P : PrimeSpectrum W, PrimeSpectrum.comap (algebraMap N W) P = p)
    (hLocal : Algebra.Etale B
      (W ⧸ (Ideal.span {algebraMap N W (algebraMap R N a)}).radical)) :
    (Algebra.Etale B (N ⧸ (Ideal.span {algebraMap R N a}).radical) ∧
      Module.Finite B (N ⧸ (Ideal.span {algebraMap R N a}).radical)) := by
  let J : Ideal N := Ideal.span {algebraMap R N a}
  let S := N ⧸ J.radical
  let K := J.radical.map (algebraMap N W)
  let T := W ⧸ K
  let : IsNoetherianRing N := IsNoetherianRing.of_finite R N
  let : Algebra R B := s.toRingHom.toAlgebra
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change Ideal.Quotient.mk J.radical (algebraMap R N r) =
      Ideal.Quotient.mk J.radical (algebraMap B N (s r))
    rw [IsScalarTower.algebraMap_apply B R N, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    have hd : r - algebraMap B R (s r) ∈ Ideal.span {a} := by
      rw [← hs]
      change s (r - algebraMap B R (s r)) = 0
      rw [map_sub, s.commutes, Algebra.algebraMap_self_apply, sub_self]
    apply Ideal.le_radical
    change algebraMap R N (r - algebraMap B R (s r)) ∈ Ideal.span {algebraMap R N a}
    rw [← Set.image_singleton, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem (algebraMap R N) hd
  let : Module.Finite R S := Module.Finite.trans N S
  let : Module.Finite B S := Module.Finite.of_restrictScalars_finite R B S
  let : Algebra.FinitePresentation B S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hMap : K = (Ideal.span {algebraMap N W (algebraMap R N a)}).radical := by
    change J.radical.map (algebraMap N W) = _
    rw [map_radical_of_etale_noetherian]
    congr 1
    change (Ideal.span {algebraMap R N a}).map (algebraMap N W) = _
    rw [Ideal.map_span, Set.image_singleton]
  let : Algebra.Etale B T := by
    let U := W ⧸ (Ideal.span {algebraMap N W (algebraMap R N a)}).radical
    let : Algebra.Etale B U := hLocal
    exact Algebra.Etale.of_equiv ((Ideal.quotientEquivAlgOfEq B hMap).symm)
  let : Algebra.Etale S T :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W J.radical).symm
  let : IsScalarTower B S T := IsScalarTower.of_algebraMap_eq fun b ↦ by
    change Ideal.Quotient.mk K (algebraMap B W b) =
      Ideal.Quotient.mk K (algebraMap N W (algebraMap B N b))
    rw [IsScalarTower.algebraMap_apply B N W]
  let : Module.FaithfullyFlat S T := faithfullyFlat_quotient_of_prime_cover J.radical fun p hp ↦
    cover p (hp (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))))
  let : Algebra.Etale B S := etale_of_faithfullyFlat_etale_extension B S T
  exact ⟨inferInstance, inferInstance⟩

end EtaleFundamentalGroups.Kummer
