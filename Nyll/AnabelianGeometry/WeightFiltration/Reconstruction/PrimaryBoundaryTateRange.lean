/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CyclotomicBoundaryTate
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticWeight
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaMap

/-! # The cyclotomic Tate span of the original boundary kernel -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

universe u v

/-- The actual full cyclotomic boundary range produces the actual p-adic
boundary coordinates in the kernel of compactification. -/
theorem exists_cyclotomicBoundarySum_of_mem_primaryKernel
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime]
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    {ι : Type v} [Fintype ι]
    (b : ι → (primeToRootsSystem K K).inverseLimit →ₜ* TopologicalAbelianization G)
    (hb : (continuousPiCoprod b).toMonoidHom.range =
      (TopologicalAbelianization.map f).toMonoidHom.ker)
    (x : Additive (AbelianProPQuotient p G))
    (hx : x.toMul ∈ (AbelianProPQuotient.map p f).toMonoidHom.ker) :
    ∃ t : ι → TateModule p (Additive Kˣ), x = ∑ i, cyclotomicBoundaryLinear K p (b i) (t i) := by
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
  rw [AbelianProPQuotient.ker_map_eq_primary_image p f hf, ← hb] at hx
  obtain ⟨y, ⟨r, rfl⟩, hy⟩ := hx
  refine ⟨fun i => (cyclotomicTateProjection K p (r i)).toAdd, ?_⟩
  apply Additive.toMul.injective
  rw [toMul_sum]
  have hprod : continuousPiCoprod b r = ∏ i, b i (r i) := by
    change Finset.univ.noncommProd (fun i => b i (r i)) (fun _ _ _ _ _ => Commute.all _ _) = _
    exact Finset.noncommProd_eq_prod _ _
  calc
    x.toMul = q ((continuousPiCoprod b) r) := hy.symm
    _ = q (∏ i, b i (r i)) := congrArg q hprod
    _ = ∏ i, q (b i (r i)) := map_prod q (fun i => b i (r i)) Finset.univ
    _ = _ := Finset.prod_congr rfl (fun i _ =>
      (cyclotomicBoundaryHom_projection (G := G) K p (b i) (r i)).symm)

end AnabelianGeometry.WeightFiltration
