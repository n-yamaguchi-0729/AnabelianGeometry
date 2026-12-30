/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CyclotomicInertiaCoinvariants
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer
public import Nyll.EtaleFundamentalGroups.StrictHenselian.ValuationInertiaCyclotomic

/-! # Cyclotomic boundary kernel for the actual valuation inertia group -/

@[expose] public section

noncomputable section

open EtaleFundamentalGroups.StrictHenselian

namespace AnabelianGeometry.WeightFiltration

universe u v w

/-- The actual valuation-inertia action annihilates every equivariant
cyclotomic boundary image in the torsion-free coinvariants. -/
theorem ker_le_inertiaTorsionFreeProjection_of_valuationCyclotomicBoundary
    {R E K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field E] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R E] [IsFractionRing R E]
    [Algebra E K] [Algebra.IsAlgebraic E K] [Algebra R K] [IsScalarTower R E K]
    (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)] (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p]
    {M : Type u} {T : Type v} {ι : Type w} [Fintype ι]
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [AddCommGroup T] [Module ℤ_[p] T]
    (ρ : Representation ℤ_[p] (V.inertiaSubgroup E) M) (a : M →ₗ[ℤ_[p]] T)
    (b : ι → TateModule p (Additive Kˣ) →ₗ[ℤ_[p]] M)
    (hb : ∀ i (d : V.inertiaSubgroup E),
      (b i).comp (TateModule.rep p (Additive Kˣ) Gal(K/E) d.val.val) = (ρ d).comp (b i))
    (hker : ∀ x ∈ LinearMap.ker a,
      ∃ z : ι → TateModule p (Additive Kˣ), x = ∑ i, b i (z i)) :
    LinearMap.ker a ≤ LinearMap.ker (inertiaTorsionFreeProjection p ρ) := by
  obtain ⟨n, hn⟩ := exists_primePower_level_moved_by_valuation_inertia R E K V p
  let m := p ^ (n + 1)
  let : NeZero m := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : NeZero (m : K) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  obtain ⟨d, hd⟩ := hn ζ hζ
  apply ker_le_inertiaTorsionFreeProjection_of_dual p ρ a
  intro F hF x hx
  obtain ⟨z, hz⟩ := hker x hx
  have hbF (i : ι) : F.comp (b i) = 0 := by
    apply cyclotomicTateHom_eq_zero_of_primitiveRoot_moved p n ζ hζ d.val.val hd
    rw [LinearMap.comp_assoc, hb i d, ← LinearMap.comp_assoc, hF d]
  rw [LinearMap.mem_ker, hz, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact LinearMap.congr_fun (hbF i) (z i)

end AnabelianGeometry.WeightFiltration
