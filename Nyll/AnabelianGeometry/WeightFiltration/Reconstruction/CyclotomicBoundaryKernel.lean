/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CyclotomicInertiaCoinvariants
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer

/-! # Inertia-invariant forms vanish on the cyclotomic cusp terms -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

open scoped BigOperators

universe u v w

attribute [local instance] EtaleFundamentalGroups.Inertia.normalizationInertiaImageAction

/-- The images of the actual cyclotomic boundary terms are killed by every
inertia-invariant integral form and hence by the torsion-free coinvariants. -/
theorem ker_le_inertiaTorsionFreeProjection_of_cyclotomicBoundary
    {A K L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L]
    (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    {M : Type u} {T : Type v} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [AddCommGroup T] [Module ℤ_[p] T] {ι : Type w} [Fintype ι]
    (ρ : Representation ℤ_[p] (Q.inertia Gal(L/K)) M) (a : M →ₗ[ℤ_[p]] T)
    (b : ι → TateModule p (Additive Lˣ) →ₗ[ℤ_[p]] M)
    (hb : ∀ (i : ι) (g : Q.inertia Gal(L/K)),
      (b i).comp (TateModule.rep p (Additive Lˣ) Gal(L/K) g.1) = (ρ g).comp (b i))
    (hker : ∀ x ∈ LinearMap.ker a,
      ∃ z : ι → TateModule p (Additive Lˣ), x = ∑ i, b i (z i)) :
    LinearMap.ker a ≤ LinearMap.ker (inertiaTorsionFreeProjection p ρ) := by
  apply ker_le_inertiaTorsionFreeProjection_of_dual p ρ a
  intro F hF x hx
  obtain ⟨z, hz⟩ := hker x hx
  have hbF (i : ι) : F.comp (b i) = 0 := by
    apply inertiaInvariant_cyclotomicTateHom_eq_zero A K L Q p
    intro g hg
    rw [LinearMap.comp_assoc, hb i ⟨g, hg⟩, ← LinearMap.comp_assoc, hF ⟨g, hg⟩]
  rw [LinearMap.mem_ker, hz, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact LinearMap.congr_fun (hbF i) (z i)

end AnabelianGeometry.WeightFiltration
