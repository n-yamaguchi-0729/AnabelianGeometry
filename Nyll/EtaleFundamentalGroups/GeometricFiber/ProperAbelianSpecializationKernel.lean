/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFiniteSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationSurjective
public import Nyll.ProCGroups.Abelian.AbelianProPKernel
public import Nyll.ProCGroups.Abelian.AbelianKernelPrimary

/-! # The kernel of proper abelian specialization over a complete strict DVR -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian ProCGroups.ProC IsLocalRing

namespace EtaleFundamentalGroups

universe u

section

variable (R K Ω : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [IsSepClosed (ResidueField R)] [Field K] [Field Ω] [IsSepClosed Ω]
  [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Smooth f]
  [GeometricallyConnected f]
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
  {k E₁ E₂ : Type u} [Field k] [IsSepClosed k] [Field E₁] [IsSepClosed E₁] [Field E₂]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (residue R)))
  (x : Spec (.of E₁) ⟶ pullback f (Spec.algebraMap R Ω)) (y : Spec (.of E₂) ⟶ pullback f s)
  (t : fiber (x ≫ pullback.fst f (Spec.algebraMap R Ω)) ≅ fiber (y ≫ pullback.fst f s))

local notation "η" => Spec.algebraMap R Ω
local notation "sp" => properCompleteGeometricSpecializationHom R f s ι hs η x y t

include K p

/-- Proper specialization over the complete strict DVR identifies every
prime-to-residue-characteristic geometric abelian primary quotient. -/
theorem properComplete_geometricSpecialization_abelianProP_bijective
    (q : ℕ) [Fact q.Prime] (hq : q ≠ p) :
    Function.Bijective (AbelianProPQuotient.map q sp) := by
  let α := AbelianProPQuotient.map q sp
  have hSp := properCompleteGeometricSpecializationHom_surjective R f s ι hs η x y t
  have hSurj : Function.Surjective α := by
    intro a
    obtain ⟨b, rfl⟩ := AbelianProPQuotient.surjective_mk q (π₁ᵉᵗ(y)) a
    obtain ⟨c, rfl⟩ := hSp b
    exact ⟨AbelianProPQuotient.mk q _ c, AbelianProPQuotient.map_apply_mk q sp c⟩
  refine ⟨(injective_iff_map_eq_one α).mpr ?_, hSurj⟩
  intro a ha
  have hA : a ∈ α.toMonoidHom.ker := ha
  rw [AbelianProPQuotient.ker_map_of_surjective q sp hSp] at hA
  obtain ⟨z, hz, rfl⟩ := hA
  have hZ : (continuousConjAut t) (fundamentalGroupHom (pullback.fst f η) x z) = 1 := by
    rw [← properCompleteGeometricSpecializationHom_triangle R f s ι hs η x y t z,
      show sp z = 1 from hz, map_one]
  have hProj : z ∈ (fundamentalGroupHom (pullback.fst f η) x).toMonoidHom.ker :=
    (continuousConjAut t).injective (hZ.trans (map_one (continuousConjAut t)).symm)
  let A := TopologicalAbelianization (π₁ᵉᵗ(x))
  let P := FiniteGroupClass.pGroup q
  let _ : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator (π₁ᵉᵗ(x)))
      (Subgroup.isClosed_closedCommutator (π₁ᵉᵗ(x)))
  let m := TopologicalAbelianization.mkₜ (π₁ᵉᵗ(x))
  change QuotientGroup.mk' (proCResidualCore P A) (m z) = 1
  apply (QuotientGroup.eq_one_iff (N := proCResidualCore P A) (m z)).mpr
  apply (mem_proCResidualCore_iff_finite_quotients (FiniteGroupClass.pGroup_fullFormation q) _).mpr
  intro Q _ _ _ hQ χ _
  let : Finite Q := hQ.1
  let : IsTopologicalGroup Q := isTopologicalGroup_of_discreteTopology
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := q) (G := Q)).mp hQ.2
  have hCoprime : (Nat.card Q).Coprime p := by
    rw [hn]
    exact ((Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr hq).pow_left n
  exact ker_smoothProper_geometricGeneric_le_finite_kernel_of_isPullback R K Ω p f
    (pullback.fst f η) (pullback.snd f η) (IsPullback.of_hasPullback f η) x
    (χ.comp m) (Or.inr hCoprime) hProj

/-- The kernel of the actual full proper abelian specialization in positive
residue characteristic is pro-residue-primary. -/
theorem properComplete_geometricSpecialization_proP_abelianKernel :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization.map sp).ker := by
  let A := TopologicalAbelianization (π₁ᵉᵗ(x))
  let B := TopologicalAbelianization (π₁ᵉᵗ(y))
  let : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator (π₁ᵉᵗ(x)))
      (Subgroup.isClosed_closedCommutator (π₁ᵉᵗ(x)))
  let : TotallyDisconnectedSpace B :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator (π₁ᵉᵗ(y)))
      (Subgroup.isClosed_closedCommutator (π₁ᵉᵗ(y)))
  apply proP_ker_of_primaryQuotientMap_injective (TopologicalAbelianization.map sp) p
  intro q _ hq
  exact (properComplete_geometricSpecialization_abelianProP_bijective
    R K Ω f p s ι hs x y t q hq).injective

end

end EtaleFundamentalGroups
