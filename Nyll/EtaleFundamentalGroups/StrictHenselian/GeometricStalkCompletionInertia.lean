/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkInertiaFraction
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianSeparableClosureTopology
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # The original inertia action across completion of the strict stalk -/

public section

noncomputable section

open AlgebraicGeometry IsLocalRing ValuationTheory.DiscreteValuationField

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- Completing the strict Henselian DVR identifies its generic absolute
Galois group with the inertia acting on the original separable closure.
The intertwining identity uses the actual embedding of the original closure. -/
theorem exists_geometricStalk_completionInertiaEquiv
    (R K Ω : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (V : ValuationSubring Ω) [Algebra R V] [Algebra R Ω]
    [IsScalarTower R V Ω] [IsScalarTower R K Ω] [IsLocalHom (algebraMap R V)] :
    let _ : HenselianLocalRing V :=
      (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) Ω).toHenselianLocalRing
    let _ : IsAlgClosed (ResidueField V) :=
      IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) Ω
    let δ := (residue V).comp (algebraMap R V)
    let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
    let S := geometricStalk (Spec.map (CommRingCat.ofHom δ))
    let i := geometricStalkToHenselian (algebraMap R V)
    let j := (algebraMap V Ω).comp i
    ∃ hJ : Function.Injective j,
      let M := FractionRing S
      let _ : Algebra M Ω := (IsFractionRing.lift hJ : M →+* Ω).toAlgebra
      let W := henselianDVFOfFractionRing S M
      let C := W.valuation.Completion
      let L := SeparableClosure C
      let _ : Algebra M L := ((algebraMap C L).comp (algebraMap M C)).toAlgebra
      ∃ (b : Ω →ₐ[M] L) (e : V.inertiaSubgroup K ≃* (L ≃ₐ[C] L)),
        ∀ d : V.inertiaSubgroup K, ∀ z : Ω, e d (b z) = b (d.val.val z) := by
  intro hHV hAV δ hδ S i j
  have hComp := exists_geometricStalk_inertiaFractionEquiv R K Ω V
  change ∃ hJ : Function.Injective j,
    let M := FractionRing S
    let _ : Algebra M Ω := (IsFractionRing.lift hJ : M →+* Ω).toAlgebra
    IsSepClosure M Ω ∧
      ∃ f : V.inertiaSubgroup K ≃* (Ω ≃ₐ[M] Ω),
        ∀ (d : V.inertiaSubgroup K) (z : Ω), f d z = d.val.val z at hComp
  obtain ⟨hJ, hData⟩ := hComp
  refine ⟨hJ, ?_⟩
  intro M hM W C L hML
  obtain ⟨hClosed, f, hf⟩ := hData
  let : IsSepClosure M Ω := hClosed
  let : IsScalarTower M C L := IsScalarTower.of_algebraMap_eq' rfl
  let b : Ω →ₐ[M] L := IsSepClosed.lift
  let E := W.separableClosureAutContinuousEquiv b
  exact ⟨b, f.trans E.toMulEquiv, fun d z =>
    (W.separableClosureAutContinuousEquiv_apply b (f d) z).trans (congrArg b (hf d z))⟩

end EtaleFundamentalGroups.StrictHenselian
