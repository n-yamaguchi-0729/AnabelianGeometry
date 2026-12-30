/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkValuationInertia
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselianEquivariance
public import Nyll.EtaleFundamentalGroups.StrictHenselian.EquivariantHenselianCompletionField
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # Equivariant completion of the strict stalk at an extended valuation -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open ValuationTheory.DiscreteValuationField IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The strict stalk chosen by the extended valuation has an equivariant
completion over the original algebraically closed field. Its residue action
is the one on the selected valuation ring. -/
theorem exists_strictStalk_valuationEquivariant_completionField
    (A F L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
    [Algebra A L] [IsScalarTower A F L]
    (V : ValuationSubring L) [Algebra A V] [IsScalarTower A V L]
    [IsLocalHom (algebraMap A V)]
    (τ : V ≃+* V) (σ : L ≃+* L)
    (hbase : τ.toRingHom.comp (algebraMap A V) = algebraMap A V)
    (hσ : σ.toRingHom.comp (algebraMap V L) = (algebraMap V L).comp τ.toRingHom) :
    let _ : HenselianLocalRing V :=
      (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) L).toHenselianLocalRing
    let _ : IsAlgClosed (ResidueField V) :=
      IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) L
    let δ := (residue V).comp (algebraMap A V)
    let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
    let D := geometricStalk (Spec.map (CommRingCat.ofHom δ))
    let φ := geometricStalkStructureMap δ
    let i := geometricStalkToHenselian (algebraMap A V)
    let j := (algebraMap V L).comp i
    let _ : IsDiscreteValuationRing D := geometricStalk_isDiscreteValuationRing δ
    ∃ (hJ : Function.Injective j) (E : D ≃+* D),
      (∀ a : A, E (φ a) = φ a) ∧
      (∀ d : D, geometricStalkEvaluation (Spec.map (CommRingCat.ofHom δ)) (E d) =
        ResidueField.mapEquiv τ (geometricStalkEvaluation (Spec.map (CommRingCat.ofHom δ)) d)) ∧
      let K := FractionRing D
      let jK : K →+* L := IsFractionRing.lift hJ
      let W := henselianDVFOfFractionRing D K
      let ρ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv E
      let C := W.toDVF.completionRingEquiv W.toDVF ρ (dvr_fractionRingEquiv_isEquiv D K E)
      ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
        (f : W.valuation.Completion →+* Ω) (g : L →+* Ω) (a : Ω ≃+* Ω),
        f.comp (algebraMap K W.valuation.Completion) = g.comp jK ∧
        a.toRingHom.comp f = f.comp C.toRingHom ∧
        a.toRingHom.comp g = g.comp σ.toRingHom := by
  intro hV hRes δ hδ D φ i j hD
  have hA : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective A F)
  have hAV : Function.Injective (algebraMap A V) := by
    intro a b hab
    apply hA
    rw [IsScalarTower.algebraMap_apply A V L, IsScalarTower.algebraMap_apply A V L, hab]
  have hi : Function.Injective i :=
    geometricStalkToHenselian_injective (algebraMap A V) hAV
  have hJ : Function.Injective j := (IsFractionRing.injective V L).comp hi
  let _ : IsLocalHom τ.toRingHom :=
    isLocalHom_of_leftInverse τ.symm.toRingHom τ.symm_apply_apply
  let d := ResidueField.mapEquiv τ
  have hd : (residue V).comp τ.toRingHom = d.toRingHom.comp (residue V) := by
    apply RingHom.ext
    intro z
    exact (ResidueField.map_residue τ.toRingHom z).symm
  obtain ⟨E, hE, hEres, hEq⟩ :=
    exists_geometricStalkEquiv_intertwiningHenselian (algebraMap A V) τ d hbase hd
  refine ⟨hJ, E, hE, hEres, ?_⟩
  let K := FractionRing D
  let jK : K →+* L := IsFractionRing.lift hJ
  let _ : Algebra A K := ((algebraMap D K).comp φ).toAlgebra
  let _ : Algebra D L := j.toAlgebra
  let _ : Algebra K L := jK.toAlgebra
  let _ : IsScalarTower D K L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hJ a).symm
  have hComp : j.comp φ = algebraMap A L := by
    rw [RingHom.comp_assoc, geometricStalkToHenselian_comp_structure,
      ← IsScalarTower.algebraMap_eq A V L]
  let _ : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A L a = jK (algebraMap D K (φ a))
    rw [IsFractionRing.lift_algebraMap]
    exact (RingHom.congr_fun hComp a).symm
  have hAK : Function.Injective (algebraMap A K) := by
    intro a b hab
    apply hA
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L, hab]
  let _ : CharZero K := charZero_of_injective_algebraMap hAK
  let _ : Algebra.IsAlgebraic A L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := F) (C := L)).mpr inferInstance
  let _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.extendScalars hAK
  have hED : σ.toRingHom.comp (algebraMap D L) = (algebraMap D L).comp E.toRingHom := by
    apply RingHom.ext
    intro a
    change σ (algebraMap V L (i a)) = algebraMap V L (i (E a))
    exact (RingHom.congr_fun hσ (i a)).trans (congrArg (algebraMap V L) (RingHom.congr_fun hEq a))
  exact exists_equivariant_completionField_of_henselianDVR D K L E σ hED

/-- An automorphism of the target henselian ring fixing the original
coefficients and its residue field fixes the image of the actual strict stalk. -/
theorem geometricStalkToHenselian_fixed_of_residue_fixed
    {A S : Type u} [CommRing A] [CommRing S] [HenselianLocalRing S]
    [IsSepClosed (ResidueField S)] (f : A →+* S) (τ : S ≃+* S)
    (hbase : τ.toRingHom.comp f = f)
    (hres : (residue S).comp τ.toRingHom = residue S) :
    τ.toRingHom.comp (geometricStalkToHenselian f) = geometricStalkToHenselian f := by
  let φ := (residue S).comp f
  let i := geometricStalkToHenselian f
  have hi : i.comp (geometricStalkStructureMap φ) = f :=
    geometricStalkToHenselian_comp_structure f
  apply geometricStalk_ringHom_ext_of_structure_residue φ (residue S)
  · rw [RingHom.comp_assoc, hi, hbase]
  · rw [← RingHom.comp_assoc, hres]

end EtaleFundamentalGroups.StrictHenselian
