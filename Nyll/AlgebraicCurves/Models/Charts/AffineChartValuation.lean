/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Construction
import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # The valuation rings meeting an affine chart of a proper curve -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace

namespace AlgebraicCurve.CurveModel

universe u

/-- A closed point of a proper curve lies in an affine chart exactly when
its valuation ring contains the image of the chart's coordinate ring. -/
theorem mem_range_affineChart_iff_valuationSubring
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    (M : CurveModel k F) (A : CommRingCat.{u}) (j : Spec A ⟶ M.C) [IsOpenImmersion j]
    (ρ : A →+* F)
    (hη : Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
      M.C.fromSpecStalk (genericPoint M.C) = Spec.map (CommRingCat.ofHom ρ) ≫ j)
    (x : closedPoints M.C) : x.val ∈ Set.range j ↔
      ∀ a : A, ρ a ∈ (M.placeOfPoint x).toValuationSubring := by
  let R := M.C.presheaf.stalk x.val
  let φ : R →+* F := M.ffEquiv.symm.toRingHom.comp (algebraMap R M.C.functionField)
  have hφ : Function.Injective φ :=
    M.ffEquiv.symm.injective.comp (IsFractionRing.injective R M.C.functionField)
  let α := Spec.map (CommRingCat.ofHom φ)
  let s := M.C.fromSpecStalk x.val
  have hα : α ≫ s = Spec.map (CommRingCat.ofHom ρ) ≫ j := by
    let d : R ⟶ M.C.functionField := M.C.presheaf.stalkSpecializes (genericPoint_specializes x.val)
    let e : M.C.functionField ⟶ CommRingCat.of F := CommRingCat.ofHom M.ffEquiv.symm.toRingHom
    have hp : Spec.map d ≫ s = M.C.fromSpecStalk (genericPoint M.C) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x.val)
    calc
      α ≫ s = Spec.map (d ≫ e) ≫ s := rfl
      _ = (Spec.map e ≫ Spec.map d) ≫ s := congrArg (· ≫ s) (Spec.map_comp d e)
      _ = Spec.map e ≫ (Spec.map d ≫ s) := Category.assoc _ _ _
      _ = Spec.map e ≫ M.C.fromSpecStalk (genericPoint M.C) := congrArg (Spec.map e ≫ ·) hp
      _ = _ := hη
  constructor
  · intro hx
    have hsub : Set.range s ⊆ Set.range j := by
      intro y hy
      have hsp : y ⤳ x.val := by
        change y ∈ Set.range (M.C.fromSpecStalk x.val) at hy
        rwa [Scheme.range_fromSpecStalk] at hy
      exact hsp.mem_open j.opensRange.isOpen hx
    let β := IsOpenImmersion.lift j s hsub
    have hβ : β ≫ j = s := IsOpenImmersion.lift_fac j s hsub
    have ht : α ≫ β = Spec.map (CommRingCat.ofHom ρ) := by
      apply (cancel_mono j).mp
      rw [Category.assoc, hβ, hα]
    have ht' : φ.comp (Spec.preimage β).hom = ρ := by
      have hc := ht
      rw [← Spec.map_preimage β, ← Spec.map_comp] at hc
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hc)
    intro a
    change ρ a ∈ (M.placeOfPoint x).toValuationSubring.toSubring
    rw [← M.range_stalk_eq x]
    exact ⟨(Spec.preimage β).hom a, RingHom.congr_fun ht' a⟩
  · intro hr
    let e := M.stalkValuationEquiv x
    let σ := ρ.codRestrict (M.placeOfPoint x).toValuationSubring hr
    let t : A →+* R := e.symm.toRingHom.comp σ
    have comp : φ.comp t = ρ :=
      RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply (σ a))
    let β := Spec.map (CommRingCat.ofHom t)
    have hβ : α ≫ β = Spec.map (CommRingCat.ofHom ρ) := by
      rw [show α = Spec.map (CommRingCat.ofHom φ) from rfl,
        show β = Spec.map (CommRingCat.ofHom t) from rfl, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, comp]
    have hsame : α ≫ s = α ≫ (β ≫ j) := by rw [← Category.assoc, hβ, hα]
    have hgeneric : genericPoint (Spec R) ∈ Set.range α := by
      rw [genericPoint_eq_bot_of_affine]
      refine ⟨(⊥ : PrimeSpectrum F), ?_⟩
      exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective φ hφ)
    have hd : Dense ({genericPoint (Spec R)} : Set (Spec R)) := by
      rw [dense_iff_closure_eq, genericPoint_closure]
    let : IsDominant α := ⟨hd.mono (Set.singleton_subset_iff.mpr hgeneric)⟩
    have hbase : s ≫ M.toBase = (β ≫ j) ≫ M.toBase := by
      apply ext_of_isDominant α
      rw [← Category.assoc, ← Category.assoc, hsame]
    have hsβ : s = β ≫ j := ext_of_isDominant_of_isSeparated M.toBase hbase α hsame
    let xr : Spec R := IsLocalRing.closedPoint R
    refine ⟨β xr, ?_⟩
    calc
      j (β xr) = (β ≫ j) xr := rfl
      _ = s xr := congrArg (fun m : Spec R ⟶ M.C => m xr) hsβ.symm
      _ = x.val := Scheme.fromSpecStalk_closedPoint

end AlgebraicCurve.CurveModel
