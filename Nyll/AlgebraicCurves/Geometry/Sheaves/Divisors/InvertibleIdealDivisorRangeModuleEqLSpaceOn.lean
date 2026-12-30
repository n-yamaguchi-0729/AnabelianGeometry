/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleDivisorRangeEqLSpaceOn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.UnitRangeEqLSpaceOnZero
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRationalFrames
public import Nyll.SchemeTheory.Sheaves.IdealModuleRationalComparison

/-! # Reading the order of an ideal in a rational presentation -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicCurve

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible

open Modules

section

variable {X : Scheme.{u}} {M : X.Modules}

theorem framedRefinement (line : Modules.IsInvertible M) {U : X.Opens} {y : X} (hy : y ∈ U) :
    ∃ (W : X.affineOpens) (s : Γ(M, W)), y ∈ W.val ∧ W.val ≤ U ∧ IsFrameOn s W.val := by
  obtain ⟨V, t, mem, frame⟩ := line.exists_frameSection y
  obtain ⟨_, ⟨W, aff, rfl⟩, here, sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ (V ⊓ U : X.Opens) from ⟨mem, hy⟩)
      (V ⊓ U).isOpen
  have i : W ≤ V := fun _ h => (sub h).1
  exact ⟨⟨W, aff⟩, M.presheaf.map (homOfLE i).op t, here, fun _ h => (sub h).2,
    (frame.map (homOfLE i)).mono i⟩

theorem generatorValue {K : Type u} [Field K] (x : X ⟶ Spec (.of K))
    [IsIntegral X] [SmoothOfRelativeDimension 1 x]
    (I : X.IdealSheafData) (U W : X.affineOpens) [Nonempty U.val] [Nonempty W.val]
    (sub : W.val ≤ U.val) (g : Γ(X, U)) (a : Γ(X, W))
    (hu : I.ideal U = Ideal.span {g}) (hw : I.ideal W = Ideal.span {a}) :
    let _ := (baseToFunctionField x).toAlgebra
    ∀ v ∈ placesOf x W, v.adicValuation (algebraMap Γ(X, W) X.functionField a) =
      v.adicValuation (algebraMap Γ(X, U) X.functionField g) := by
  intro alg v hv
  let j := algebraMap Γ(X, W) X.functionField
  have monotone (b c : Γ(X, W)) (le : Ideal.span {b} ≤ Ideal.span {c}) :
      v.adicValuation (j b) ≤ v.adicValuation (j c) := by
    obtain ⟨d, eq⟩ := Ideal.mem_span_singleton'.mp (le (Ideal.mem_span_singleton_self _))
    have reg : j d ∈ Set.range j := Set.mem_range_self d
    rw [show Set.range j = _ from regularFunctions x W W.property] at reg
    have bound := mem_lSpaceOn_iff.mp reg v hv
    rw [zero_apply, WithZero.exp_zero] at bound
    rw [← eq, map_mul, Valuation.map_mul]
    exact (mul_le_mul_left bound _).trans_eq (one_mul _)
  let b := X.presheaf.map (homOfLE sub).op g
  have same : Ideal.span {a} = Ideal.span {b} := by
    rw [← hw, ← I.map_ideal (U := W) (V := U) sub, hu, Ideal.map_span, Set.image_singleton]
    rfl
  have germ : j b = algebraMap Γ(X, U) X.functionField g :=
    X.presheaf.germ_res_apply (homOfLE sub) (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff W.val.isOpen).mpr
        (by obtain ⟨z⟩ := ‹Nonempty W.val›; exact ⟨z.val, trivial, z.property⟩)) g
  rw [← germ]
  exact le_antisymm (monotone a b same.le) (monotone b a same.ge)

theorem frameGenerates {V : X.Opens} {s : Γ(M, V)} (frame : IsFrameOn s V) (y : X)
    (W : X.Opens) (h : W ≤ V) (_ : y ∈ W) (m : Γ(M, W)) :
    ∃ a : Γ(X, W), m = a • M.presheaf.map (homOfLE h).op s := by
  obtain ⟨a, ha⟩ := (frame h h).surjective m
  exact ⟨a, ha.symm⟩

end

theorem exists_divisor_range_module_eq_lSpaceOn
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x] [QuasiCompact x] [SmoothOfRelativeDimension 1 x]
    {I : X.IdealSheafData} (hI : I.IsInvertible) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    ∃ (D : AlgebraicCurve.Divisor K X.functionField)
      (φ : ∀ U : X.Opens, Γ(I.module, U) →+ (X.functionField : Type u)),
      ((∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
          ∀ m : Γ(I.module, U), φ V (I.module.presheaf.map (homOfLE h).op m) = φ U m) ∧
      (∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(I.module, U)),
          φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m) ∧
      (∀ U : X.Opens, Nonempty U → Function.Injective (φ U)) ∧
      (∀ U : X.Opens, IsAffineOpen U → Nonempty U →
          Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
              X.functionField)) ∧
      (∀ (U : X.Opens) (s : Γ(I.module, U)) (y : X), y ∈ U → IsClosed ({y} : Set X) →
          (∀ (W : X.Opens) (h : W ≤ U), y ∈ W → ∀ m : Γ(I.module, W), ∃ a : Γ(X, W), m = a •
              I.module.presheaf.map (homOfLE h).op s) →
          ∀ v : AlgebraicCurve.Place K X.functionField,
            (algebraMap (X.presheaf.stalk y) X.functionField).range = v.toValuationSubring.toSubring
                →
            WithZero.exp (D v) = v.adicValuation (φ U s))) ∧
      ∃ c : X.functionField, c ≠ 0 ∧
        (∀ (U : X.Opens) [Nonempty U] (m : Γ(I.module, U)),
            φ U m = c * algebraMap Γ(X, U) X.functionField (Scheme.Modules.ofUnitSection U
                (I.moduleι.app U m))) ∧
        (∀ (U : X.Opens) (hU : IsAffineOpen U) (g : Γ(X, U)) (y : X) (hyU : y ∈ U), IsClosed ({y} :
            Set X) →
            I.ideal ⟨U, hU⟩ = Ideal.span {g} →
            ∀ v : AlgebraicCurve.Place K X.functionField,
              (algebraMap (X.presheaf.stalk y) X.functionField).range =
                  v.toValuationSubring.toSubring →
              let _ : Nonempty U := ⟨⟨y, hyU⟩⟩
              D v + v.ord c + v.ord (algebraMap Γ(X, U) X.functionField g) = 0) :=
  by
    intro alg
    have line := hI.isInvertible_module
    obtain ⟨D, φ, nat, smul, inj, range, value⟩ := line.exists_divisor_range_eq_lSpaceOn x I.module
    obtain ⟨V, t, mem, ht⟩ := line.exists_frameSection (genericPoint X)
    have : Nonempty V := ⟨⟨_, mem⟩⟩
    obtain ⟨c, nz, scale⟩ := exists_forall_eq_mul_of_presentations I.module
      I.moduleFunctionFieldHom φ (fun U W i ne m => by
        have : Nonempty U := ne.map (Set.inclusion i)
        exact I.moduleFunctionFieldHom_restrict i m) nat
      (fun U _ => I.moduleFunctionFieldHom_smul U) smul
      (fun U _ => I.moduleFunctionFieldHom_injective U) inj ⟨V, t, frameSection_ne_zero ht⟩
    refine ⟨D, φ, ⟨nat, smul, inj, range, value⟩, c, nz, ?_, ?_⟩
    · intro U ne m
      rw [scale, moduleFunctionFieldHom_apply]
      rfl
    intro U aff g y hy closed span v hv
    have : Nonempty U := ⟨⟨y, hy⟩⟩
    obtain ⟨W, s, here, sub, frame⟩ := framedRefinement line hy
    have : Nonempty W.val := ⟨⟨y, here⟩⟩
    let a : Γ(X, W) := I.moduleι.app W s
    have equation : I.ideal W = Ideal.span {a} := by
      have image := (I.range_moduleIota_app_and_injective W).1
      apply le_antisymm
      · intro z hz
        obtain ⟨m, rfl⟩ := (show z ∈ Set.range (I.moduleι.app W) by rw [image]; exact hz)
        obtain ⟨b, rfl⟩ := (frameSection_bijective frame).surjective m
        rw [Modules.Hom.app_smul]
        exact Ideal.mul_mem_left _ b (Ideal.mem_span_singleton_self a)
      · apply (Ideal.span_singleton_le_iff_mem _).mpr
        exact (show a ∈ (I.ideal W : Set Γ(X, W)) by rw [← image]; exact ⟨s, rfl⟩)
    have compare := generatorValue x I ⟨U, aff⟩ W sub g a span equation v ⟨y, here, closed, hv⟩
    have top := value W s y here closed (frameGenerates frame y) v hv
    rw [scale, moduleFunctionFieldHom_apply, Valuation.map_mul] at top
    change WithZero.exp (D v) = v.adicValuation c *
      v.adicValuation (algebraMap Γ(X, W) X.functionField a) at top
    rw [compare, ← Valuation.map_mul] at top
    have nonzero : c * algebraMap Γ(X, U) X.functionField g ≠ 0 := by
      intro h
      rw [h, map_zero] at top
      exact WithZero.exp_ne_zero top
    rw [v.adicValuation_eq_exp_neg_ord nonzero, v.ord_mul nz (right_ne_zero_of_mul nonzero)] at top
    have eq := WithZero.exp_injective top
    omega

end AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible
