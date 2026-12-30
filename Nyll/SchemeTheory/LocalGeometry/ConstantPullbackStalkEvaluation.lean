/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.ClosedCuspOriginalResidueField
public import Nyll.SchemeTheory.LocalGeometry.StalkPullbackLocalization
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Local evaluation and the prime of a coefficient pullback -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.Scheme

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) (y : C)

local notation "A" => C.presheaf.stalk y
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k κ))
local notation "Y" => pullback c b

/-- A local evaluation in the constant closure determines the actual point in the coefficient
pullback. Its evaluation on the original stalk is the prescribed one. -/
theorem exists_constantPullback_point_of_stalkEvaluation :
    let : Algebra k A := stalkAlgebra c y
    ∀ (r : A →ₐ[k] κ) (_hr : IsLocalHom r.toRingHom),
      ∃ (x : Spec (.of κ) ⟶ Y)
        (hy : (pullback.fst c b) (x (IsLocalRing.closedPoint κ)) = y),
        x ≫ pullback.snd c b = 𝟙 _ ∧
        (pullback.fst c b).stalkMap (x (IsLocalRing.closedPoint κ)) ≫
          stalkClosedPointTo x =
          (C.presheaf.stalkCongr (Inseparable.of_eq hy)).hom ≫
            CommRingCat.ofHom r.toRingHom := by
  intro kA r hr
  let R := CommRingCat.ofHom r.toRingHom
  let t := Spec.map R ≫ C.fromSpecStalk y
  have htc : t ≫ c = b := by
    change (Spec.map R ≫ C.fromSpecStalk y) ≫ c = _
    rw [Category.assoc, fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra c y,
      ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext r.commutes
  let x : Spec (.of κ) ⟶ Y := pullback.lift t (𝟙 _) (htc.trans (Category.id_comp b).symm)
  have hx : x ≫ pullback.fst c b = t := pullback.lift_fst _ _ _
  have hxb : x ≫ pullback.snd c b = 𝟙 _ := pullback.lift_snd _ _ _
  have ht : t (IsLocalRing.closedPoint κ) = y := by
    change C.fromSpecStalk y (Spec.map R (IsLocalRing.closedPoint κ)) = _
    rw [Spec_closedPoint, fromSpecStalk_closedPoint]
  have hy : (pullback.fst c b) (x (IsLocalRing.closedPoint κ)) = y :=
    (congrArg (fun s : Spec (.of κ) ⟶ C => s (IsLocalRing.closedPoint κ)) hx).trans ht
  refine ⟨x, hy, hxb, ?_⟩
  let q : Σ z : C, { f : C.presheaf.stalk z ⟶ CommRingCat.of κ // IsLocalHom f.hom } :=
    ⟨y, ⟨R, hr⟩⟩
  let e := SpecToEquivOfLocalRing C (.of κ)
  have he : e (x ≫ pullback.fst c b) = q := (congrArg e hx).trans (e.apply_symm_apply q)
  have hf : (pullback.fst c b).stalkMap (x (IsLocalRing.closedPoint κ)) ≫ stalkClosedPointTo x =
      stalkClosedPointTo (x ≫ pullback.fst c b) :=
    (stalkClosedPointTo_comp x (pullback.fst c b)).symm
  exact hf.trans (SpecToEquivOfLocalRing_eq_iff.mp he).2

/-- The residue field of the original closed point is algebraic over the structural field. -/
theorem stalkResidue_isAlgebraic_of_closed [LocallyOfFiniteType c]
    (hy : IsClosed ({y} : Set C)) :
    let : Algebra k A := stalkAlgebra c y
    Algebra.IsAlgebraic k (A ⧸ IsLocalRing.maximalIdeal A) := by
  intro kA
  let B := A ⧸ IsLocalRing.maximalIdeal A
  have : IsClosedImmersion (C.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsFinite (C.fromSpecResidueField y ≫ c) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  have h : C.fromSpecResidueField y ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    rw [Scheme.fromSpecResidueField, Category.assoc,
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra c y, ← Spec.map_comp]
    rfl
  have hInt : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k B))) :=
    h ▸ (inferInstance : IsIntegralHom (C.fromSpecResidueField y ≫ c))
  have : Algebra.IsIntegral k B :=
    ⟨IsIntegralHom.SpecMap_iff.mp hInt⟩
  infer_instance

end AlgebraicGeometry.Scheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k κ))
local notation "Z" => pullback c b
local notation "a" => pullback.fst c b
local notation "d" => pullback.snd c b

/-- The actual prime in the tensor stalk chart is the kernel of evaluation at
the chosen rational point. On the original stalk, evaluation is the given
point's stalk pullback, and on the new constants it is the identity. -/
theorem exists_constantPullback_stalkTensorPrime_eval
    (s : Spec (.of κ) ⟶ Z) (hs : s ≫ d = 𝟙 _) :
    let z := s (IsLocalRing.closedPoint κ)
    let y := a z
    let A := C.presheaf.stalk y
    let : Algebra k A := stalkAlgebra c y
    let B := A ⊗[k] κ
    ∃ (P : Ideal B) (_ : P.IsPrime)
      (w : (Z).presheaf.stalk z ≃+* Localization.AtPrime P) (r : B →+* κ),
      RingHom.ker r = P ∧
      (∀ a₀ : A, r (algebraMap A B a₀) =
        (stalkClosedPointTo s).hom (((a).stalkMap z).hom a₀)) ∧
      (∀ t : κ, r ((1 : A) ⊗ₜ[k] t) = t) ∧
      (∀ a₀ : A, w (((a).stalkMap z).hom a₀) =
        algebraMap B (Localization.AtPrime P) (algebraMap A B a₀)) ∧
      (∀ t : κ, w (stalkAlgebraMap d z t) =
        algebraMap B (Localization.AtPrime P) ((1 : A) ⊗ₜ[k] t)) := by
  intro z y A kA B
  obtain ⟨P, hP, w, _, hA, hκ⟩ :=
    exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd C c κ z
  change Ideal B at P
  have : P.IsPrime := hP
  let T := Localization.AtPrime P
  let f : T →+* κ := (stalkClosedPointTo s).hom.comp w.symm.toRingHom
  let r := f.comp (algebraMap B T)
  have : IsLocalHom w.symm.toRingHom :=
    isLocalHom_of_leftInverse w.toRingHom (fun t => w.apply_symm_apply t)
  have : IsLocalHom f := inferInstanceAs
    (IsLocalHom ((stalkClosedPointTo s).hom.comp w.symm.toRingHom))
  have hker : RingHom.ker f = IsLocalRing.maximalIdeal T := by
    change (⊥ : Ideal κ).comap f = _
    rw [← IsLocalRing.maximalIdeal_eq_bot (R := κ), IsLocalRing.maximalIdeal_comap f]
  refine ⟨P, hP, w, r, ?_, ?_, ?_, hA, hκ⟩
  · change (RingHom.ker f).comap (algebraMap B T) = P
    rw [hker]
    exact IsLocalization.AtPrime.under_maximalIdeal T P
  · intro x
    change f (algebraMap B T (x ⊗ₜ[k] (1 : κ))) = _
    exact (congrArg f (hA x).symm).trans
      (congrArg (stalkClosedPointTo s).hom (w.symm_apply_apply _))
  · intro t
    change f (algebraMap B T ((1 : A) ⊗ₜ[k] t)) = t
    exact (congrArg f (hκ t).symm).trans
      ((congrArg (stalkClosedPointTo s).hom (w.symm_apply_apply (stalkAlgebraMap d z t))).trans
        (congrArg (fun g : CommRingCat.of κ ⟶ CommRingCat.of κ => g.hom t)
          (rationalPoint_stalkClosedPointTo_comp d s hs)))

end AlgebraicGeometry.Scheme
