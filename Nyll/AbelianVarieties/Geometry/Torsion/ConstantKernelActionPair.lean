/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

/-! # The action kernel of a finite flat constant quotient -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantKernel

variable {R : Type u} [CommRing R] {A H N : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {g : H ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R f) (LH : RelativeGroupLaw R g)
  (i : N ⟶ A) [hiClosed : IsClosedImmersion i] (LN : RelativeGroupLaw R (i ≫ f))
  (_hi : LN.IsHom L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
  (π : SchemeHomOver f g) (hπ : L.IsHom LH π)

include hiClosed hπ in
/-- In particular for the constant quotient of the multiplication kernel, the
actual identity kernel action gives the two projections of the kernel pair. -/
theorem isPullback_action_constantQuotient
    (hker : ∀ {T : Scheme.{u}} (w : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver w f),
      NeronModelInfra.schemeHomOverComp x π = LH.one w ↔
      ∃ y : SchemeHomOver w (i ≫ f),
        NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    IsPullback (pullback.snd (i ≫ f) f) (L.action i) π.val π.val :=
  (L.isPullback_action_of_comp_eq_one_iff R f i g LH π hπ hker).flip

include hπ in
/-- The kernel of the finite flat quotient of the multiplication kernel is a
finite flat closed subgroup, and its translation action is the quotient's
actual kernel pair. -/
theorem exists_finiteFlat_constantQuotient_kernel [IsSeparated g] [IsFinite π.val]
    [Flat π.val] [LocallyOfFinitePresentation π.val] :
    ∃ (K : Scheme.{u}) (j : K ⟶ A),
      IsClosedImmersion j ∧ IsFinite (j ≫ f) ∧ Flat (j ≫ f) ∧
      LocallyOfFinitePresentation (j ≫ f) ∧
      IsPullback (pullback.snd (j ≫ f) f) (L.action j) π.val π.val ∧
      ∃ LK : RelativeGroupLaw R (j ≫ f),
        LK.IsHom L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) := by
  let S := Spec (CommRingCat.of R)
  let e := (LH.one (𝟙 S)).val
  let φ : Fin 2 → SchemeHomOver f g := fun _ => π
  let K := LH.kerPair φ
  let j : K ⟶ A := LH.kerPairι φ
  let LK : RelativeGroupLaw R (j ≫ f) := L.kerPairLaw LH φ (fun _ => hπ)
  have hhom : LK.IsHom L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) :=
    L.kerPairι_isHom LH φ (fun _ => hπ)
  have hclosed : IsClosedImmersion j := LH.kerPairι_isClosedImmersion φ
  have : IsClosedImmersion e := LH.isClosedImmersion_one
  let m := pullback.fst π.val e
  let p := pullback.snd π.val e
  have : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (pullback.fst π.val e))
  have : IsFinite p := inferInstanceAs (IsFinite (pullback.snd π.val e))
  have : Flat p := inferInstanceAs (Flat (pullback.snd π.val e))
  have : LocallyOfFinitePresentation p :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd π.val e))
  let d := pullback.fst m m
  have : IsIso d := inferInstanceAs (IsIso (pullback.fst m m))
  have hj : j ≫ f = d ≫ p := by
    change (d ≫ m) ≫ f = d ≫ p
    rw [Category.assoc]
    exact congrArg (d ≫ ·) (LH.kerLeg_snd_eq φ 0).symm
  have hfK : IsFinite (j ≫ f) := by rw [hj]; infer_instance
  have hflatK : Flat (j ≫ f) := by rw [hj]; infer_instance
  have hlfpK : LocallyOfFinitePresentation (j ≫ f) := by rw [hj]; infer_instance
  have hker {T : Scheme.{u}} (w : T ⟶ S) (x : SchemeHomOver w f) :
      NeronModelInfra.schemeHomOverComp x π = LH.one w ↔
      ∃ y : SchemeHomOver w (j ≫ f),
        NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) = x := by
    constructor
    · intro hx
      let y := (LH.kerPairPointEquiv φ w).symm ⟨x, fun _ => hx⟩
      exact ⟨y, Subtype.ext (LH.kerPairPointEquiv_symm_apply_coe φ w ⟨x, fun _ => hx⟩)⟩
    · rintro ⟨y, rfl⟩
      exact LH.kerPairι_mem φ y 0
  exact ⟨K, j, hclosed, hfK, hflatK, hlfpK,
    isPullback_action_constantQuotient L LH j (hiClosed := hclosed) π hπ hker, LK, hhom⟩

end GoodReductionJacobian.RelativeGroupLaw.ConstantKernel
