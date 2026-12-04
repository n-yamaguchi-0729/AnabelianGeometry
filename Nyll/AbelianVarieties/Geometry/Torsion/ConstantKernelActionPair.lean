/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Quotients.Descent
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # The action kernel of a finite flat constant quotient -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.QuotientGroupLaw.Laws

universe u

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantKernel

variable {R : Type u} [CommRing R] {A H N : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {g : H ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R f) (LH : RelativeGroupLaw R g)
  (i : N ⟶ A) [hiClosed : IsClosedImmersion i] (LN : RelativeGroupLaw R (i ≫ f))
  (hi : LN.IsHom L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
  (π : SchemeHomOver f g) (hπ : L.IsHom LH π)

include hiClosed hi hπ in
/-- In particular for the constant quotient of the multiplication kernel, the
actual identity kernel action gives the two projections of the kernel pair. -/
theorem isPullback_action_constantQuotient
    (hker : ∀ {T : Scheme.{u}} (w : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver w f),
      NeronModelInfra.schemeHomOverComp x π = LH.one w ↔
      ∃ y : SchemeHomOver w (i ≫ f),
        NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    IsPullback (pullback.snd (i ≫ f) f) (L.action i) π.1 π.1 := by
  classical
  let s := pullback.snd (i ≫ f) f
  let a := L.action i
  let t₀ := RelativeGroupLaw.actionSource f i
  have hx : NeronModelInfra.schemeHomOverComp (L.actionFstPoint i) π = LH.one t₀ :=
    (hker t₀ (L.actionFstPoint i)).mpr
      ⟨⟨pullback.fst (i ≫ f) f, pullback.condition⟩, rfl⟩
  have hact := hπ t₀ (L.actionFstPoint i) (L.actionSndPoint i)
  rw [hx, LH.one_mul] at hact
  have h : s ≫ π.1 = a ≫ π.1 := (congrArg Subtype.val hact).symm
  obtain ⟨_, _, hmono, _⟩ := L.action_shear_and_equivalence_of_isClosedImmersion i LN hi
  let t (c : PullbackCone π.1 π.1) := c.fst ≫ f
  have ht (c : PullbackCone π.1 π.1) : c.snd ≫ f = t c := by
    calc
      c.snd ≫ f = (c.snd ≫ π.1) ≫ g := by rw [Category.assoc, π.2]
      _ = (c.fst ≫ π.1) ≫ g := by rw [c.condition]
      _ = t c := by rw [Category.assoc, π.2]
  let x (c : PullbackCone π.1 π.1) : SchemeHomOver (t c) f := ⟨c.fst, rfl⟩
  let y (c : PullbackCone π.1 π.1) : SchemeHomOver (t c) f := ⟨c.snd, ht c⟩
  let z (c : PullbackCone π.1 π.1) := L.mul (t c) (y c) (L.inv (t c) (x c))
  have hz (c : PullbackCone π.1 π.1) :
      NeronModelInfra.schemeHomOverComp (z c) π = LH.one (t c) := by
    have hxy : NeronModelInfra.schemeHomOverComp (x c) π =
        NeronModelInfra.schemeHomOverComp (y c) π := Subtype.ext c.condition
    change NeronModelInfra.schemeHomOverComp (L.mul (t c) (y c) (L.inv (t c) (x c))) π = _
    rw [hπ.mul, hπ.inv, hxy, LH.mul_inv_cancel]
  let zN (c : PullbackCone π.1 π.1) := Classical.choose ((hker (t c) (z c)).mp (hz c))
  have hN (c : PullbackCone π.1 π.1) : (zN c).1 ≫ i = (z c).1 :=
    congrArg Subtype.val (Classical.choose_spec ((hker (t c) (z c)).mp (hz c)))
  let lift (c : PullbackCone π.1 π.1) := pt i (zN c).1 (x c).1 ((zN c).2.trans (x c).2.symm)
  have hfst (c : PullbackCone π.1 π.1) : lift c ≫ s = c.fst := pt_snd _ _ _ _
  have hsnd (c : PullbackCone π.1 π.1) : lift c ≫ a = c.snd := by
    have hh := comp_action_pt L i (t c) (zN c).1 (x c) (zN c).2
      ((zN c).2.trans (x c).2.symm)
    have he : (⟨(zN c).1 ≫ i, (Category.assoc _ _ _).trans (zN c).2⟩ :
        SchemeHomOver (t c) f) = z c := Subtype.ext (hN c)
    change lift c ≫ a = c.snd
    refine hh.trans ?_
    rw [he]
    change (L.mul (t c) (L.mul (t c) (y c) (L.inv (t c) (x c))) (x c)).1 = (y c).1
    rw [L.mul_assoc, L.inv_mul_cancel, L.mul_one]
  refine IsPullback.of_isLimit' ⟨h⟩ (PullbackCone.IsLimit.mk h lift hfst hsnd ?_)
  intro c v hv₁ hv₂
  exact hmono v (lift c) (hv₁.trans (hfst c).symm) (hv₂.trans (hsnd c).symm)

include hπ in
/-- The kernel of the finite flat quotient of the multiplication kernel is a
finite flat closed subgroup, and its translation action is the quotient's
actual kernel pair. -/
theorem exists_finiteFlat_constantQuotient_kernel [IsSeparated g] [IsFinite π.1]
    [Flat π.1] [LocallyOfFinitePresentation π.1] :
    ∃ (K : Scheme.{u}) (j : K ⟶ A),
      IsClosedImmersion j ∧ IsFinite (j ≫ f) ∧ Flat (j ≫ f) ∧
      LocallyOfFinitePresentation (j ≫ f) ∧
      IsPullback (pullback.snd (j ≫ f) f) (L.action j) π.1 π.1 ∧
      ∃ LK : RelativeGroupLaw R (j ≫ f),
        LK.IsHom L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) := by
  let S := Spec (CommRingCat.of R)
  let e := (LH.one (𝟙 S)).1
  let φ : Fin 2 → SchemeHomOver f g := fun _ => π
  let K := LH.kerPair φ
  let j : K ⟶ A := LH.kerPairι φ
  let LK : RelativeGroupLaw R (j ≫ f) := L.kerPairLaw LH φ (fun _ => hπ)
  have hhom : LK.IsHom L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) :=
    L.kerPairι_isHom LH φ (fun _ => hπ)
  have hclosed : IsClosedImmersion j := LH.kerPairι_isClosedImmersion φ
  have : IsClosedImmersion e := LH.isClosedImmersion_one
  let m := pullback.fst π.1 e
  let p := pullback.snd π.1 e
  have : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (pullback.fst π.1 e))
  have : IsFinite p := inferInstanceAs (IsFinite (pullback.snd π.1 e))
  have : Flat p := inferInstanceAs (Flat (pullback.snd π.1 e))
  have : LocallyOfFinitePresentation p :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd π.1 e))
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
    isPullback_action_constantQuotient L LH j (hiClosed := hclosed) LK hhom π hπ hker, LK, hhom⟩

end GoodReductionJacobian.RelativeGroupLaw.ConstantKernel
