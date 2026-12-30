/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Fiber

/-! # Detecting properties on the fibres of the base

Use the slice pullback functor to act on the fibre. For a point of the
source, cancel the base-change square from its residue-field square.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry

/-- Restrict the given arrow of the slice to a residue field. -/
def schemeFibreEndo {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (s : S) :
    Limits.pullback f (S.fromSpecResidueField s)
      ⟶ Limits.pullback f (S.fromSpecResidueField s) :=
  (fibreRestrictAlong (S.fromSpecResidueField s) f f ⟨h, hcomm⟩).val

@[simp] theorem schemeFibreEndo_fst {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ h :=
  fibreRestrictAlong_coe_comp_fst (S.fromSpecResidueField s) f f ⟨h, hcomm⟩

@[simp] theorem schemeFibreEndo_snd {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
  fibreRestrictAlong_coe_comp_snd (S.fromSpecResidueField s) f f ⟨h, hcomm⟩

theorem isPullback_schemeFibreEndo {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    IsPullback (schemeFibreEndo f h hcomm s) (pullback.fst f (S.fromSpecResidueField s))
      (pullback.fst f (S.fromSpecResidueField s)) h :=
  fibreRestrictAlong_cartesian (S.fromSpecResidueField s) f f ⟨h, hcomm⟩

theorem surjective_of_forall_surjective_schemeFibreEndo
    {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (hfib : ∀ s : S, Surjective (schemeFibreEndo f h hcomm s)) : Surjective h := by
  constructor
  intro x
  let i := f.fiberι (f x)
  obtain ⟨a, e⟩ := (hfib (f x)).surj (f.asFiber x)
  have sq := isPullback_schemeFibreEndo f h hcomm (f x)
  exact ⟨i a, (congrArg (fun g : f.fiber (f x) ⟶ X => g a) sq.w.symm).trans
    ((congrArg i e).trans (f.fiberι_asFiber x))⟩

/-- Any property stable under pullback passes from a family of restricted arrows
to the arrows over individual residue fields. -/
theorem fiberProperty_of_forall_schemeFibreEndo
    {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hfib : ∀ s : S, P (schemeFibreEndo f h hcomm s)) (x : X) :
    P (h.fiberToSpecResidueField x) := by
  let i := f.fiberι (f x)
  let u := f.asFiberHom x
  let a := schemeFibreEndo f h hcomm (f x)
  have outer : IsPullback (h.fiberι x) (h.fiberToSpecResidueField x) h
      (X.fromSpecResidueField x) := IsPullback.of_hasPullback _ _
  have right : IsPullback i a h i := (isPullback_schemeFibreEndo f h hcomm (f x)).flip
  have eq : h.fiberι x ≫ h = (h.fiberToSpecResidueField x ≫ u) ≫ i := by
    rw [Category.assoc, show u ≫ i = X.fromSpecResidueField x from f.asFiberHom_fiberι x]
    exact outer.w
  let g := right.lift _ _ eq
  have left : IsPullback g (h.fiberToSpecResidueField x) a u := by
    refine IsPullback.of_right ?_ (right.lift_snd _ _ _) right
    have top : g ≫ i = h.fiberι x := right.lift_fst _ _ _
    erw [top, show u ≫ i = X.fromSpecResidueField x from f.asFiberHom_fiberι x]
    exact outer
  exact MorphismProperty.of_isPullback (P := P) left (hfib _)

theorem locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo
    {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (hfib : ∀ s : S, LocallyQuasiFinite (schemeFibreEndo f h hcomm s)) : LocallyQuasiFinite h :=
  LocallyQuasiFinite.of_fiberToSpecResidueField h
    (fiberProperty_of_forall_schemeFibreEndo f h hcomm (@LocallyQuasiFinite) hfib)

end AlgebraicGeometry

end
