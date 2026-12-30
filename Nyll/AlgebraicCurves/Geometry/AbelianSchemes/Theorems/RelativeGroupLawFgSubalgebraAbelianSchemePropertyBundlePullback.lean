/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricallyConnectedFgSubalgebra
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFgSubalgebraRelativeGroupLawPullbackSnd
public import Nyll.SchemeTheory.Descent.FgSubalgebraProperFlatPullback
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! # A finite coefficient model of an abelian scheme

Descend the smooth proper scheme first. The image of the original base is
dense in the coefficient spectrum, so connectedness already holds on this
model. A single further extension suffices to descend the group operations.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

/-- Identify the point groups before descending the operations on a chosen pullback. -/
private theorem changePresentation {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)} (L : RelativeGroupLaw R f)
    (e : X ≅ Y) (w : e.hom ≫ g = f) :
    ∃ H : RelativeGroupLaw R g, (L.IsCommutative → H.IsCommutative) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
        (L.mul t x y).val ≫ e.hom =
          (H.mul t ⟨x.val ≫ e.hom, by rw [Category.assoc, w, x.property]⟩
            ⟨y.val ≫ e.hom, by rw [Category.assoc, w, y.property]⟩).val := by
  have v : e.inv ≫ f = g := by rw [← w, e.inv_hom_id_assoc]
  let E {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) : SchemeHomOver t g ≃ SchemeHomOver t f :=
    { toFun := fun x => ⟨x.val ≫ e.inv, by rw [Category.assoc, v, x.property]⟩
      invFun := fun x => ⟨x.val ≫ e.hom, by rw [Category.assoc, w, x.property]⟩
      left_inv := fun x => Subtype.ext (by
        change (x.val ≫ e.inv) ≫ e.hom = x.val
        rw [Category.assoc, e.inv_hom_id, Category.comp_id])
      right_inv := fun x => Subtype.ext (by
        change (x.val ≫ e.hom) ≫ e.inv = x.val
        rw [Category.assoc, e.hom_inv_id, Category.comp_id]) }
  let groups (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) : Group (SchemeHomOver t g) :=
    let : Group (SchemeHomOver t f) := L.pointGroup t
    (E t).group
  let H : RelativeGroupLaw R g := ofPointGroups groups fun t t' ψ hψ x y => by
    have natural (z : SchemeHomOver t g) :
        E t' (GoodReductionJacobian.schemeHomOverComp ψ hψ z) =
          GoodReductionJacobian.schemeHomOverComp ψ hψ (E t z) :=
      Subtype.ext (Category.assoc ψ z.val e.inv)
    apply (E t').injective
    change E t' (GoodReductionJacobian.schemeHomOverComp ψ hψ
      ((E t).symm (L.mul t (E t x) (E t y)))) =
      E t' ((E t').symm (L.mul t'
        (E t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x))
        (E t' (GoodReductionJacobian.schemeHomOverComp ψ hψ y))))
    rw [natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, L.mul_natural, natural, natural]
  refine ⟨H, ?_, ?_⟩
  · intro hc T t x y
    exact congrArg (E t).symm (hc t (E t x) (E t y))
  · intro T t x y
    change ((E t).symm (L.mul t x y)).val =
      ((E t).symm (L.mul t (E t ((E t).symm x)) (E t ((E t).symm y)))).val
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The comparison with the original scheme preserves multiplication over every test scheme. -/
theorem exists_fg_subalgebra_abelianSchemePropertyBundle_isPullback_of_isNoetherianRing
    {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of A)} (L : RelativeGroupLaw A f)
    (hX : AbelianSchemePropertyBundle A f) (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (L₀ : RelativeGroupLaw ↥T f₀) (π : X
        ⟶ X₀)
        (hπ : IsPullback π f f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A)))),
        AbelianSchemePropertyBundle ↥T f₀ ∧ GeometricallyConnected f₀ ∧ (L.IsCommutative →
          L₀.IsCommutative) ∧
        ∀ {T' : Scheme.{u}} (t : T' ⟶ Spec (CommRingCat.of A)) (x y : SchemeHomOver t f),
          (L.mul t x y).val ≫ π =
            (L₀.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T A)))
              ⟨x.val ≫ π, by rw [Category.assoc, hπ.w, ← Category.assoc, x.property]⟩
              ⟨y.val ≫ π, by rw [Category.assoc, hπ.w, ← Category.assoc, y.property]⟩).val := by
  have : Smooth f := hX.smooth
  have : IsProper f := hX.proper
  obtain ⟨B, fg, _, _, g, _, proper, smooth, sq⟩ :=
    ProperSmoothFinitePresentationDescent (A₀ := A₀) f s
  have : MorphismProperty.RespectsIso (@GeometricallyConnected : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : GeometricallyConnected (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap B A)))) :=
    (property_pullback_snd_iff (P := @GeometricallyConnected) sq).mpr
      hX.geometricallyConnected_of_commRing
  have : GeometricallyConnected g :=
    GeometricallyConnected.of_injective_coefficient_baseChange (A := A) (R := B)
      Subtype.val_injective g
  obtain ⟨H, comm, compat⟩ := changePresentation L sq.isoPullback sq.isoPullback_hom_snd
  obtain ⟨T, fgT, contains, G, c, iso, over, _, product, commT⟩ :=
    exists_fg_subalgebra_relativeGroupLaw_pullback_snd_of_locallyOfFinitePresentation
      (A₀ := B) g H s
  have finite : Algebra.FiniteType A₀ T :=
    Algebra.FiniteType.trans ((Subalgebra.fg_iff_finiteType B).mp fg)
      ((Subalgebra.fg_iff_finiteType T).mp fgT)
  let a := Spec.map (CommRingCat.ofHom (algebraMap B T))
  let b := Spec.map (CommRingCat.ofHom (algebraMap T A))
  let h := pullback.snd g a
  let u := sq.isoPullback.hom ≫ c
  have hu : u ≫ pullback.snd h b = f := by
    unfold u
    rw [Category.assoc, over, sq.isoPullback_hom_snd]
  have cart : IsPullback (u ≫ pullback.fst h b) f h b := by
    have left : IsPullback u f (pullback.snd h b) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [hu, Category.comp_id]⟩
    simpa only [Category.id_comp] using left.paste_horiz (IsPullback.of_hasPullback h b)
  have hconn : GeometricallyConnected h :=
    inferInstanceAs (GeometricallyConnected (pullback.snd g a))
  have bundle : AbelianSchemePropertyBundle T h :=
    ⟨⟨inferInstance, inferInstance, fun p => h.isConnected_preimage_singleton p⟩, ⟨G⟩⟩
  refine ⟨T.restrictScalars A₀, (Subalgebra.fg_iff_finiteType _).mpr finite, contains,
    _, h, G, _, cart, bundle, hconn, fun hc => commT (comm hc), ?_⟩
  intro Z t x y
  have eq := product t
    ⟨x.val ≫ sq.isoPullback.hom, by rw [Category.assoc, sq.isoPullback_hom_snd, x.property]⟩
    ⟨y.val ≫ sq.isoPullback.hom, by rw [Category.assoc, sq.isoPullback_hom_snd, y.property]⟩
  change (L.mul t x y).val ≫ (sq.isoPullback.hom ≫ c) ≫ pullback.fst h b = _
  rw [← Category.assoc, ← Category.assoc, compat, eq, G.inverseImage_mul_fst]
  apply G.mul_val_congr
  · simp only [baseChangePointToBase_coe, u, h, a, b, Category.assoc]
  · simp only [baseChangePointToBase_coe, u, h, a, b, Category.assoc]

end GoodReductionJacobian.RelativeGroupLaw
