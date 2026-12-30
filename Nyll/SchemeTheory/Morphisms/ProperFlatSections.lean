/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UnitSpreading
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UniversalDirectImage
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.GeometricFibresDirectImage

/-!
# Constants on proper flat schemes over a local ring

Spreading the unit from the closed fibre gives a denominator outside the
maximal ideal. It is a unit, so the comparison already holds over the base.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

private theorem bijective_of_unit_denominator {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {a : R} (ha : IsUnit a)
    (hk : ∀ r, f r = 0 → ∃ n : ℕ, a ^ n * r = 0)
    (hs : ∀ s, ∃ (r : R) (n : ℕ), f r = f (a ^ n) * s) : Function.Bijective f := by
  constructor
  · intro x y h
    obtain ⟨n, hn⟩ := hk (x - y) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp ((ha.pow n).mul_left_cancel (hn.trans (mul_zero _).symm))
  · intro s
    obtain ⟨r, n, hr⟩ := hs s
    obtain ⟨u, hu⟩ := ha.pow n
    refine ⟨↑u⁻¹ * r, ?_⟩
    rw [map_mul, hr, ← hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- Bijectivity on the closed fibre suffices for a proper flat family of finite presentation. -/
theorem bijective_appTop_of_isProper_of_flat_of_locallyOfFinitePresentation_of_isLocalRing
    {X : Scheme.{u}} {A : CommRingCat.{u}} [IsLocalRing A]
    (p : X ⟶ Spec A) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (h : Function.Bijective (pullback.snd p (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))))).appTop) :
    Function.Bijective p.appTop := by
  let m := IsLocalRing.maximalIdeal A
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
  let α := CommRingCat.ofHom (algebraMap (A ⧸ m) m.ResidueField)
  have : IsIso α := (ConcreteCategory.isIso_iff_bijective α).mpr
    (Ideal.bijective_algebraMap_quotient_residueField m)
  let e := Spec.map α
  let g := pullback.snd p q ≫ inv e
  have hq : e ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) := by
    dsimp only [e, α, q]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun ψ : A →+* m.ResidueField => Spec.map (CommRingCat.ofHom ψ))
      (IsScalarTower.algebraMap_eq A (A ⧸ m) m.ResidueField).symm
  have sq : IsPullback (𝟙 _) g (pullback.snd p q) e :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, show g = pullback.snd p q ≫ inv e from rfl,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  have hs := sq.paste_horiz (IsPullback.of_hasPullback p q)
  rw [hq] at hs
  have hg : Function.Bijective g.appTop := by
    dsimp only [g]
    rw [Scheme.Hom.comp_appTop]
    have : IsIso (inv e).appTop := inferInstanceAs (IsIso (Scheme.Γ.map (inv e).op))
    exact h.comp (ConcreteCategory.bijective_of_isIso (inv e).appTop)
  have hf : Function.Bijective (Stacks.Cech.globalRingHom g).hom :=
    hg.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of m.ResidueField)).inv)
  obtain ⟨a, ha, hk, hu⟩ :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_unit_bijective p m hs hf
  have hb := bijective_of_unit_denominator (Stacks.Cech.globalRingHom p).hom
    (IsLocalRing.notMem_maximalIdeal.mp ha) hk hu
  exact (Function.Bijective.of_comp_iff p.appTop
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)).mp hb

/-- The Noetherian local case follows because finite type implies finite presentation. -/
theorem bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing
    {X : Scheme.{u}} {A : CommRingCat.{u}} [IsNoetherianRing A] [IsLocalRing A]
    (p : X ⟶ Spec A) [IsProper p] [Flat p]
    (h : Function.Bijective (pullback.snd p (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))))).appTop) :
    Function.Bijective p.appTop := by
  have : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact bijective_appTop_of_isProper_of_flat_of_locallyOfFinitePresentation_of_isLocalRing p h

/-- The same closed-fibre criterion over a complete Noetherian local ring. -/
theorem bijective_appTop_of_isProper_of_flat_of_isAdicComplete
    {X : Scheme.{u}} {A : CommRingCat.{u}} [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (p : X ⟶ Spec A) [IsProper p] [Flat p]
    (h : Function.Bijective (pullback.snd p (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))))).appTop) :
    Function.Bijective p.appTop :=
  bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing p h

/-- Stacks 0E62 gives an isomorphism of sheaves from the fibrewise criterion. -/
theorem bijective_app_of_isProper_of_flat_of_forall_bijective_appTop_fiberToSpecResidueField
    {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (h : ∀ b : B, Function.Bijective (p.fiberToSpecResidueField b).appTop) (U : B.Opens) :
    Function.Bijective (p.app U) := by
  have hc : IsIso p.c :=
    (Stacks.AlgebraicGeometry.ProperFlatStructureSheafSplitting.properFlat_structureSheaf_splitting
      p (FinitePresentation.mk inferInstance inferInstance inferInstance)
      (fun b => (h b).comp
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (B.residueField b)).inv))).1.1
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    ((Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_app p).mp hc U)

/-- Stacks 0E0L specializes the unit isomorphism to reduced connected geometric fibres. -/
theorem bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
    {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [GeometricallyReduced p] [GeometricallyConnected p] (U : B.Opens) :
    Function.Bijective (p.app U) := by
  have hc := (Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.isIso_c_and_isIso_c_of_isPullback
    p).1
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    ((Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_app p).mp hc U)

end AlgebraicGeometry
