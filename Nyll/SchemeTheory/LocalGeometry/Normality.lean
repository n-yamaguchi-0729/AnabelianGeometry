/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Tactic.Ring
public import Mathlib.Util.WithWeakNamespace
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Valuation.ValuationRing
import Nyll.SchemeTheory.Divisors.EtaleIrreducibleComponents
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.RingTheory.DiscreteValuationRing.Abhyankar.UniformizerPowerSmoothness
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion

/-!
# Normality, birational stalks and open immersions
-/

@[expose] public section

section

namespace AbelianVarieties
namespace NOSProofs
namespace DVRStalkIsomorphisms
universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

namespace G3s

theorem exists_frac {G : Scheme.{u}} [IsIntegral G] (y z : G) (hy : y = genericPoint G) (h : y ⤳ z)
    (k : G.presheaf.stalk y) :
    ∃ r s : G.presheaf.stalk z, s ≠ 0 ∧ k * G.presheaf.stalkSpecializes h s =
        G.presheaf.stalkSpecializes h r := by
  subst hy
  obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (G.presheaf.stalk z)) k
  exact ⟨r, s, nonZeroDivisors.ne_zero s.property, hrs ▸ IsLocalization.mk'_spec _ _ _⟩

theorem main {Γ G : Scheme.{u}} [IsIntegral Γ] [IsIntegral G] (π : Γ ⟶ G)
    (hgen : π.base (genericPoint Γ) = genericPoint G)
    (hbir : IsIso (π.stalkMap (genericPoint Γ)))
    (γ : Γ) [IsDiscreteValuationRing (G.presheaf.stalk (π.base γ))] :
    IsIso (π.stalkMap γ) := by
  let R := G.presheaf.stalk (π.base γ)
  let A := Γ.presheaf.stalk γ
  let K := G.functionField
  have hξγ : genericPoint Γ ⤳ γ := genericPoint_specializes γ
  let v : G.presheaf.stalk (π.base (genericPoint Γ)) ≅ K :=
    G.presheaf.stalkCongr (Inseparable.of_eq hgen)
  let e : Γ.functionField ≅ K := (asIso (π.stalkMap (genericPoint Γ))).symm ≪≫ v
  have hcomp : (π.stalkMap γ ≫ Γ.presheaf.stalkSpecializes hξγ) ≫ e.hom =
      G.presheaf.stalkSpecializes (genericPoint_specializes (π.base γ)) := by
    rw [← π.stalkSpecializes_stalkMap (genericPoint Γ) γ hξγ, Category.assoc]
    change G.presheaf.stalkSpecializes (π.base.hom.map_specializes hξγ) ≫
      π.stalkMap (genericPoint Γ) ≫ inv (π.stalkMap (genericPoint Γ)) ≫ v.hom = _
    rw [IsIso.hom_inv_id_assoc]
    change G.presheaf.stalkSpecializes (π.base.hom.map_specializes hξγ) ≫
      G.presheaf.stalkSpecializes (specializes_of_eq hgen.symm) = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  let : Algebra R A := (π.stalkMap γ).hom.toAlgebra
  let : Algebra A K := (Γ.presheaf.stalkSpecializes hξγ ≫ e.hom).hom.toAlgebra
  have : IsLocalHom (algebraMap R A) := inferInstanceAs (IsLocalHom (π.stalkMap γ).hom)
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' <| by
    change (G.presheaf.stalkSpecializes (genericPoint_specializes (π.base γ))).hom =
      (π.stalkMap γ ≫ Γ.presheaf.stalkSpecializes hξγ ≫ e.hom).hom
    rw [← Category.assoc, hcomp]
  have hAK : Function.Injective (algebraMap A K) := by
    change Function.Injective (fun a : A => e.hom (algebraMap A Γ.functionField a))
    exact (ConcreteCategory.bijective_of_isIso e.hom).injective.comp
      (IsFractionRing.injective A Γ.functionField)
  have hinj : Function.Injective (algebraMap R A) := by
    have hcomp : Function.Injective (algebraMap A K ∘ algebraMap R A) := by
      simpa only [Function.comp_def,
        ← IsScalarTower.algebraMap_apply] using IsFractionRing.injective R K
    exact hcomp.of_comp
  have hsurj := IsDiscreteValuationRing.surjective_of_isLocalHom_of_isFractionRing R A K hAK
  exact (ConcreteCategory.isIso_iff_bijective (π.stalkMap γ)).mpr ⟨hinj, hsurj⟩

end G3s

theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_isIso_stalkMap_genericPoint
    {Γ G : Scheme.{u}} [IsIntegral Γ] [IsIntegral G] (π : Γ ⟶ G)
    (hgen : π.base (genericPoint Γ) = genericPoint G)
    (hbir : IsIso (π.stalkMap (genericPoint Γ)))
    (γ : Γ)
    [IsDiscreteValuationRing (G.presheaf.stalk (π.base γ))] :
    IsIso (π.stalkMap γ) :=
  G3s.main π hgen hbir γ

end DVRStalkIsomorphisms
end NOSProofs
end AbelianVarieties
end

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

universe u

/-- A dense immersion into a reduced scheme has no closed equations
in the open subscheme given by its coborder. -/
private lemma openOfDenseImmersion {U Z : Scheme.{u}} (i : U ⟶ Z)
    [IsImmersion i] [IsDominant i] [IsReduced Z] : IsOpenImmersion i := by
  have : IsDominant (i.liftCoborder ≫ i.coborderRange.ι) := by
    rw [Scheme.Hom.liftCoborder_ι]
    infer_instance
  have : IsDominant i.liftCoborder :=
    IsDominant.of_comp_of_isOpenImmersion i.liftCoborder i.coborderRange.ι
  have : Surjective i.liftCoborder :=
    surjective_of_isDominant_of_isClosed_range _ i.liftCoborder.isClosedEmbedding.isClosed_range
  have : IsIso i.liftCoborder := isIso_of_isClosedImmersion_of_surjective _
  rw [← i.liftCoborder_ι]
  infer_instance

/-- A dense open chart shared by the source and target makes an integral
morphism birational. Normality then settles the integral factor. -/
private lemma integralPartIso {U Z W : Scheme.{u}} [IsReduced Z] [IsIntegral W] [IsNormal W]
    (g : Z ⟶ W) [IsIntegralHom g] (i : U ⟶ Z)
    [IsDominant i] [IsOpenImmersion (i ≫ g)] [IsDominant (i ≫ g)] : IsIso g := by
  have : IsImmersion i := IsImmersion.of_comp i g
  have : IsOpenImmersion i := openOfDenseImmersion i
  have : Nonempty U := by
    have hn : (Set.range (i ≫ g)).Nonempty := closure_nonempty_iff.mp
      ⟨genericPoint W, (i ≫ g).denseRange (genericPoint W)⟩
    obtain ⟨_, u, _⟩ := hn
    exact ⟨u⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion (i ≫ g)
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← i.denseRange.closure_eq]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ U).image i i.continuous.continuousOn).closure
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  have : IsDominant g := IsDominant.of_comp i g
  have : Surjective g := surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range
  have : IsIso (g.stalkMap (genericPoint Z)) := by
    rw [← genericPoint_eq_of_isOpenImmersion i]
    have h : IsIso ((i ≫ g).stalkMap (genericPoint U)) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h
    exact (isIso_comp_right_iff _ _).mp h
  exact isIso_of_isIntegralHom_of_isBirational_of_isNormal g
    (isBirational_of_isIso_stalkMap_genericPoint g)

private lemma integralPartIsoOnComponents {U Z Y : Scheme.{u}} [IsReduced Z]
    [IsLocallyNoetherian Y] [IsNormal Y] (g : Z ⟶ Y) [IsIntegralHom g] (i : U ⟶ Z)
    [hi : IsDominant i] [ho : IsOpenImmersion (i ≫ g)] [hd : IsDominant (i ≫ g)] : IsIso g := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme.{u})
  intro y
  let W : Y.Opens := ⟨irreducibleComponent y,
    Scheme.isOpen_irreducibleComponent_of_isDomain_stalk Y
      (fun z => (inferInstance : IsNormal Y).stalk_isDomain z)
      _ (irreducibleComponent_mem_irreducibleComponents y)⟩
  have : IrreducibleSpace (W : Scheme.{u}) :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  have : IsIntegral (W : Scheme.{u}) := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsDominant (i ∣_ g ⁻¹ᵁ W) := IsZariskiLocalAtTarget.restrict hi _
  have h₁ := IsZariskiLocalAtTarget.restrict ho W
  have h₂ := IsZariskiLocalAtTarget.restrict hd W
  rw [morphismRestrict_comp] at h₁ h₂
  have : IsOpenImmersion ((i ∣_ g ⁻¹ᵁ W) ≫ (g ∣_ W)) := h₁
  have : IsDominant ((i ∣_ g ⁻¹ᵁ W) ≫ (g ∣_ W)) := h₂
  exact ⟨W, mem_irreducibleComponent, integralPartIso (g ∣_ W) (i ∣_ g ⁻¹ᵁ W)⟩

theorem isOpenImmersion_of_locallyQuasiFinite_of_isIntegrallyClosed_stalk_of_denseRange
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsReduced X] [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : Y.Opens) (hV : Dense (V : Set Y))
    (s : (V : Scheme.{u}) ⟶ X) (hs : s ≫ f = V.ι) (hsd : DenseRange s.base) :
    IsOpenImmersion f := by
  have : IsNormal Y := ⟨fun y => (hY y).1, fun y => (hY y).2⟩
  let i := s ≫ f.toNormalization
  have : IsDominant s := (isDominant_iff s).mpr hsd
  have : IsDominant i := inferInstance
  have hi : i ≫ f.fromNormalization = V.ι := by
    rw [show i = s ≫ f.toNormalization from rfl, Category.assoc,
      Scheme.Hom.toNormalization_fromNormalization, hs]
  have : IsOpenImmersion (i ≫ f.fromNormalization) := by rw [hi]; infer_instance
  have : IsDominant (i ≫ f.fromNormalization) := by rw [hi]; exact Opens.isDominant_ι hV
  have : IsIso f.fromNormalization := integralPartIsoOnComponents f.fromNormalization i
  rw [← f.toNormalization_fromNormalization]
  infer_instance

end AlgebraicGeometry
