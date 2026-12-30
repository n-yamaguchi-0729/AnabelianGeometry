/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv
public import Nyll.AlgebraicCurves.Geometry.Curves.BijectiveAppTopUniversallyClosed
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoTensorUnitSectionNeZero
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Field extension reflects triviality of a line bundle -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (𝒱 : X.TwoAffineOpenCover)
  (A : Type u) [Field A] [Algebra K A]

local notation "Y" => Limits.pullback c (Scheme.TwoAffineOpenCover.specMap K A)
local notation "p" => pullback.fst c (Scheme.TwoAffineOpenCover.specMap K A)
local notation "π" => pullback.snd c (Scheme.TwoAffineOpenCover.specMap K A)

include 𝒱 in
private theorem exists_section_ne_zero_of_pullback_iso_unit [Nonempty ↥Y]
    (L : X.Modules) (hL : IsInvertible L)
    (e : (Scheme.Modules.pullback p).obj L ≅ 𝟙_ (Y).Modules) :
    ∃ s : Γ(L, ⊤), s ≠ 0 := by
  let W := 𝒱.pullback c A
  obtain ⟨y⟩ := ‹Nonempty ↥Y›
  have : Nontrivial Γ(Y, ⊤) := ((Y).presheaf.germ ⊤ y trivial).hom.domain_nontrivial
  have : Nontrivial Γ((𝟙_ (Y).Modules : (Y).Modules), ⊤) :=
    inferInstanceAs (Nontrivial Γ(Y, ⊤))
  obtain ⟨b, -⟩ := W.exists_linearEquiv_sectionsOf_H0 π (𝟙_ (Y).Modules)
  have : Nontrivial (W.sectionsOf π (𝟙_ (Y).Modules)).H0 := b.symm.toEquiv.nontrivial
  obtain ⟨⟨e0⟩, -⟩ := W.sectionsOf_linearEquiv_of_moduleIso π e
  have : Nontrivial (W.sectionsOf π ((Scheme.Modules.pullback p).obj L)).H0 :=
    e0.toEquiv.nontrivial
  obtain ⟨-, -, he⟩ :=
    𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial c L hL.exists_trivialization A
  obtain ⟨eA⟩ := he inferInstance
  have : Nontrivial (𝒱.sectionsOf c L).H0 := by
    apply not_subsingleton_iff_nontrivial.mp
    intro h
    have hs : Subsingleton (A ⊗[K] (𝒱.sectionsOf c L).H0) :=
      (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right K A).mpr h
    exact not_subsingleton _ eA.injective.subsingleton
  obtain ⟨b0, -⟩ := 𝒱.exists_linearEquiv_sectionsOf_H0 c L
  have : Nontrivial Γ(L, ⊤) := b0.toEquiv.nontrivial
  exact exists_ne 0

include 𝒱 in
/-- A line bundle on a proper geometrically integral curve is trivial if
it becomes trivial over a field extension. Both the bundle and its dual
have nonzero sections by base change of zeroth cohomology. -/
theorem nonempty_iso_tensorUnit_of_fieldExtension [IsIntegral X] [IsProper c]
    [GeometricallyIntegral c] (L : X.Modules) (hL : IsInvertible L)
    (h : Nonempty ((Scheme.Modules.pullback p).obj L ≅ 𝟙_ (Y).Modules)) :
    Nonempty (L ≅ 𝟙_ X.Modules) := by
  have : IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) _ _ _ (IsPullback.of_hasPullback _ _)
  have : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  let : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper K c
  have hsigma : Function.Bijective ((c.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop)
  let kΓ := RingEquiv.ofBijective _ hsigma
  have hu (t : Γ(X, ⊤)) (ht : t ≠ 0) : IsUnit t := by
    have hne : kΓ.symm t ≠ 0 := by
      intro h0
      exact ht (kΓ.symm.injective (h0.trans (map_zero kΓ.symm).symm))
    rw [← kΓ.apply_symm_apply t]
    exact (isUnit_iff_ne_zero.mpr hne).map kΓ
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := hL.pullback_dual p
  let eu : Scheme.Modules.tensorDual (𝟙_ (Y).Modules) ≅ 𝟙_ (Y).Modules :=
    (λ_ _).symm ≪≫ (Scheme.Modules.IsInvertible.dual (Scheme.Modules.IsInvertible.unit Y)).2.some
  let ed : Scheme.Modules.tensorDual ((Scheme.Modules.pullback p).obj L) ≅ 𝟙_ (Y).Modules :=
    ((MonoidalClosed.internalHom (C := (Y).Modules)).mapIso e.symm.op).app (𝟙_ (Y).Modules) ≪≫ eu
  exact nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero hu L hL
    (exists_section_ne_zero_of_pullback_iso_unit c 𝒱 A L hL e)
    (exists_section_ne_zero_of_pullback_iso_unit c 𝒱 A _ hL.dual.1 (e' ≪≫ ed))

end AlgebraicGeometry.Scheme.Modules.IsInvertible
