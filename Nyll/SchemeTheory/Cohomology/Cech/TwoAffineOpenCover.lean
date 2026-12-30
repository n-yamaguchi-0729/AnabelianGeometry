/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

public import StacksFrontier.AlgebraicGeometry.Scheme.SectionsAlgebraOverBase
import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-!
# Restriction diagrams for pairs of opens

The section diagram exists without any affineness assumptions. Affineness
is needed to transport the geometric data along affine morphisms.
-/

@[expose] public noncomputable section

universe u

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Opposite

/-- A cover by two affine opens with affine intersection. -/
structure Scheme.TwoAffineOpenCover (X : Scheme.{u}) where
  /-- The first open. -/
  U0 : X.Opens
  /-- The second open. -/
  U1 : X.Opens
  /-- The first open is affine. -/
  isAffineOpen_U0 : IsAffineOpen U0
  /-- The second open is affine. -/
  isAffineOpen_U1 : IsAffineOpen U1
  /-- Together the opens cover the scheme. -/
  sup_eq_top : U0 ⊔ U1 = ⊤
  /-- The intersection is affine. -/
  isAffineOpen_inf : IsAffineOpen (U0 ⊓ U1)

namespace Scheme.TwoAffineOpenCover

theorem cover_ext {X : Scheme.{u}} {𝒱 𝒱' : X.TwoAffineOpenCover}
    (h0 : 𝒱.U0 = 𝒱'.U0) (h1 : 𝒱.U1 = 𝒱'.U1) : 𝒱 = 𝒱' := by
  obtain ⟨U, V, _, _, _, _⟩ := 𝒱
  obtain ⟨U', V', _, _, _, _⟩ := 𝒱'
  change U = U' at h0
  change V = V' at h1
  subst U' V'
  rfl

/-- The affine scheme morphism induced by the structure homomorphism. -/
abbrev specMap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Spec (.of A) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- The R-algebra structure on sections over U induced by the morphism c. -/
@[reducible] def algebraOfHom (c : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  (c.sectionsRingMap U).hom.toAlgebra

theorem algebraMap_algebraOfHom (c : X ⟶ Spec (.of R)) (U : X.Opens) (r : R) :
    (algebraOfHom c U).algebraMap r = (c.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of
      R)).inv.hom r) :=
  rfl

theorem specMap_algebraMap_eq_fromSpec_comp (c : X ⟶ Spec (.of R)) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom ((algebraOfHom c U).algebraMap)) = hU.fromSpec ≫ c := by
  have E := IsAffineOpen.SpecMap_appLE_fromSpec c (isAffineOpen_top (Spec (.of R))) hU
    (le_top : U ≤ c ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at E
  exact E

/-- Restriction of sections as an algebra map. -/
def restrictAlgHom (c : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    let := algebraOfHom c U
    let := algebraOfHom c V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  let := algebraOfHom c U
  let := algebraOfHom c V
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := c.sectionsRingMap_map_apply (homOfLE h).op }

/-- The two legs of restriction to any common subopen. -/
def restrictions (c : X ⟶ Spec (.of R)) {U V W : X.Opens} (i : W ≤ U) (j : W ≤ V) :
    TwoChartCech.Cover.{u, u} R :=
  let := algebraOfHom c U
  let := algebraOfHom c V
  let := algebraOfHom c W
  { A0 := Γ(X, U), A1 := Γ(X, V), A01 := Γ(X, W)
    ρ0 := restrictAlgHom c i, ρ1 := restrictAlgHom c j }

variable (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))

/-- The diagram of sections and restrictions for the two charts. -/
def cover : TwoChartCech.Cover.{u, u} R :=
  restrictions c (U := 𝒱.U0) (V := 𝒱.U1) (W := 𝒱.U0 ⊓ 𝒱.U1) inf_le_left inf_le_right

/-- The two-chart section data of the structure sheaf. -/
abbrev structureSheafSections : TwoChartCech.Sections (𝒱.cover c) := (𝒱.cover c).structureSheaf

/-- The two-chart section data for the line bundle glued by the unit t on the intersection. -/
abbrev lineBundleSections (t : (𝒱.cover c).A01ˣ) : TwoChartCech.Sections (𝒱.cover c) :=
  (𝒱.cover c).lineBundle t

theorem restrict_mem_H0 (s : Γ(X, ⊤)) :
    ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s,
      (X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s)
      ∈ (𝒱.structureSheafSections c).H0 := by
  apply ((𝒱.cover c).mem_H0_structureSheaf_iff _).mpr
  exact (res_trans (le_top : 𝒱.U0 ≤ ⊤) (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0) s).trans
    (res_trans (le_top : 𝒱.U1 ≤ ⊤) (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1) s).symm

/-- Send a global section to its compatible pair of restrictions. -/
def toH0 :
    let := algebraOfHom c ⊤
    Γ(X, ⊤) →ₗ[R] (𝒱.structureSheafSections c).H0 :=
  let := algebraOfHom c ⊤
  let := algebraOfHom c 𝒱.U0
  let := algebraOfHom c 𝒱.U1
  let left := restrictAlgHom c (le_top : 𝒱.U0 ≤ ⊤)
  let right := restrictAlgHom c (le_top : 𝒱.U1 ≤ ⊤)
  (left.toLinearMap.prod right.toLinearMap).codRestrict _ (𝒱.restrict_mem_H0 c)

theorem toH0_apply_coe (s : Γ(X, ⊤)) :
    let := algebraOfHom c ⊤
    ((𝒱.toH0 c s : (𝒱.structureSheafSections c).M0 × (𝒱.structureSheafSections c).M1)) =
      ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom s,
        (X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom s) := rfl

/-- An affine inverse image preserves the affine intersection as well. -/
def inverseImage {Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] : Y.TwoAffineOpenCover :=
  ⟨f ⁻¹ᵁ 𝒱.U0, f ⁻¹ᵁ 𝒱.U1, 𝒱.isAffineOpen_U0.preimage f, 𝒱.isAffineOpen_U1.preimage f,
    by rw [← Scheme.Hom.preimage_sup, 𝒱.sup_eq_top]; rfl,
    by rw [← Scheme.Hom.preimage_inf]; exact 𝒱.isAffineOpen_inf.preimage f⟩

variable (A : Type u) [CommRing A] [Algebra R A]

theorem isAffineHom_fst : IsAffineHom (Limits.pullback.fst c (specMap R A)) := by
  have : MorphismProperty.IsStableUnderBaseChange @IsAffineHom :=
    AlgebraicGeometry.isAffineHom_isStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback c (specMap R A)).flip inferInstance

/-- Pull the two affine charts back along the given morphism. -/
def pullback : (Limits.pullback c (specMap R A)).TwoAffineOpenCover :=
  have := isAffineHom_fst c A
  𝒱.inverseImage (Limits.pullback.fst c (specMap R A))

@[simp] theorem pullback_U0 : (𝒱.pullback c A).U0 = (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ
    𝒱.U0 := rfl
@[simp] theorem pullback_U1 : (𝒱.pullback c A).U1 = (Limits.pullback.fst c (specMap R A)) ⁻¹ᵁ
    𝒱.U1 := rfl

end Scheme.TwoAffineOpenCover

end AlgebraicGeometry
