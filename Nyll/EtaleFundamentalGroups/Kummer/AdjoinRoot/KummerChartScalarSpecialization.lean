/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerLocalDeckScaling

/-! # The scalar of an actual chart after going to a geometric fibre -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace EtaleFundamentalGroups.Kummer

/-- The structural map to an affine base, written as a map of section rings. -/
def scalarToGlobalSections {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appTop).hom

/-- The scalar in a coefficient-extended frame chart is the literal scalar of the
chosen geometric point's map to the base. -/
theorem scalarToGlobalSections_chart_eq_of_point
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
    {U : X.Opens} (hU : IsAffineOpen U) {B : Type u} [CommRing B]
    (f : Γ(X, U) →+* B) (e : R →+* B)
    (he : Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec ≫ c =
      Spec.map (CommRingCat.ofHom e)) :
    f.comp ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
      (scalarToGlobalSections c)) = e := by
  let b := (Scheme.ΓSpecIso (.of R)).inv ≫ c.appTop
  have hc : c = X.toSpecΓ ≫ Spec.map b := by
    change c = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appTop)
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let z := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  have hz : hU.fromSpec ≫ c = Spec.map (b ≫ z) := by
    calc
      _ = hU.fromSpec ≫ X.toSpecΓ ≫ Spec.map b := congrArg (hU.fromSpec ≫ ·) hc
      _ = (hU.fromSpec ≫ X.toSpecΓ) ≫ Spec.map b := (Category.assoc _ _ _).symm
      _ = Spec.map z ≫ Spec.map b := congrArg (· ≫ Spec.map b) hU.fromSpec_toSpecΓ
      _ = _ := (Spec.map_comp _ _).symm
  have h := he
  rw [hz, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- Restriction of the relative deck scalar through the actual coefficient maps agrees
with its restriction through the geometric point of the base. -/
theorem restrictRootsOfUnity_scalar_chart_eq_of_point
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
    {U : X.Opens} (hU : IsAffineOpen U) {B : Type u} [CommRing B]
    (f : Γ(X, U) →+* B) (e : R →+* B)
    (he : Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec ≫ c =
      Spec.map (CommRingCat.ofHom e))
    (n : ℕ) (ζ : rootsOfUnity n R) :
    restrictRootsOfUnity f n (restrictRootsOfUnity
      (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom n
      (restrictRootsOfUnity (scalarToGlobalSections c) n ζ)) = restrictRootsOfUnity e n ζ := by
  apply Subtype.ext
  apply Units.ext
  exact DFunLike.congr_fun (scalarToGlobalSections_chart_eq_of_point c hU f e he)
    ((ζ : Rˣ) : R)

end EtaleFundamentalGroups.Kummer
