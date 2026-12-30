/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.SpecKaehlerEquiv

/-! # Relative forms over an affine base

The unit of the module reflector takes presheaf forms to sections.
In exterior degree d, compose its exterior power with the canonical
map from exterior products of sections to determinant sections.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- The presheaf of relative Kähler differentials. -/
def kaehlerPresheaf : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf

@[simp] lemma kaehlerPresheaf_obj (U : (X.Opens)ᵒᵖ) :
    f.kaehlerPresheaf.obj U = CommRingCat.KaehlerDifferential (f.constToPresheaf.app U) := rfl

local instance kaehlerPresheafModule (U : X.Opens) :
    Module Γ(X, U) (f.kaehlerPresheaf.obj (op U)) :=
  (f.kaehlerPresheaf.obj (op U)).isModule

/-- The sheaf of relative Kähler differentials. -/
def kaehler : X.Modules := (Scheme.Modules.sheafify X).obj f.kaehlerPresheaf

/-- The sheaf of top forms in the chosen degree. -/
def topDifferentials (d : ℕ) : X.Modules :=
  (Scheme.Modules.sheafifiedExteriorPower X d).obj f.kaehler

/-- The presheaf of top forms before sheafification. -/
abbrev topPresheaf (d : ℕ) : X.PresheafOfModules :=
  _root_.PresheafOfModules.extPow (O := X.sheaf.obj) d f.kaehlerPresheaf

/-- The linear map from Kähler differentials to sections. -/
def kaehlerToSectionsₗ (U : X.Opens) :
    f.kaehlerPresheaf.obj (op U) →ₗ[Γ(X, U)] Γ(f.kaehler, U) :=
  (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app
    f.kaehlerPresheaf).app (op U)).hom

/-- The comparison with sections of the differential sheaf. -/
def kaehlerToSections (U : X.Opens) :
    (f.kaehlerPresheaf.obj (op U) : Type u) → (Γ(f.kaehler, U) : Type u) :=
  f.kaehlerToSectionsₗ U

/-- The linear map from exterior products to sections of top forms. -/
def topToSectionsₗ (d : ℕ) (U : X.Opens) :
    (⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))) →ₗ[Γ(X, U)] Γ(f.topDifferentials d, U) :=
  (Scheme.Modules.exteriorToSections d f.kaehler U).comp
    (exteriorPower.map d (f.kaehlerToSectionsₗ U))

/-- The comparison with sections of the sheaf of top forms. -/
def topToSections (d : ℕ) (U : X.Opens) :
    (⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U)) : Type u) → (Γ(f.topDifferentials d,
      U) : Type u) :=
  f.topToSectionsₗ d U

theorem kaehlerToSections_add (U : X.Opens) (s t : f.kaehlerPresheaf.obj (op U)) :
    f.kaehlerToSections U (s + t) = f.kaehlerToSections U s + f.kaehlerToSections U t :=
  map_add (f.kaehlerToSectionsₗ U) s t

private theorem nontrivial_spec_forms {B : Type u} [CommRing B] [alg : Algebra A B]
    (ψ : CommRingCat.of A ⟶ CommRingCat.of B) (hψ : algebraMap A B = ψ.hom)
    (h : Nontrivial (Ω[B⁄A])) :
    Nontrivial ((Spec.map ψ).kaehlerPresheaf.obj (op ⊤)) := by
  have eq : alg = ψ.hom.toAlgebra :=
    Algebra.algebra_ext _ _ fun r => DFunLike.congr_fun hψ r
  subst alg
  have src : Nontrivial (CommRingCat.KaehlerDifferential ψ) := h
  have square : 𝟙 (CommRingCat.of A) ≫ (Spec.map ψ).constToPresheaf.app (op ⊤) =
      ψ ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Category.id_comp _).trans (Stacks.AlgebraicGeometry.AffineDifferentials.specAppLEFac ψ)
  exact (CommRingCat.KaehlerDifferential.bijective_map square).injective.nontrivial

theorem kaehlerPresheaf_nontrivial_polynomial (A : Type u) [CommRing A] [Nontrivial A] :
    let f : Spec (CommRingCat.of (Polynomial A)) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
    Nontrivial (f.kaehlerPresheaf.obj (op ⊤)) :=
  nontrivial_spec_forms (A := A) (B := Polynomial A)
    (CommRingCat.ofHom (algebraMap A (Polynomial A))) rfl
    (KaehlerDifferential.polynomialEquiv A).toEquiv.nontrivial

end AlgebraicGeometry.Scheme.Hom
