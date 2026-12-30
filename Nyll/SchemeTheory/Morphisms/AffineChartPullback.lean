/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Morphisms.AppLECongr

/-! # Scalar compatibility of the literal affine chart pullback -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicGeometry

/-- Restriction and pullback on the actual opens respects the original
scalar map in a commutative square over affine bases. -/
theorem affineChartPullback_scalar
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of S))
    (φ : Y ⟶ X) (hφ : φ ≫ c = d ≫ Spec.algebraMap R S)
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U) (r : R) :
    let : Algebra R Γ(X, U) := algebraOfHom c U
    let : Algebra S Γ(Y, V) := algebraOfHom d V
    φ.appLE U V hV (algebraMap R Γ(X, U) r) =
      algebraMap S Γ(Y, V) (algebraMap R S r) := by
  intro sectionsR sectionsS
  let f := CommRingCat.ofHom (algebraMap R S)
  let g := φ.appLE U V hV
  let cU := c.appLE ⊤ U (c.opens_le_preimage_top U)
  let dV := d.appLE ⊤ V (d.opens_le_preimage_top V)
  have hMap : cU ≫ g = (Spec.map f).appTop ≫ dV :=
    (Scheme.Hom.appLE_comp_appLE φ c ⊤ U V (c.opens_le_preimage_top U) hV).trans
      ((Scheme.Hom.appLE_congr_hom hφ ⊤ V _ ((d ≫ Spec.map f).opens_le_preimage_top V)).trans
        (Scheme.Hom.comp_appLE d (Spec.map f) ⊤ V (d.opens_le_preimage_top V)))
  let γR := Scheme.ΓSpecIso (.of R)
  let γS := Scheme.ΓSpecIso (.of S)
  have hSquare : γR.inv ≫ cU ≫ g = f ≫ γS.inv ≫ dV := by
    rw [hMap, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun k : CommRingCat.of R ⟶ Γ(Y, V) => k r) hSquare

/-- The original restricted map of sections as an algebra homomorphism
into the chart with scalars restricted from the new base. -/
def affineChartPullbackAlgHom
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of S))
    (φ : Y ⟶ X) (hφ : φ ≫ c = d ≫ Spec.algebraMap R S)
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U) :
    let : Algebra R Γ(X, U) := algebraOfHom c U
    let : Algebra S Γ(Y, V) := algebraOfHom d V
    let : Algebra R Γ(Y, V) := ((algebraMap S Γ(Y, V)).comp (algebraMap R S)).toAlgebra
    Γ(X, U) →ₐ[R] Γ(Y, V) := by
  intro sectionsR sectionsS restrictedS
  exact
    { toRingHom := (φ.appLE U V hV).hom
      commutes' := affineChartPullback_scalar c d φ hφ U V hV }

end AlgebraicGeometry
