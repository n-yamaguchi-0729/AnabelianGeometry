/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.Normalized
public import Nyll.ModuliOfCurves.Configuration.Small
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The four-point parameter ring

Over an arbitrary affine base the normalized fourth-point scheme is the
spectrum of the polynomial ring localized away from the product of the
coordinate with its difference from one. The comparison is over the base.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory AlgebraicGeometry Configuration

universe u

variable (R : Type u) [CommRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "A" => CommRingCat.of (Polynomial R)
local notation "d" => (Polynomial.X * (Polynomial.X - 1) : Polynomial R)

/-- The one-variable affine space with its usual polynomial coordinate. -/
def polynomialChart : Spec A ≅ (affineLine S).left :=
  Scheme.Spec.mapIso
    (MvPolynomial.uniqueAlgEquiv R PUnit.{u+1}).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso PUnit (.of R)).symm

theorem polynomialChart_coord :
    (polynomialChart R).hom.appTop (AffineSpace.coord S PUnit.unit) =
      (Scheme.ΓSpecIso A).inv Polynomial.X := by
  let g := (MvPolynomial.uniqueAlgEquiv R PUnit.{u+1}).toRingEquiv.toCommRingCatIso.hom
  change (Spec.map g ≫ (AffineSpace.SpecIso PUnit (.of R)).inv).appTop _ = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg ((Scheme.ΓSpecIso A).inv)
    (MvPolynomial.eval₂_X Polynomial.C (fun _ : PUnit.{u+1} => Polynomial.X) PUnit.unit)

theorem polynomialChart_over :
    (polynomialChart R).hom ≫ (affineLine S).hom = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  change (Spec.map (MvPolynomial.uniqueAlgEquiv R PUnit.{u+1}).toRingEquiv.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso PUnit (.of R)).inv) ≫ 𝔸(PUnit.{u+1}; S) ↘ S = _
  rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a : 2
  exact (MvPolynomial.uniqueAlgEquiv R PUnit.{u+1}).commutes a

theorem polynomialChart_preimage :
    (polynomialChart R).hom ⁻¹ᵁ parameterOpen S = PrimeSpectrum.basicOpen d := by
  unfold parameterOpen
  rw [Scheme.preimage_basicOpen_top, map_mul, map_sub, map_one, polynomialChart_coord,
    ← basicOpen_eq_of_affine (R := A) d, map_mul, map_sub, map_one]

/-- The scheme with coordinate ring R[t,1/(t(t-1))], over Spec R. -/
abbrev parameterSpectrum : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial R) (Localization.Away d))) ≫
    Spec.map (CommRingCat.ofHom Polynomial.C))

/-- The principal open is the localization, compatibly with both structure maps. -/
def parameterLineIso : parameterLine S ≅ parameterSpectrum R := by
  let E := basicOpenIsoSpecAway (R := A) d
  let F := (Spec A).isoOfEq (polynomialChart_preimage R)
  let G := asIso ((polynomialChart R).hom ∣_ parameterOpen S)
  refine (Over.isoMk (f := parameterSpectrum R) (g := parameterLine S)
    (E.symm ≪≫ F.symm ≪≫ G) ?_).symm
  change (E.inv ≫ F.inv ≫ ((polynomialChart R).hom ∣_ parameterOpen S)) ≫
    (parameterOpen S).ι ≫ (affineLine S).hom = _
  rw [Category.assoc, Category.assoc, morphismRestrict_ι_assoc, polynomialChart_over]
  apply (Iso.inv_comp_eq E).mpr
  let c := Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))
  exact (Scheme.isoOfEq_inv_ι_assoc (Spec A) (polynomialChart_preimage R) c).trans
    (basicOpenIsoSpecAway_hom_SpecMap_assoc (R := A) d c).symm

/-- The fourth point is the only label beyond the fixed frame. -/
def fourPointIso : normalized S (Fin 1) ≅ parameterSpectrum R :=
  singleIso _ _ ≪≫ parameterLineIso R

end Nyll.ModuliOfCurves.GenusZero
