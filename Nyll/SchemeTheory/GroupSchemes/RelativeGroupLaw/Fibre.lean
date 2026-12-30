/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel

public import Nyll.SchemeTheory.BaseChange.Points
public import Mathlib.Algebra.Group.TransferInstance

/-! # Group structures on inverse images

Transport each test-point group through the slice adjunction. Only naturality
needs a separate check. Taking the test base to be a residue field then
recovers the group law on a fibre.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

section

variable {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))

/-- Transfer the point group through the equivalence for a cartesian square. -/
@[instance_reducible]
def inverseImageGroup (G : RelativeGroupLaw R f)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R')) :
    Group (SchemeHomOver t (baseChangeStr ι f)) :=
  let : Group (SchemeHomOver (t ≫ ι) f) := G.pointGroup (t ≫ ι)
  (baseChangePointEquiv ι (f := f) t).group

/-- Assemble the transferred groups into a natural law. -/
def inverseImageLaw (G : RelativeGroupLaw R f) : RelativeGroupLaw R' (baseChangeStr ι f) :=
  ofPointGroups (fun _ t => G.inverseImageGroup ι t) fun t t' ψ hψ x y => by
    apply (baseChangePointEquiv ι (f := f) t').injective
    change baseChangePointToBase ι (schemeHomOverComp ψ hψ (baseChangePointOfBase ι
      (G.mul _ (baseChangePointToBase ι x) (baseChangePointToBase ι y)))) =
      baseChangePointToBase ι (baseChangePointOfBase ι
        (G.mul _ (baseChangePointToBase ι (schemeHomOverComp ψ hψ x))
          (baseChangePointToBase ι (schemeHomOverComp ψ hψ y))))
    simp only [baseChangePointToBase_schemeHomOverComp, baseChangePointToBase_ofBase,
      G.mul_natural]

end

/-- Scalar field of the fibre. -/
abbrev baseResidueField (s : (Spec (CommRingCat.of R) : Scheme.{u})) : Type u :=
  (Spec (CommRingCat.of R)).residueField s

/-- The map defining the change of scalars. -/
abbrev basePointInclusion (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    Spec (CommRingCat.of (baseResidueField s)) ⟶ Spec (CommRingCat.of R) :=
  (Spec (CommRingCat.of R)).fromSpecResidueField s

/-- Inverse image along the residue point. -/
abbrev fibreScheme (f : A ⟶ Spec (CommRingCat.of R)) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    Scheme.{u} :=
  baseChangeScheme (basePointInclusion s) f

/-- Projection of this inverse image. -/
abbrev fibreStr (f : A ⟶ Spec (CommRingCat.of R)) (s : (Spec (CommRingCat.of R) : Scheme.{u})) :
    fibreScheme f s ⟶ Spec (CommRingCat.of (baseResidueField s)) :=
  baseChangeStr (basePointInclusion s) f

variable (s : (Spec (CommRingCat.of R) : Scheme.{u}))

theorem fibreScheme_eq_fiber : fibreScheme f s = f.fiber s := rfl

theorem fibreStr_eq_fiberToSpecResidueField :
    fibreStr f s = f.fiberToSpecResidueField s := rfl

/-- The point correspondence specialized to residue fields. -/
def fibrePointEquiv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) :
    SchemeHomOver t' (fibreStr f s) ≃ SchemeHomOver (t' ≫ basePointInclusion s) f :=
  baseChangePointEquiv (basePointInclusion s) t'

/-- Forget the residue-field structure. -/
def fibrePointToBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (x : SchemeHomOver t' (fibreStr f s)) : SchemeHomOver (t' ≫ basePointInclusion s) f :=
  fibrePointEquiv s t' x

/-- Recover the residue-field point. -/
def fibrePointOfBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) : SchemeHomOver t' (fibreStr f s) :=
  (fibrePointEquiv s t').symm y

@[simp]
theorem fibrePointToBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (x : SchemeHomOver t' (fibreStr f s)) :
    (fibrePointToBase s x).val = x.val ≫ pullback.fst f (basePointInclusion s) :=
  baseChangePointToBase_coe (basePointInclusion s) x

@[simp]
theorem fibrePointOfBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) :
    (fibrePointOfBase s y).val = pullback.lift y.val t' y.property :=
  baseChangePointOfBase_coe (basePointInclusion s) y

@[simp]
theorem fibrePointToBase_ofBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField
  s))}
    (y : SchemeHomOver (t' ≫ basePointInclusion s) f) :
    fibrePointToBase s (fibrePointOfBase s y) = y :=
  baseChangePointToBase_ofBase (basePointInclusion s) y

@[simp]
theorem fibrePointOfBase_toBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of (baseResidueField
  s))}
    (x : SchemeHomOver t' (fibreStr f s)) :
    fibrePointOfBase s (fibrePointToBase s x) = x :=
  baseChangePointOfBase_toBase (basePointInclusion s) x

theorem fibrePointToBase_schemeHomOverComp {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of (baseResidueField s)))
    (t' : T' ⟶ Spec (CommRingCat.of (baseResidueField s))) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t (fibreStr f s)) :
    fibrePointToBase s (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (fibrePointToBase s x) :=
  baseChangePointToBase_schemeHomOverComp (basePointInclusion s) t t' ψ hψ x

/-- Restriction of the group law to a residue point. -/
def fibre (G : RelativeGroupLaw R f) : RelativeGroupLaw (baseResidueField s) (fibreStr f s) :=
  G.inverseImageLaw (basePointInclusion s)

@[simp]
theorem fibre_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (x y : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).mul t' x y = fibrePointOfBase s (G.mul _ (fibrePointToBase s x) (fibrePointToBase s
      y)) :=
  rfl
@[simp]
theorem fibre_one (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) :
    (G.fibre s).one t' = fibrePointOfBase s (G.one _) :=
  rfl
@[simp]
theorem fibre_inv (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (x : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).inv t' x = fibrePointOfBase s (G.inv _ (fibrePointToBase s x)) :=
  rfl

end RelativeGroupLaw
end GoodReductionJacobian

end
