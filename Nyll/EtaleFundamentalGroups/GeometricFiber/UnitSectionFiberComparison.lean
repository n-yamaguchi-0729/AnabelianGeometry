/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiberComparisonSectionPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.SchemeTheory.Etale.HenselianLocalGeometricSection

/-! # Specialization along a unit section of the proper model -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

section SectionPoints

variable {S X : Scheme.{u}} (e : S ⟶ X)
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
  (a : Spec (.of Ω) ⟶ S) (b : Spec (.of Ω') ⟶ S)

/-- Transport the comparison on the base along the actual unit section. -/
def unitSectionFiberIso (t : fiber a ≅ fiber b) : fiber (a ≫ e) ≅ fiber (b ≫ e) :=
  (pullbackFiberIso e a).symm ≪≫ Functor.isoWhiskerLeft (pullback e) t ≪≫ pullbackFiberIso e b

variable (W : FiniteEtale X) (σ : S ⟶ ((pullback e).obj W).left)
  (hσ : σ ≫ ((pullback e).obj W).hom = 𝟙 S)

/-- The point of the original cover obtained by restricting a section of its unit fibre. -/
def unitSectionFiberPoint : (fiber (a ≫ e)).obj W :=
  (pullbackFiberIso e a).hom.app W
    (sectionCoverFiberPoint a ((pullback e).obj W) σ hσ)

theorem unitSectionFiberPoint_left :
    (fiberObjEquivHom (a ≫ e) W (unitSectionFiberPoint e a W σ hσ)).left =
      (a ≫ σ) ≫ Limits.pullback.fst W.hom e := by
  rw [unitSectionFiberPoint, pullbackFiberIso_hom_fiberObjEquivHom_left,
    sectionCoverFiberPoint_lift]

theorem unitSectionFiberIso_section (t : fiber a ≅ fiber b) :
    (unitSectionFiberIso e a b t).hom.app W (unitSectionFiberPoint e a W σ hσ) =
      unitSectionFiberPoint e b W σ hσ := by
  let A := (pullback e).obj W
  let qa := (pullbackFiberIso e a).app W
  let qb := (pullbackFiberIso e b).app W
  let z := sectionCoverFiberPoint a A σ hσ
  change qb.hom (t.hom.app A (qa.inv (qa.hom z))) =
    qb.hom (sectionCoverFiberPoint b A σ hσ)
  rw [FintypeCat.hom_inv_id_apply, fiberComparison_sectionCoverFiberPoint]

end SectionPoints

/-- Compute the projection of the actual unit point on any base change. -/
theorem baseChange_unit_point_fst
    {R R' : Type u} [CommRing R] [CommRing R'] {X T : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (G : GoodReductionJacobian.RelativeGroupLaw R f)
    (j : Spec (.of R') ⟶ Spec (.of R)) (x : T ⟶ Spec (.of R')) :
    ((G.baseChange j).one x).val ≫ Limits.pullback.fst f j =
      (x ≫ j) ≫ (G.one (𝟙 (Spec (.of R)))).val :=
  (congrArg Subtype.val (G.baseChangePointToBase_one j x)).trans (G.one_coe_eq (x ≫ j))

section ConstantLabels

variable {R P : Type u} [CommRing R] {X : Scheme.{u}} (e : Spec (.of R) ⟶ X)
  (W : FiniteEtale X) (D : ((pullback e).obj W).left ≅ Spec (.of (P → R)))

/-- The literal section indexed by a point of the actual constant kernel. -/
def unitConstantLabelSection (p : P) : Spec (.of R) ⟶ ((pullback e).obj W).left :=
  Spec.map (CommRingCat.ofHom (Pi.evalAlgHom R (fun _ : P => R) p).toRingHom) ≫ D.inv

theorem unitConstantLabelSection_comp
    (hD : D.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (P → R))) =
      ((pullback e).obj W).hom) (p : P) :
    unitConstantLabelSection e W D p ≫ ((pullback e).obj W).hom = 𝟙 _ := by
  have hp : CommRingCat.ofHom (algebraMap R (P → R)) ≫
      CommRingCat.ofHom (Pi.evalAlgHom R (fun _ : P => R) p).toRingHom = 𝟙 (CommRingCat.of R) :=
    CommRingCat.hom_ext (Pi.evalAlgHom R (fun _ : P => R) p).comp_algebraMap
  rw [unitConstantLabelSection, ← hD, Category.assoc, Iso.inv_hom_id_assoc,
    ← Spec.map_comp, hp, Spec.map_id]

theorem unitConstantLabelSection_hom {T : Scheme.{u}} (a : T ⟶ Spec (.of R)) (p : P) :
    (a ≫ unitConstantLabelSection e W D p) ≫ D.hom =
      a ≫ Spec.map (CommRingCat.ofHom (Pi.evalAlgHom R (fun _ : P => R) p).toRingHom) := by
  rw [unitConstantLabelSection, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ConstantLabels

/-- Every geometric point of the unit fibre extends to exactly one section
over the original strictly henselian base. -/
theorem existsUnique_unitFiberSection
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] {X : Scheme.{u}}
    (e : Spec (.of R) ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (a : Spec (.of Ω) ⟶ Spec (.of R)) (W : FiniteEtale X)
    (z : (fiber (a ≫ e)).obj W) :
    ∃! σ : Spec (.of R) ⟶ ((pullback e).obj W).left,
      ∃ hσ : σ ≫ ((pullback e).obj W).hom = 𝟙 _, unitSectionFiberPoint e a W σ hσ = z := by
  let A := (pullback e).obj W
  let q := (pullbackFiberIso e a).app W
  let z' := q.inv z
  let v := fiberObjEquivHom a A z'
  have : ConnectedSpace (Spec (.of Ω)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω))
  obtain ⟨σ, ⟨hσ, hv⟩, huniq⟩ :=
    existsUnique_section_of_connected_of_strictHenselian R A.hom a v.left v.w
  refine ⟨σ, ⟨hσ, ?_⟩, ?_⟩
  · have hpt : sectionCoverFiberPoint a A σ hσ = z' := by
      apply (fiberObjEquivHom a A).injective
      apply Over.OverMorphism.ext
      exact (sectionCoverFiberPoint_lift a A σ hσ).trans hv
    change q.hom (sectionCoverFiberPoint a A σ hσ) = z
    rw [hpt]
    exact FintypeCat.hom_inv_id_apply q.symm z
  · rintro τ ⟨hτ, htz⟩
    have ht : sectionCoverFiberPoint a A τ hτ = z' := by
      apply (ConcreteCategory.bijective_of_isIso q.hom).injective
      exact htz.trans (FintypeCat.hom_inv_id_apply q.symm z).symm
    apply huniq τ
    refine ⟨hτ, ?_⟩
    exact (sectionCoverFiberPoint_lift a A τ hτ).symm.trans
      (congrArg (fun z : (fiber a).obj A => (fiberObjEquivHom a A z).left) ht)

section GeometricPoint

variable {S X Y : Scheme.{u}} (p : Y ⟶ X) (e : S ⟶ X)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ Y) (a : Spec (.of Ω) ⟶ S) (ha : x ≫ p = a ≫ e)
  (W : FiniteEtale X) (σ : S ⟶ ((pullback e).obj W).left)
  (hσ : σ ≫ ((pullback e).obj W).hom = 𝟙 S)

/-- The section point on the pullback cover over the actual geometric fibre. -/
def unitSectionGeometricPoint : (fiber x).obj ((pullback p).obj W) :=
  (pullbackFiberIso p x).inv.app W
    ((eqToIso (congrArg fiber ha)).inv.app W (unitSectionFiberPoint e a W σ hσ))

private theorem fiberPoint_inverse_transport_left
    (y y' : Spec (.of Ω) ⟶ X) (h : y = y') (z : (fiber y').obj W) :
    (fiberObjEquivHom y W ((eqToIso (congrArg fiber h)).inv.app W z)).left =
      (fiberObjEquivHom y' W z).left := by
  subst y'
  rfl

/-- Composing with the projection to the total cover gives the literal residue
or generic point of the original section. -/
theorem unitSectionGeometricPoint_fst :
    (fiberObjEquivHom x ((pullback p).obj W)
      (unitSectionGeometricPoint p e x a ha W σ hσ)).left ≫ Limits.pullback.fst W.hom p =
      (a ≫ σ) ≫ Limits.pullback.fst W.hom e := by
  let q := (pullbackFiberIso p x).app W
  let v := unitSectionFiberPoint e a W σ hσ
  let l := (eqToIso (congrArg fiber ha)).app W
  refine (pullbackFiberIso_hom_fiberObjEquivHom_left p x W
    (unitSectionGeometricPoint p e x a ha W σ hσ)).symm.trans ?_
  change (fiberObjEquivHom (x ≫ p) W (q.hom (q.inv (l.inv v)))).left = _
  have hq : q.hom (q.inv (l.inv v)) = l.inv v := FintypeCat.hom_inv_id_apply q.symm _
  exact (congrArg (fun z : (fiber (x ≫ p)).obj W => (fiberObjEquivHom (x ≫ p) W z).left) hq).trans
    ((fiberPoint_inverse_transport_left W (x ≫ p) (a ≫ e) ha v).trans
      (unitSectionFiberPoint_left e a W σ hσ))

end GeometricPoint

section GeometricSpecialization

variable (R : Type u) [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {k K Ωη Ωs : Type u} [Field k] [Field K] [Field Ωη] [Field Ωs]
  [IsSepClosed Ωη] [IsSepClosed Ωs]
  (s : Spec (.of k) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
  (xη : Spec (.of Ωη) ⟶ Limits.pullback f η)
  (xs : Spec (.of Ωs) ⟶ Limits.pullback f s)
  (e : Spec (.of R) ⟶ X)
  (a : Spec (.of Ωη) ⟶ Spec (.of R)) (b : Spec (.of Ωs) ⟶ Spec (.of R))
  (ha : xη ≫ Limits.pullback.fst f η = a ≫ e)
  (hb : xs ≫ Limits.pullback.fst f s = b ≫ e)
  (t : fiber a ≅ fiber b)

/-- The path in the original total space for specializing between the two geometric unit points. -/
def unitSectionGeometricPath :
    fiber (xη ≫ Limits.pullback.fst f η) ≅ fiber (xs ≫ Limits.pullback.fst f s) :=
  eqToIso (congrArg fiber ha) ≪≫ unitSectionFiberIso e a b t ≪≫
    (eqToIso (congrArg fiber hb)).symm

/-- The path used on the actual geometric fibres preserves every label
represented by a section of the unit fibre. -/
theorem unitSectionGeometricPath_section
    (W : FiniteEtale X) (σ : Spec (.of R) ⟶ ((pullback e).obj W).left)
    (hσ : σ ≫ ((pullback e).obj W).hom = 𝟙 _) :
    let E := (pullbackFiberIso (Limits.pullback.fst f η) xη).app W ≪≫
      (unitSectionGeometricPath R f s η xη xs e a b ha hb t).app W ≪≫
      ((pullbackFiberIso (Limits.pullback.fst f s) xs).app W).symm
    E.hom (unitSectionGeometricPoint (Limits.pullback.fst f η) e xη a ha W σ hσ) =
      unitSectionGeometricPoint (Limits.pullback.fst f s) e xs b hb W σ hσ := by
  intro E
  let qa := (pullbackFiberIso (Limits.pullback.fst f η) xη).app W
  let qb := (pullbackFiberIso (Limits.pullback.fst f s) xs).app W
  let la := (eqToIso (congrArg fiber ha)).app W
  let lb := (eqToIso (congrArg fiber hb)).app W
  let va := unitSectionFiberPoint e a W σ hσ
  let vb := unitSectionFiberPoint e b W σ hσ
  change qb.inv (lb.inv ((unitSectionFiberIso e a b t).hom.app W
    (la.hom (qa.hom (qa.inv (la.inv va)))))) = qb.inv (lb.inv vb)
  have hqa : qa.hom (qa.inv (la.inv va)) = la.inv va := FintypeCat.hom_inv_id_apply qa.symm _
  have hla : la.hom (la.inv va) = va := FintypeCat.hom_inv_id_apply la.symm _
  have hpoint := unitSectionFiberIso_section e a b W σ hσ t
  have h₁ := congrArg (fun z => qb.inv (lb.inv ((unitSectionFiberIso e a b t).hom.app W
    (la.hom z)))) hqa
  have h₂ := congrArg (fun z => qb.inv (lb.inv ((unitSectionFiberIso e a b t).hom.app W z))) hla
  exact h₁.trans (h₂.trans (congrArg (fun z => qb.inv (lb.inv z)) hpoint))

variable [IsProper f] [IsSepClosed k] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsSepClosed (IsLocalRing.ResidueField R)]

/-- Use the unit-section path in the actual specialization homomorphism. -/
def unitSectionGeometricSpecializationHom
    (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs) :=
  properCompleteGeometricSpecializationHom R f s ι hs η xη xs
    (unitSectionGeometricPath R f s η xη xs e a b ha hb t)

end GeometricSpecialization

end AlgebraicGeometry.FiniteEtale
