/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.OpensFinitePreimageSingletonToSpecPolynomial
public import Mathlib.Algebra.Category.Ring.Basic
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange
import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafDEqDDMemPow
import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.BaseChange

/-! # Finiteness from reciprocal charts

Polynomial coordinates commute with extension of the base ring by the
pushout description of the affine line. Quasi-finiteness is checked at
one lift of each point by the Stacks cartesian locus theorem. Properness
uses only the boundary poles of the coordinate.
-/

@[expose] public noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits Polynomial
open AlgebraicCurves.Cohomology.Sheaves.Proofs.ReesCechApproximation.SolKS (polynomialSquare)

namespace AlgebraicGeometry.Scheme.Opens

open TwoAffineOpenCover (algebraOfHom specMap)

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (U : C.Opens) (f : Γ(C, U))

theorem coordinate_transpose :
    (coordinate c U f).affineCoefficients =
      CommRingCat.ofHom (eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv f)) :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := U.toScheme)
    (CommRingCat.ofHom (eval₂RingHom (U.ι ≫ c).affineCoefficients.hom (U.topIso.inv f)))

theorem coordinate_chart :
    let := algebraOfHom c U
    (coordinate c U f).affineCoefficients ≫ U.topIso.hom =
      CommRingCat.ofHom (aeval f : R[X] →ₐ[R] Γ(C, U)).toRingHom := by
  intro alg
  rw [coordinate_transpose]
  apply CommRingCat.hom_ext
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · change U.topIso.hom.hom (eval₂ (U.ι ≫ c).affineCoefficients.hom
      (U.topIso.inv f) (Polynomial.C a)) = aeval f (Polynomial.C a)
    rw [eval₂_C, aeval_C]
    have eq : (U.ι ≫ c).affineCoefficients ≫ U.topIso.hom = c.sectionsRingMap U := by
      change ((ΓSpecIso _).inv ≫ (U.ι ≫ c).appTop) ≫ U.topIso.hom = _
      rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc,
        Stacks.IdealSheaf.ι_appTop_comp_topIso_hom]
      rfl
    exact congrArg (fun h : CommRingCat.of R ⟶ Γ(C, U) => h.hom a) eq
  · change U.topIso.hom.hom (eval₂ (U.ι ≫ c).affineCoefficients.hom
      (U.topIso.inv f) X) = (aeval f : R[X] →ₐ[R] Γ(C, U)) X
    rw [eval₂_X, aeval_X]
    exact Iso.inv_hom_id_apply U.topIso f

private theorem finite_chart [IsFinite (coordinate c U f)] :
    let := algebraOfHom c U
    (aeval f : R[X] →ₐ[R] Γ(C, U)).toRingHom.Finite := by
  intro alg
  have h : (coordinate c U f).appTop.hom.Finite :=
    IsFinite.finite_app _ ⊤ (isAffineOpen_top _)
  have transfer {A B : CommRingCat.{u}} (e : A ≅ B) : e.hom.hom.Finite :=
    RingHom.Finite.of_surjective _ e.commRingCatIsoToRingEquiv.surjective
  have eq : (coordinate c U f).affineCoefficients ≫ U.topIso.hom =
      CommRingCat.ofHom (aeval f : R[X] →ₐ[R] Γ(C, U)).toRingHom :=
    coordinate_chart c U f
  have fin : ((coordinate c U f).affineCoefficients ≫ U.topIso.hom).hom.Finite :=
    (transfer U.topIso).comp (h.comp (transfer (ΓSpecIso (.of R[X])).symm))
  rw [eq] at fin
  exact fin

section Change

variable {A : Type u} [CommRing A] (ρ : R →+* A)
  {D : Scheme.{u}} (d : D ⟶ Spec (.of A)) (p : D ⟶ C)
  (sq : IsPullback p d c (Spec.map (CommRingCat.ofHom ρ)))

include sq in
private theorem coordinate_square :
    (p ∣_ U) ≫ coordinate c U f =
      coordinate d (p ⁻¹ᵁ U) ((p.app U).hom f) ≫
        Spec.map (CommRingCat.ofHom (mapRingHom ρ)) := by
  let V := p ⁻¹ᵁ U
  let r := p ∣_ U
  have sections : r.appTop ≫ V.topIso.hom = U.topIso.hom ≫ p.app U := by
    rw [← TwoAffineOpenCover.AffineBaseChange.topIso_morphismRestrict_appTop_topIso p U,
      Iso.hom_inv_id_assoc]
  have base : c.sectionsRingMap U ≫ p.app U =
      CommRingCat.ofHom ρ ≫ d.sectionsRingMap V := by
    rw [p.app_eq_appLE, Scheme.Hom.sectionsRingMap_comp, sq.w]
    unfold Scheme.Hom.sectionsRingMap
    rw [← Category.assoc (CommRingCat.ofHom ρ), ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.Hom.comp_appLE]
    rfl
  let := algebraOfHom c U
  let := algebraOfHom d V
  have poly :
      CommRingCat.ofHom (aeval f : R[X] →ₐ[R] Γ(C, U)).toRingHom ≫ p.app U =
        CommRingCat.ofHom (mapRingHom ρ) ≫
          CommRingCat.ofHom (aeval ((p.app U).hom f) : A[X] →ₐ[A] Γ(D, V)).toRingHom := by
    apply CommRingCat.hom_ext
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change (p.app U).hom (aeval f (Polynomial.C a)) =
        aeval ((p.app U).hom f) ((Polynomial.C a).map ρ)
      rw [map_C, aeval_C, aeval_C]
      exact congrArg (fun t : CommRingCat.of R ⟶ Γ(D, V) => t.hom a) base
    · change (p.app U).hom ((aeval f : R[X] →ₐ[R] Γ(C, U)) X) =
        aeval ((p.app U).hom f) (Polynomial.map ρ X)
      rw [map_X, aeval_X, aeval_X]
  have eq : (coordinate c U f).affineCoefficients ≫ r.appTop =
      CommRingCat.ofHom (mapRingHom ρ) ≫
        (coordinate d V ((p.app U).hom f)).affineCoefficients := by
    apply (cancel_mono V.topIso.hom).mp
    rw [Category.assoc, sections, ← Category.assoc, Category.assoc (CommRingCat.ofHom _)]
    exact (congrArg (· ≫ p.app U) (coordinate_chart c U f)).trans
      (poly.trans (congrArg (CommRingCat.ofHom (mapRingHom ρ) ≫ ·)
        (coordinate_chart d V ((p.app U).hom f)).symm))
  rw [coordinate_transpose, coordinate_transpose] at eq
  unfold coordinate
  erw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, eq]
  rfl

include sq in
theorem coordinate_cartesian :
    IsPullback (p ∣_ U) (coordinate d (p ⁻¹ᵁ U) ((p.app U).hom f)) (coordinate c U f)
      (Spec.map (CommRingCat.ofHom (mapRingHom ρ))) := by
  have line := (isPullback_SpecMap_of_isPushout _ _ _ _
    (polynomialSquare (CommRingCat.ofHom ρ))).flip
  refine IsPullback.of_bot ?_ (coordinate_square c U f ρ d p sq) line
  have left : coordinate c U f ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) =
      U.ι ≫ c := coordinate_over c U f
  have right : coordinate d (p ⁻¹ᵁ U) ((p.app U).hom f) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) =
        (p ⁻¹ᵁ U).ι ≫ d := coordinate_over d _ _
  rw [left, right]
  exact (isPullback_morphismRestrict p U).paste_vert sq

end Change

private theorem field_fibres {K : Type u} [Field K] {D : Scheme.{u}}
    (d : D ⟶ Spec (.of K)) [IsIntegral D] [IsProper d] [SmoothOfRelativeDimension 1 d]
    (V : D.Opens) [Nonempty V] (g : Γ(D, V))
    (tr : let := algebraOfHom d V
          Transcendental K g) : LocallyQuasiFinite (coordinate d V g) := by
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace d
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  have : IsNoetherian D := ⟨⟩
  have : TopologicalSpace.NoetherianSpace V.toScheme :=
    V.ι.isOpenEmbedding.isInducing.noetherianSpace
  let := algebraOfHom d V
  let a := eval₂RingHom (V.ι ≫ d).affineCoefficients.hom (V.topIso.inv g)
  have inj : Function.Injective a := by
    have eq := coordinate_chart d V g
    change (coordinate d V g).affineCoefficients ≫ V.topIso.hom =
      CommRingCat.ofHom (aeval g : K[X] →ₐ[K] Γ(D, V)).toRingHom at eq
    rw [coordinate_transpose] at eq
    intro x y e
    apply transcendental_iff_injective.mp tr
    exact (congrArg (fun h : CommRingCat.of K[X] ⟶ Γ(D, V) => h.hom x) eq.symm).trans
      ((congrArg V.topIso.hom.hom e).trans
        (congrArg (fun h : CommRingCat.of K[X] ⟶ Γ(D, V) => h.hom y) eq))
  have : IsDominant (coordinate d V g) := AlgebraicCurve.dominant_of_coordinate_injective a inj
  let π := Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))
  have : LocallyOfFiniteType (coordinate d V g ≫ π) := by
    rw [show coordinate d V g ≫ π = V.ι ≫ d from coordinate_over d V g]
    infer_instance
  have := locallyOfFiniteType_of_comp (coordinate d V g) π
  exact LocallyQuasiFinite.of_finite_preimage_singleton _
    (finite_fibre_to_line _ ((Topology.IsInducing.topologicalKrullDim_le
      V.ι.isOpenEmbedding.isInducing).trans
        (SmoothOfRelativeDimension.topologicalKrullDim_le d 1)))

theorem quasiFinite_coordinate [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] [LocallyOfFiniteType (coordinate c U f)]
    (tr : ∀ (K : Type u) [Field K] [Algebra R K],
      let := algebraOfHom (pullback.snd c (specMap R K)) (pullback.fst c (specMap R K) ⁻¹ᵁ U)
      Transcendental K (((pullback.fst c (specMap R K)).app U).hom f)) :
    LocallyQuasiFinite (coordinate c U f) := by
  refine ((AlgebraicGeometry.forall_quasiFiniteAt_iff _).mp ?_).2
  intro x
  let y := c (U.ι x)
  let K := (Spec (.of R)).residueField y
  obtain ⟨α, hα⟩ := Spec.map_surjective ((Spec (.of R)).fromSpecResidueField y)
  let : Algebra R K := α.hom.toAlgebra
  let i := specMap R K
  let p := pullback.fst c i
  let d := pullback.snd c i
  let V := p ⁻¹ᵁ U
  let g := (p.app U).hom f
  have hit : c (U.ι x) = i (IsLocalRing.closedPoint K) := by
    change y = Spec.map α _
    erw [hα, Scheme.fromSpecResidueField_apply]
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := i)
    (U.ι x) _ hit
  have hv : z ∈ V := by
    change pullback.fst c i z ∈ U
    rw [hz]
    exact x.property
  let w : V.toScheme := ⟨z, hv⟩
  have lift : (p ∣_ U) w = x := by
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, AlgebraicGeometry.morphismRestrict_ι]
    exact hz
  have : Nonempty V := ⟨w⟩
  have : IsIntegral (pullback c i) := SmoothProperCurve.isIntegral_pullback_Spec_field i
  have : SmoothOfRelativeDimension 1 d := SmoothOfRelativeDimension.pullback_snd 1 c i
  have cart := coordinate_cartesian c U f (algebraMap R K) d p (IsPullback.of_hasPullback c i)
  have ft : LocallyOfFiniteType (coordinate d V g) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) cart inferInstance
  have qf := field_fibres d V g (tr K)
  have mem : w ∈ AlgebraicGeometry.quasiFiniteLocus (coordinate d V g) :=
    (AlgebraicGeometry.mem_quasiFiniteLocus_iff _ _).mpr
      ((AlgebraicGeometry.forall_quasiFiniteAt_iff _).mpr ⟨ft, qf⟩ w)
  have locus : AlgebraicGeometry.quasiFiniteLocus (coordinate d V g) =
      (p ∣_ U) ⁻¹ᵁ AlgebraicGeometry.quasiFiniteLocus (coordinate c U f) :=
    AlgebraicGeometry.quasiFiniteLocus_eq_preimage_of_isPullback cart
  rw [locus] at mem
  exact (AlgebraicGeometry.mem_quasiFiniteLocus_iff _ _).mp
    (lift ▸ (show (p ∣_ U) w ∈ AlgebraicGeometry.quasiFiniteLocus (coordinate c U f) from mem))

theorem isAffineOpen_and_finite_aeval_of_twoChart
    {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U V : C.Opens) (f : Γ(C, U)) (g : Γ(C, V))
    (hcov : U ⊔ V = ⊤) (hUV : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (hft : ∀ (K : Type u) [Field K] [Algebra R K],
      let _ := Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
        ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ U);
      Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app U).hom f)) :
    IsAffineOpen U ∧
      (let := Scheme.TwoAffineOpenCover.algebraOfHom c U
       (Polynomial.aeval f : R[X] →ₐ[R] Γ(C, U)).toRingHom.Finite) := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsNoetherian C := ⟨⟩
  have : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set C))
  have : IsProper (coordinate c U f) :=
    proper_coordinate c U f (poles_of_reciprocal U f V (U ⊓ V) g inf_le_left inf_le_right
      (fun _ a b => ⟨a, b⟩) hcov hUV hfg)
  have := quasiFinite_coordinate c U f hft
  have : IsFinite (coordinate c U f) := IsFinite.of_isProper_of_locallyQuasiFinite _
  exact ⟨isAffine_of_isAffineHom (coordinate c U f), finite_chart c U f⟩

end AlgebraicGeometry.Scheme.Opens

attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField
  AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd
  AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst
  AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one
  AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field
  AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd
  AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst
