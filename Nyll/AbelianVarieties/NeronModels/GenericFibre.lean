/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
import StacksFrontier.AlgebraicGeometry.ChowNoetherian.Dominance

/-!
# Generic fibres and commutativity

Generic-fibre restriction is injective for flat test schemes and separated targets.
This injectivity also descends commutativity of a relative group law.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

/-- The law of a proper geometrically integral group scheme over a field is commutative. -/
theorem isCommutative_of_isProper_of_geometricallyIntegral
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f]
    [GeometricallyIntegral f] (G : RelativeGroupLaw K f) : G.IsCommutative := by
  let : GrpObj (Over.mk f) := G.grpObjOverMk
  let : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  let : GeometricallyIntegral (Over.mk f).hom := inferInstanceAs (GeometricallyIntegral f)
  intro T t x y
  exact G.isCommMonObj_grpObjOverMk_iff_mul_comm.mp
    (AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk f)) t x y

end GoodReductionJacobian.RelativeGroupLaw

namespace NeronModelInfra

/-- Restricting a morphism to the generic fibre detects equality over a separated target. -/
theorem genericFibreRestrict_injective_of_flat_of_isSeparated
    (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (t : T ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [Flat t] :
    Function.Injective (genericFibreRestrict R K f t) := by
  let ι := specGenericFibreInclusion R K
  have hDense : IsDominant ι := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R K)).mpr
      ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K) ▸ bot_le)
  have : IsSchemeTheoreticallyDominant ι := IsSchemeTheoreticallyDominant.of_isDominant ι
  have : IsSchemeTheoreticallyDominant (pullback.fst t ι) :=
    IsSchemeTheoreticallyDominant.pullbackFst t ι
  intro first second equalOnFibre
  refine Subtype.ext (eq_of_comp_isSchemeTheoreticallyDominant (pullback.fst t ι)
    first.val second.val f (first.property.trans second.property.symm) ?_)
  calc
    pullback.fst t ι ≫ first.val =
        (genericFibreRestrict R K f t first).val ≫ pullback.fst f ι :=
      (genericFibreRestrict_coe_comp_fst R K f t first).symm
    _ = (genericFibreRestrict R K f t second).val ≫ pullback.fst f ι :=
      congrArg (fun χ => χ.val ≫ pullback.fst f ι) equalOnFibre
    _ = pullback.fst t ι ≫ second.val :=
      genericFibreRestrict_coe_comp_fst R K f t second

end NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

/-- Commutativity descends from the generic fibre of a flat separated group scheme. -/
theorem isCommutative_of_isCommutative_genericFibre
    {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [IsSeparated g] [Flat g]
    (LB : RelativeGroupLaw R g) (h : (LB.genericFibre K).IsCommutative) :
    LB.IsCommutative := by
  let ι := specGenericFibreInclusion R K
  let test := pullback.fst g g ≫ g
  let first : SchemeHomOver test g := ⟨pullback.fst g g, rfl⟩
  let second : SchemeHomOver test g := ⟨pullback.snd g g, pullback.condition.symm⟩
  let restrict := genericFibreRestrict R K g test
  let fibre := pullback.snd test ι
  have restrict_mul (a b : SchemeHomOver test g) :
      restrict (LB.mul test a b) = (LB.genericFibre K).mul fibre (restrict a) (restrict b) := by
    apply (baseChangePointEquiv ι (f := g) fibre).injective
    change baseChangePointToBase ι (restrict (LB.mul test a b)) =
      baseChangePointToBase ι ((LB.baseChange ι).mul fibre (restrict a) (restrict b))
    have project (c : SchemeHomOver test g) :
        baseChangePointToBase ι (restrict c) =
          GoodReductionJacobian.schemeHomOverComp (pullback.fst test ι) pullback.condition c :=
      Subtype.ext (genericFibreRestrict_coe_comp_fst R K g test c)
    rw [LB.baseChangePointToBase_mul, project, project, project, LB.mul_natural]
  have : Flat test := inferInstance
  have swap : LB.mul test first second = LB.mul test second first :=
    (genericFibreRestrict_injective_of_flat_of_isSeparated R K g test)
      ((restrict_mul first second).trans
        ((h fibre (restrict first) (restrict second)).trans (restrict_mul second first).symm))
  intro T t a b
  let pair := pullback.lift a.val b.val (a.property.trans b.property.symm)
  have over : pair ≫ test = t := by
    rw [show pair ≫ test = (pair ≫ pullback.fst g g) ≫ g from (Category.assoc ..).symm]
    exact (congrArg (fun m => m ≫ g) (pullback.lift_fst a.val b.val _)).trans a.property
  have pullFirst : GoodReductionJacobian.schemeHomOverComp pair over first = a :=
    Subtype.ext (pullback.lift_fst a.val b.val _)
  have pullSecond : GoodReductionJacobian.schemeHomOverComp pair over second = b :=
    Subtype.ext (pullback.lift_snd a.val b.val _)
  simpa only [LB.mul_natural, pullFirst, pullSecond] using
    congrArg (GoodReductionJacobian.schemeHomOverComp pair over) swap

end GoodReductionJacobian.RelativeGroupLaw
