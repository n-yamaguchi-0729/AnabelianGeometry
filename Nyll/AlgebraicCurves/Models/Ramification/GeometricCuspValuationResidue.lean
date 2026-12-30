/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Nyll.AlgebraicCurves.Models.Points.FieldEquivSymmMemEvalAtPointPlaceEqStalkClosedPointTo
public import Nyll.AlgebraicCurves.Models.Points.IsRationalPointPlace
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # The residue of a geometric cusp computed in its valuation ring -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicCurve.Place

universe u v

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
  (p : Place K F) (hp : p.IsRational)

/-- Evaluation on the valuation ring at a rational place is an algebra map
to its original coefficient field. -/
def rationalResidueAlgHom : p.toValuationSubring →ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K p.ResidueField)
    ⟨p.algebraMap_residueField_injective, hp⟩).symm.toAlgHom.comp
      (IsScalarTower.toAlgHom K p.toValuationSubring p.ResidueField)

/-- The rational residue map sends an integral function to its residue. -/
theorem algebraMap_rationalResidueAlgHom (a : p.toValuationSubring) :
    algebraMap K p.ResidueField (p.rationalResidueAlgHom hp a) =
      IsLocalRing.residue p.toValuationSubring a :=
  (AlgEquiv.ofBijective (Algebra.ofId K p.ResidueField)
    ⟨p.algebraMap_residueField_injective, hp⟩).apply_symm_apply _

/-- The kernel of evaluation on the valuation ring is its closed point. -/
theorem rationalResidueAlgHom_ker :
    RingHom.ker (p.rationalResidueAlgHom hp).toRingHom =
      IsLocalRing.maximalIdeal p.toValuationSubring :=
  IsLocalRing.ker_eq_maximalIdeal _
    (fun x => ⟨algebraMap K p.toValuationSubring x, (p.rationalResidueAlgHom hp).commutes x⟩)

end AlgebraicCurve.Place

namespace AlgebraicCurve.CurveModel

universe u v

/-- The same residue homomorphism computed on the model stalk is the actual
point's local coefficient map. -/
theorem pointEquivPlace_rationalResidueAlgHom_stalkValuationEquiv
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (M : CurveModel K F)
    (x : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _})
    (a : M.C.presheaf.stalk (x.val (IsLocalRing.closedPoint K))) :
    (M.pointEquivPlace x).rationalResidueAlgHom (M.isRational_pointEquivPlace x)
        (M.stalkValuationEquiv (pointEquivClosedPoint M.toBase x) a) =
      (Scheme.stalkClosedPointTo x.val).hom a := by
  let v := M.pointEquivPlace x
  let hp : v.IsRational := M.isRational_pointEquivPlace x
  let e := M.stalkValuationEquiv (pointEquivClosedPoint M.toBase x)
  change v.rationalResidueAlgHom hp (e a) = (Scheme.stalkClosedPointTo x.val).hom a
  apply v.algebraMap_residueField_injective
  obtain ⟨ha, hres, _⟩ :=
    M.ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo x a
  let b : v.toValuationSubring := ⟨_, ha⟩
  have he : (e a : v.toValuationSubring) = b :=
    Subtype.ext (M.stalkValuationEquiv_coe (pointEquivClosedPoint M.toBase x) a)
  calc
    algebraMap K v.ResidueField (v.rationalResidueAlgHom hp (e a)) =
        IsLocalRing.residue v.toValuationSubring (e a) :=
      v.algebraMap_rationalResidueAlgHom hp (e a)
    _ = IsLocalRing.residue v.toValuationSubring b :=
      congrArg (IsLocalRing.residue v.toValuationSubring) he
    _ = algebraMap K v.ResidueField ((Scheme.stalkClosedPointTo x.val).hom a) := hres

end AlgebraicCurve.CurveModel
