/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue
public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq

/-! # Residue coordinates and sections of degree one -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

/-- Identify the residue field at a closed point with that of its associated place. -/
noncomputable def residuePlaceEquiv {K : Type u} [Field K] {F : Type v} [Field F]
    [Algebra K F] (M : CurveModel K F) (x : closedPoints M.C) :
    let _ : Algebra K (M.C.residueField x.val) := (Modulus.residueBase M.toBase x.val).toAlgebra
    M.C.residueField x.val ≃ₐ[K] (M.placeOfPoint x).ResidueField := by
  intro base
  let e := M.stalkValuationEquiv x
  have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  exact AlgEquiv.ofCommutes (e := IsLocalRing.ResidueField.mapEquiv e) (by
      intro a
      change IsLocalRing.ResidueField.map e.toRingHom (Modulus.residueBase M.toBase x.val a) =
        algebraMap K (M.placeOfPoint x).ResidueField a
      rw [Modulus.residueBase_apply, IsLocalRing.ResidueField.map_residue]
      apply congrArg (IsLocalRing.residue (M.placeOfPoint x).toValuationSubring)
      apply Subtype.ext
      change ((M.stalkValuationEquiv x (Modulus.stalkBase M.toBase x.val a) :
        (M.placeOfPoint x).toValuationSubring) : F) = algebraMap K F a
      rw [M.stalkValuationEquiv_coe]
      change M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField
        ((M.C.presheaf.germ ⊤ x.val trivial).hom
          (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a)))) = _
      rw [← baseToFunctionField_apply_eq_algebraMap_stalk M.toBase x.val a,
        ← M.ffEquiv_algebraMap, RingEquiv.symm_apply_apply])

theorem exists_comp_toBase_eq_id_and_base_closedPoint_eq_of_deg_eq_one
    {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) (x : closedPoints M.C) (hx : (M.placeOfPoint x).deg = 1) :
    ∃ pt : Spec (CommRingCat.of K) ⟶ M.C,
      pt ≫ M.toBase = 𝟙 _ ∧ pt.base (IsLocalRing.closedPoint K) = x.val := by
  let : Algebra K (M.C.residueField x.val) := (Modulus.residueBase M.toBase x.val).toAlgebra
  let e := M.residuePlaceEquiv x
  let ρ := CommRingCat.ofHom (Modulus.residueBase M.toBase x.val)
  have : IsIso ρ := by
    apply (ConcreteCategory.isIso_iff_bijective ρ).mpr
    refine ⟨ρ.hom.injective, fun y => ?_⟩
    obtain ⟨a, ha⟩ :=
      (M.placeOfPoint x).deg_eq_one_iff_surjective_algebraMap_residueField.mp hx (e y)
    exact ⟨a, e.injective ((e.commutes a).trans ha)⟩
  refine ⟨Spec.map (inv ρ) ≫ M.C.fromSpecResidueField x.val, ?_,
    M.C.fromSpecResidueField_apply x.val _⟩
  rw [Category.assoc, Modulus.fromSpecResidueField_comp_residueBase, ← Spec.map_comp]
  change Spec.map (ρ ≫ inv ρ) = _
  rw [IsIso.hom_inv_id, Spec.map_id]

end AlgebraicCurve.CurveModel
