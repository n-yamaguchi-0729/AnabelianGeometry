/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Points.AlgEquivPointPlaceCompHomEqAlgAutSmulPointPlace
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Nyll.SchemeTheory.FunctionFields.Functoriality
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
import Nyll.AlgebraicCurves.Models.Points.PointPlaceCompEqCongrRingEquiv

/-! # Pullback through a finite surjection, computed on the generic residue field -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace

universe u v w

/-- A finite dominant morphism of integral schemes induces a finite extension
of their function fields, via the residue fields at the generic points. -/
theorem AlgebraicGeometry.functionFieldMap_finite_of_isFinite
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] : (AlgebraicGeometry.functionFieldMap f).Finite := by
  have h : (f.residueFieldMap (genericPoint X)).hom.Finite :=
    (isClosed_asFiber_iff_finite_residueField f _).mp isClosed_singleton
  have viaResidue := h.comp (genericResidueEquivOfDominant f).finite
  rw [residueFieldMap_comp_genericResidueEquivOfDominant] at viaResidue
  let e := genericResidueEquiv X
  have cancel : e.symm.toRingHom.comp
      (e.toRingHom.comp (AlgebraicGeometry.functionFieldMap f)) =
        AlgebraicGeometry.functionFieldMap f :=
    RingHom.ext fun _ => e.symm_apply_apply _
  exact (congrArg RingHom.Finite cancel).mp (e.symm.finite.comp viaResidue)

namespace AlgebraicCurves.Models.Proofs
namespace CurveModel_exists_algHom_finiteAlong_pointEquivPlace_restrictAlong_of_isFinite

open AlgebraicCurves.Models.Proofs
open AlgebraicCurve.CurveModel.FunctionFieldPull

namespace AlgebraicCurve.FFLeg

variable (k : Type u) [Field k] [IsAlgClosed k]
  {L : Type v} {L' : Type w} [Field L] [Field L'] [Algebra k L] [Algebra k L']
  (M : CurveModel k L) (M' : CurveModel k L')
  (d : M'.C ⟶ M.C) (hd : d ≫ M.toBase = M'.toBase)

omit [IsAlgClosed k] in
theorem specializes_genericPoint (hsurj : Function.Surjective d.base) :
    d.base (genericPoint M'.C) ⤳ genericPoint M.C := by
  exact specializes_of_eq (d.map_genericPoint_of_denseRange hsurj.denseRange)

/-- Field embedding induced by the dominant morphism. -/
noncomputable def phi (hsurj : Function.Surjective d.base) : L →ₐ[k] L' := by
  have : IsDominant d := ⟨hsurj.denseRange⟩
  refine { toRingHom := M'.ffEquiv.symm.toRingHom.comp
             ((AlgebraicGeometry.functionFieldMap d).comp M.ffEquiv.toRingHom)
           commutes' := ?_ }
  intro b
  apply M'.ffEquiv.injective
  change M'.ffEquiv (M'.ffEquiv.symm
    (pull d (specializes_genericPoint k M M' d hsurj) (M.ffEquiv (algebraMap k L b)))) = _
  rw [RingEquiv.apply_symm_apply, M'.ffEquiv_algebraMap, M.ffEquiv_algebraMap]
  exact pull_baseToFunctionField d (specializes_genericPoint k M M' d hsurj) M'.toBase M.toBase hd b

omit [IsAlgClosed k] in
theorem phi_apply (hsurj : Function.Surjective d.base) (x : L) :
    phi k M M' d hd hsurj x = M'.ffEquiv.symm (pull d (specializes_genericPoint k M M' d hsurj)
      (M.ffEquiv x)) := rfl
omit [IsAlgClosed k] in
theorem phi_germ (hsurj : Function.Surjective d.base)
    (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)] [Nonempty (Scheme.Opens.toScheme (d ⁻¹ᵁ
      U))] (t : Γ(M.C, U)) :
    phi k M M' d hd hsurj (M.ffEquiv.symm (M.C.germToFunctionField U t)) =
      M'.ffEquiv.symm (M'.C.germToFunctionField (d ⁻¹ᵁ U) ((d.app U).hom t)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  have mem : genericPoint M.C ∈ U :=
    ((genericPoint_spec M.C).mem_open_set_iff U.isOpen).mpr ⟨x.val, trivial, x.property⟩
  exact congrArg M'.ffEquiv.symm
    ((congrArg (fun z => pull d (specializes_genericPoint k M M' d hsurj) z)
      (M.ffEquiv.apply_symm_apply _)).trans
      (pull_germ d (specializes_genericPoint k M M' d hsurj) U mem t))

omit [IsAlgClosed k] in
theorem finiteAlong_phi [IsFinite d] (hsurj : Function.Surjective d.base) : FiniteAlong k (phi k M
  M' d hd hsurj) := by
  have : IsDominant d := ⟨hsurj.denseRange⟩
  exact M'.ffEquiv.symm.finite.comp
    ((AlgebraicGeometry.functionFieldMap_finite_of_isFinite d).comp M.ffEquiv.finite)

omit [IsAlgClosed k] in
theorem isIntegral_phi [IsFinite d] (hsurj : Function.Surjective d.base) : (phi k M M' d hd
  hsurj).toRingHom.IsIntegral :=
  (show (phi k M M' d hd hsurj).toRingHom.Finite from
    finiteAlong_phi k M M' d hd hsurj).to_isIntegral

theorem point_compat [IsFinite d] (hsurj : Function.Surjective d.base) (R : Place k L') :
    (M.pointEquivPlace.symm (R.restrictAlong (phi k M M' d hd hsurj) (isIntegral_phi k M M' d hd
      hsurj))).val =
      (M'.pointEquivPlace.symm R).val ≫ d := by
  have : IsDominant d := ⟨hsurj.denseRange⟩
  let a := phi k M M' d hd hsurj
  have pullback : M'.ffEquiv.toRingHom.comp (a.toRingHom.comp M.ffEquiv.symm.toRingHom) =
      AlgebraicGeometry.functionFieldMap d := by
    ext z
    change M'.ffEquiv (M'.ffEquiv.symm
      (AlgebraicGeometry.functionFieldMap d (M.ffEquiv (M.ffEquiv.symm z)))) = _
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let p := M'.pointEquivPlace.symm R
  let q : {q : Spec (.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _} :=
    ⟨p.val ≫ d, by rw [Category.assoc, hd]; exact p.property⟩
  suffices H : M.pointEquivPlace q = R.restrictAlong a (isIntegral_phi k M M' d hd hsurj) from
    congrArg Subtype.val (M.pointEquivPlace.symm_apply_eq.mpr H.symm)
  refine CurveModel.imagePlaceOfSquare M' M d a.toRingHom ?_ p q
    (Scheme.Hom.comp_apply p.val d _) _ ?_
  · rw [pullback, functionFieldMap_fromSpecStalk]
  · intro b hb
    change a b ∈ R.toValuationSubring
    simpa only [p, Equiv.apply_symm_apply] using! hb

end AlgebraicCurve.FFLeg
end CurveModel_exists_algHom_finiteAlong_pointEquivPlace_restrictAlong_of_isFinite
end AlgebraicCurves.Models.Proofs

namespace AlgebraicCurve

open AlgebraicCurves.Models.Proofs
open CurveModel_exists_algHom_finiteAlong_pointEquivPlace_restrictAlong_of_isFinite
open AlgebraicCurve.FFLeg

theorem CurveModel.exists_algHom_finiteAlong_pointEquivPlace_restrictAlong_of_isFinite
    (k : Type u) [Field k] [IsAlgClosed k]
    {L : Type v} {L' : Type w} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (M : CurveModel k L) (M' : CurveModel k L')
    (d : M'.C ⟶ M.C) (hd : d ≫ M.toBase = M'.toBase) [IsFinite d] (hsurj : Function.Surjective
      d.base) :
    ∃ (φ : L →ₐ[k] L') (_hfin : FiniteAlong k φ) (hint : φ.toRingHom.IsIntegral),
      (∀ (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)] [Nonempty (Scheme.Opens.toScheme (d
        ⁻¹ᵁ U))]
        (t : Γ(M.C, U)),
        φ (M.ffEquiv.symm (M.C.germToFunctionField U t)) =
          M'.ffEquiv.symm (M'.C.germToFunctionField (d ⁻¹ᵁ U) ((d.app U).hom t))) ∧
      ∀ R : Place k L',
        (M.pointEquivPlace.symm (R.restrictAlong φ hint)).val =
          (M'.pointEquivPlace.symm R).val ≫ d :=
  ⟨_, finiteAlong_phi k M M' d hd hsurj, isIntegral_phi k M M' d hd hsurj,
    fun U _ _ => phi_germ k M M' d hd hsurj U, point_compat k M M' d hd hsurj⟩

end AlgebraicCurve
