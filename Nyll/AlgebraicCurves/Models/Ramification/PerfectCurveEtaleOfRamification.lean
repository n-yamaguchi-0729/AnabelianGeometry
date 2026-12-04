/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.EtaleOfRamification
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.FieldTheory.Perfect

/-!
# The original unramified curve criterion over a perfect field

This is the exact proof of `CurveModel.finiteFlat_etale_of_ramificationIndex_eq_one`, with
its finite base hypothesis weakened to perfection. A closed-point residue field is a finite
extension of the perfect base. The actual finite curve map makes its residue extension
finite; thus that extension is separable. The rest of the original valuation-ring and stalk
argument is unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicCurves.Models.Proofs.Ramification

namespace AlgebraicCurve.CurveModel

universe u

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A finite flat map of the original curve models is étale if the original
finite separable function-field extension has ramification index one at
every place. The perfect ground field supplies residue separability. -/
theorem finiteFlat_etale_of_ramificationIndex_eq_one_of_perfectField
    {k F L : Type u} [Field k] [PerfectField k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (M : CurveModel k F) (N : CurveModel k L)
    (π : N.C ⟶ M.C) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (hgeneric : N.C.fromSpecStalk (genericPoint N.C) ≫ π =
      Spec.map (CommRingCat.ofHom
        (N.ffEquiv.toRingHom.comp
          ((algebraMap F L).comp M.ffEquiv.symm.toRingHom))) ≫
            M.C.fromSpecStalk (genericPoint M.C))
    (hunramified : ∀ w : Place k L, w.ramificationIndex F = 1) : Etale π := by
  have hη : π (genericPoint N.C) = genericPoint M.C := by
    have h := congrArg
      (fun q : Spec (.of N.C.functionField) ⟶ M.C =>
        q (IsLocalRing.closedPoint N.C.functionField)) hgeneric
    change π (N.C.fromSpecStalk (genericPoint N.C)
        (IsLocalRing.closedPoint N.C.functionField)) =
      M.C.fromSpecStalk (genericPoint M.C)
        ((Spec.map (CommRingCat.ofHom
          (N.ffEquiv.toRingHom.comp
            ((algebraMap F L).comp M.ffEquiv.symm.toRingHom))))
          (IsLocalRing.closedPoint N.C.functionField)) at h
    rw [Scheme.fromSpecStalk_closedPoint] at h
    rw [h, Subsingleton.elim
      ((Spec.map (CommRingCat.ofHom
        (N.ffEquiv.toRingHom.comp
          ((algebraMap F L).comp M.ffEquiv.symm.toRingHom))))
        (IsLocalRing.closedPoint N.C.functionField))
      (IsLocalRing.closedPoint M.C.functionField), Scheme.fromSpecStalk_closedPoint]
  have hdense : DenseRange π := by
    rw [DenseRange, dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro z
    apply (genericPoint_specializes z).mem_closed isClosed_closure
    exact subset_closure ⟨genericPoint N.C, hη⟩
  have hfield : π.functionFieldMap hdense = N.ffEquiv.toRingHom.comp
      ((algebraMap F L).comp M.ffEquiv.symm.toRingHom) := by
    have h : CommRingCat.ofHom (π.functionFieldMap hdense) =
        CommRingCat.ofHom (N.ffEquiv.toRingHom.comp
          ((algebraMap F L).comp M.ffEquiv.symm.toRingHom)) := by
      apply Spec.map_injective
      apply (cancel_mono (M.C.fromSpecStalk (genericPoint M.C))).mp
      rw [EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk π hdense]
      exact hgeneric
    exact congrArg CommRingCat.Hom.hom h
  have hformal : FormallyUnramified π := by
    apply HasRingHomProperty.of_stalkMap (P := @FormallyUnramified)
      RingHom.FormallyUnramified.ofLocalizationPrime
    intro y
    by_cases hy : y = genericPoint N.C
    · subst y
      have hsep : Algebra.FormallyUnramified F L :=
        Algebra.FormallyUnramified.of_isSeparable F L
      have hff : (π.functionFieldMap hdense).FormallyUnramified := by
        rw [hfield]
        exact ((RingHom.FormallyUnramified.of_surjective
          M.ffEquiv.symm.surjective).comp
            (RingHom.formallyUnramified_algebraMap.mpr hsep)).comp
              (RingHom.FormallyUnramified.of_surjective N.ffEquiv.surjective)
      unfold Scheme.Hom.functionFieldMap at hff
      rw [CommRingCat.hom_comp] at hff
      exact RingHom.FormallyUnramified.of_comp hff
    · have hyclosed : IsClosed ({y} : Set N.C) :=
        isClosed_singleton_of_ne_genericPoint N.toBase y hy
      have hxclosed : IsClosed ({π y} : Set M.C) := by
        simpa only [Set.image_singleton] using π.isClosedMap {y} hyclosed
      let x : closedPoints M.C := ⟨π y, hxclosed⟩
      let y' : closedPoints N.C := ⟨y, hyclosed⟩
      let A := M.C.presheaf.stalk (π y)
      let B := N.C.presheaf.stalk y
      let eA := HG1b.stalkEquivOfRange M x.1 (M.placeOfPoint x) (M.range_stalk_eq x)
      let eB := HG1b.stalkEquivOfRange N y (N.placeOfPoint y') (N.range_stalk_eq y')
      let : Algebra A B := (π.stalkMap y).hom.toAlgebra
      have : IsLocalHom (algebraMap A B) :=
        inferInstanceAs (IsLocalHom (π.stalkMap y).hom)
      have : Algebra.EssFiniteType A B := LocallyOfFiniteType.stalkMap π y
      have hcompat : ∀ a : A,
          ((eB (algebraMap A B a) : (N.placeOfPoint y').toValuationSubring) : L) =
            algebraMap F L ((eA a : (M.placeOfPoint x).toValuationSubring) : F) := by
        intro a
        change N.ffEquiv.symm
            (algebraMap (N.C.presheaf.stalk y) N.C.functionField (π.stalkMap y a)) =
          algebraMap F L
            (M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk (π y)) M.C.functionField a))
        rw [← π.functionFieldMap_algebraMap_stalk hdense y a, hfield]
        exact N.ffEquiv.symm_apply_apply _
      have hmax := Place.map_maximalIdeal_eq_of_ramificationIndex_eq_one_of_local_map
        (M.placeOfPoint x) (N.placeOfPoint y') eA eB hcompat (hunramified _)
      let : Algebra k (M.C.residueField (π y)) :=
        Scheme.pointResidueAlgebra M.toBase (π y)
      have : Module.Finite k (M.C.residueField (π y)) :=
        Scheme.pointResidueAlgebra_finite M.toBase (π y) hxclosed
      have : PerfectField (M.C.residueField (π y)) :=
        Algebra.IsAlgebraic.perfectField k
      have : PerfectField (IsLocalRing.ResidueField A) :=
        inferInstanceAs (PerfectField (M.C.residueField (π y)))
      have : Algebra.QuasiFinite A B :=
        (RingHom.quasiFinite_algebraMap).mp (π.quasiFiniteAt y)
      have : Algebra.QuasiFinite A (IsLocalRing.ResidueField B) :=
        Algebra.QuasiFinite.trans A B (IsLocalRing.ResidueField B)
      have : Algebra.QuasiFinite (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField B) :=
        Algebra.QuasiFinite.of_restrictScalars A _ _
      have : Module.Finite (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField B) := Module.Finite.of_quasiFinite
      have : Algebra.IsSeparable (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField B) := inferInstance
      exact Algebra.FormallyUnramified.of_map_maximalIdeal hmax
  exact Etale.of_formallyUnramified_of_flat π

end AlgebraicCurve.CurveModel
