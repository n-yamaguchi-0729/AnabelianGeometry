/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.RingTheory.Ramification.UnramifiedDVR
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.Etale.Neighborhoods
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.CommonAffineOpenOfDimensionOnePointsFiniteComponents
public import Nyll.SchemeTheory.Morphisms.SmoothSectionLifting
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFinite
import Mathlib.CategoryTheory.LiftingProperties.Basic

/-! # Affine neighborhoods and finite étale DVR lifts of smooth points -/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace IsLocalRing

universe u

private lemma finiteSpecialGenerics {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ Spec (.of R)) :
    Set.Finite {x : X | f x = closedPoint R ∧ ∀ y : X, y ⤳ x → f y = closedPoint R → y = x} := by
  let F : Set X := f ⁻¹' {closedPoint R}
  have hF : IsClosed F := (isClosed_singleton_closedPoint R).preimage f.continuous
  have : QuasiSober F := hF.isClosedEmbedding_subtypeVal.quasiSober
  have finite : (genericPoints F).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  refine (finite.image (Subtype.val : F → X)).subset ?_
  rintro x ⟨hx, maximal⟩
  let v : F := ⟨x, hx⟩
  let C : irreducibleComponents F :=
    ⟨irreducibleComponent v, irreducibleComponent_mem_irreducibleComponents v⟩
  let η := genericPoints.ofComponent C
  have h : η.val ⤳ v :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  exact ⟨η.val, η.property, maximal _ (h.map continuous_subtypeVal) η.val.property⟩

theorem exists_isAffineOpen_forall_mem_of_forall_specializes_of_smooth_of_isDiscreteValuationRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f] [QuasiCompact f] :
    ∃ U : X.Opens, IsAffineOpen U ∧
      ∀ x : X, (∀ y : X, y ⤳ x → f.base y = f.base x → y = x) → x ∈ U := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  let S : Set X := genericPoints X ∪
    {x : X | f x = closedPoint R ∧ ∀ y : X, y ⤳ x → f y = closedPoint R → y = x}
  have finite : S.Finite :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).union
      (finiteSpecialGenerics f)
  let : Fintype S := finite.fintype
  have dimension (x : S) : Ring.KrullDimLE 1 (X.presheaf.stalk x.val) := by
    rcases x.property with gen | ⟨closed, maximal⟩
    · apply Ring.krullDimLE_iff.mpr
      rw [(ringKrullDim_stalk_eq_zero_iff_mem_genericPoints X x.val).mpr gen, Nat.cast_one]
      exact zero_le_one
    · obtain ⟨dom, dvr⟩ :=
        Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R f x.val closed maximal
      infer_instance
  obtain ⟨U, aff, covers⟩ :=
    exists_isAffineOpen_containing_of_stalk_krullDimLE_one_of_finite_components X
      (fun U _ => by
        have : NoetherianSpace U := NoetherianSpace.set (U : Set X)
        exact NoetherianSpace.finite_irreducibleComponents) (Subtype.val : S → X)
      (fun _ => inferInstance) dimension
  refine ⟨U, aff, fun x hx => covers ⟨x, ?_⟩⟩
  by_cases h : (f x).asIdeal = ⊥
  · left
    apply (mem_genericPoints_iff_isMax X x).mpr
    intro y le
    have spec := Scheme.le_iff_specializes.mp le
    have hle : (f y).asIdeal ≤ (f x).asIdeal :=
      (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr
        ((PrimeSpectrum.le_iff_specializes _ _).mpr (spec.map f.continuous))
    have equal : f y = f x :=
      PrimeSpectrum.ext (le_antisymm hle (by rw [h]; exact bot_le))
    exact (hx y spec equal).le
  · have e : f x = closedPoint R :=
      PrimeSpectrum.ext (eq_maximalIdeal (Ideal.IsPrime.isMaximal_of_ne_bot (f x).isPrime h))
    exact Or.inr ⟨e, fun y hy ey => hx y hy (ey.trans e.symm)⟩

end AlgebraicGeometry

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

open IsLocalRing

/-- Smooth morphisms lift against the closed point of a Henselian local scheme. -/
private lemma smoothResidueLifting (A : Type u) [CommRing A] [HenselianLocalRing A]
    {X Y : Scheme.{u}} (p : X ⟶ Y) [Smooth p] :
    HasLiftingProperty (Spec.algebraMap A (ResidueField A)) p := by
  refine ⟨fun {a b} sq => ?_⟩
  let i := Spec.algebraMap A (ResidueField A)
  let point := pullback.lift a i sq.w
  have over : point ≫ pullback.snd p b = i := pullback.lift_snd _ _ _
  obtain ⟨sectionMap, retraction, closed⟩ :=
    Smooth.exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing (pullback.snd p b) point over
  refine CommSq.HasLift.mk' ⟨sectionMap ≫ pullback.fst p b, ?_, ?_⟩
  · change i ≫ sectionMap ≫ pullback.fst p b = a
    have h : i ≫ sectionMap = point := closed
    rw [← Category.assoc, h]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc, retraction, Category.id_comp]

theorem Smooth.exists_finite_etale_dvr_specMap_comp_eq_of_isSeparable_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (k' : Type u) [Field k'] [Algebra (IsLocalRing.ResidueField R) k']
    [FiniteDimensional (IsLocalRing.ResidueField R) k'] [Algebra.IsSeparable
      (IsLocalRing.ResidueField R) k']
    (x₀ : Spec (CommRingCat.of k') ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom
      ((algebraMap (IsLocalRing.ResidueField R) k').comp (IsLocalRing.residue R)))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : HenselianLocalRing R')
      (φ : k' ≃ₐ[IsLocalRing.ResidueField R] IsLocalRing.ResidueField R')
      (s : Spec (CommRingCat.of R') ⟶ X),
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' ∧
      s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ∧
      Spec.map (CommRingCat.ofHom (algebraMap R' (IsLocalRing.ResidueField R'))) ≫ s =
        Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫ x₀ := by
  obtain ⟨A, ring, dom, dvr, alg, fin, et, flat, localMap, ideal, ⟨e⟩⟩ :=
    IsDiscreteValuationRing.exists_finite_etale_dvr_map_maximalIdeal_eq_residueField_algEquiv R k'
  have hens : HenselianLocalRing A :=
    HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R) (S := A)
  let a := Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ x₀
  let i := Spec.algebraMap A (ResidueField A)
  let b := Spec.algebraMap R A
  have square : CommSq a i f b := by
    constructor
    dsimp only [a, b, i, Spec.algebraMap]
    rw [Category.assoc, hx₀, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    change e (algebraMap (ResidueField R) k' (residue R r)) =
      algebraMap A (ResidueField A) (algebraMap R A r)
    rw [AlgEquiv.commutes, ResidueField.algebraMap_residue]
    rfl
  have : HasLiftingProperty i f := smoothResidueLifting A f
  exact ⟨A, ring, dom, dvr, alg, fin, et, flat, localMap, hens, e, square.lift, ideal,
    square.fac_right, square.fac_left⟩

theorem Smooth.exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (V : X.Opens) (x : X) (hx : f.base x = IsLocalRing.closedPoint R) (hxV : x ∈ V) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : HenselianLocalRing R')
      (a : Spec (CommRingCat.of R') ⟶ X),
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' ∧
      a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ∧
      a.base (IsLocalRing.closedPoint R') ∈ V := by
  let g := V.ι ≫ f
  let k := ResidueField R
  let r := Spec.map (CommRingCat.ofHom (residue R))
  have hx' : g ⟨x, hxV⟩ = r (closedPoint k) :=
    hx.trans (comap_closedPoint (residue R)).symm
  obtain ⟨v, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := g) (g := r) ⟨x, hxV⟩ (closedPoint k) hx'
  have : Nonempty ↥(pullback g r) := ⟨v⟩
  obtain ⟨L, field, alg, fin, sep, t, ht⟩ :=
    exists_isSeparable_specMap_comp_eq_of_smooth_of_nonempty k (pullback.snd g r)
  let z := t ≫ pullback.fst g r
  have hz : z ≫ g = Spec.map (CommRingCat.ofHom
      ((algebraMap k L).comp (residue R))) := by
    dsimp only [z]
    rw [Category.assoc, pullback.condition, ← Category.assoc, ht]
    exact (Spec.map_comp (CommRingCat.ofHom (residue R))
      (CommRingCat.ofHom (algebraMap k L))).symm
  obtain ⟨A, ring, dom, dvr, str, finite, et, flat, loc, hens, _, lift, ideal, base, _⟩ :=
    Smooth.exists_finite_etale_dvr_specMap_comp_eq_of_isSeparable_of_henselianLocalRing g L z hz
  exact ⟨A, ring, dom, dvr, str, finite, et, flat, loc, hens, lift ≫ V.ι, ideal,
    (Category.assoc lift V.ι f).trans base, (lift (closedPoint A)).property⟩

end AlgebraicGeometry
