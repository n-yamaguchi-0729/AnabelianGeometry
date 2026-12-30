/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.IsClosedSetOfFibreModuleIsoUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Separatedness detected by the identity locus of a difference class -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian MonoidalCategory

section Criterion

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {t : T ⟶ Spec (.of R)}
  {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}

theorem RepresentsRelSubPic.exists_difference
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D) (a b : SchemeHomOver t D.toBase) :
    ∃ M : RigidifiedLineBundle c ε t, P.toSubPicCondition.P t M ∧
      ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ T),
        Nonempty (fibreModule c t s M.L ≅ 𝟙_ _) ↔ s ≫ a.val = s ≫ b.val := by
  let X := op (Over.mk t)
  let := P.commGroupObj X
  let E := h.representableBy.homEquiv (X := X.unop)
  let f := schemeHomOverToOverHom a
  let g := schemeHomOverToOverHom b
  let z := E f / E g
  let M : RigidifiedLineBundle c ε t := z.val.out
  have mem : P.toSubPicCondition.P t M := by
    have hz := z.property
    rw [← Quotient.out_eq z.val] at hz
    exact hz
  refine ⟨M, mem, ?_⟩
  intro K _ s
  let Y := op (Over.mk (s ≫ t))
  let := P.commGroupObj Y
  let u : Y.unop ⟶ X.unop := Over.homMk s rfl
  let r : (relSubPicPresheaf c ε P.toSubPicCondition).obj X →*
      (relSubPicPresheaf c ε P.toSubPicCondition).obj Y :=
    ((relSubPicCommGrpPresheaf c ε P).map u.op).hom
  have test : Nonempty (fibreModule c t s M.L ≅ 𝟙_ _) ↔ r z = 1 := by
    rw [fibreModule_trivial_iff]
    have rep : z = ⟨Quotient.mk _ M, mem⟩ := Subtype.ext (Quotient.out_eq _).symm
    rw [rep]
    exact ⟨fun hM => Subtype.ext (Quotient.sound hM), fun hz =>
      Quotient.exact (congrArg Subtype.val hz)⟩
  rw [test, show r z = r (E f) / r (E g) from map_div r _ _, div_eq_one]
  change (relSubPicPresheaf c ε P.toSubPicCondition).map u.op (h.representableBy.homEquiv f) =
    (relSubPicPresheaf c ε P.toSubPicCondition).map u.op (h.representableBy.homEquiv g) ↔ _
  rw [← h.representableBy.homEquiv_comp, ← h.representableBy.homEquiv_comp, Equiv.apply_eq_iff_eq]
  exact ⟨fun eq => congrArg (fun i => i.left) eq, fun eq => Over.OverMorphism.ext eq⟩

theorem RepresentsRelSubPic.isSeparated_of_closed_triviality
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D) [LocallyOfFiniteType D.toBase]
    (closed : ∀ {U : Scheme.{u}} (u : U ⟶ Spec (.of R)) [LocallyOfFiniteType u]
      (M : RigidifiedLineBundle c ε u), P.toSubPicCondition.P u M →
      IsClosed {x : U | ∃ (K : Type u) (_ : Field K) (s : Spec (.of K) ⟶ U),
        s.base (IsLocalRing.closedPoint K) = x ∧ Nonempty (fibreModule c u s M.L ≅ 𝟙_ _)}) :
    IsSeparated D.toBase := by
  let d := D.toBase
  let u := pullback.fst d d ≫ d
  obtain ⟨M, mem, compare⟩ := h.exists_difference (P := P) (t := u)
    ⟨pullback.fst d d, rfl⟩ ⟨pullback.snd d d, pullback.condition.symm⟩
  have locus := closed u M mem
  refine ⟨IsClosedImmersion.of_isPreimmersion _ ?_⟩
  refine Eq.mp (congrArg IsClosed ?_) locus
  ext x
  constructor
  · rintro ⟨K, _, s, rfl, trivial⟩
    have equal : s ≫ pullback.fst d d = s ≫ pullback.snd d d := (compare K s).mp trivial
    let q := s ≫ pullback.fst d d
    have factor : q ≫ pullback.diagonal d = s := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact equal
    exact ⟨q (IsLocalRing.closedPoint K), congrArg
      (fun a : Spec (.of K) ⟶ pullback d d => a (IsLocalRing.closedPoint K)) factor⟩
  · rintro ⟨y, rfl⟩
    let k := D.P.residueField y
    let s := D.P.fromSpecResidueField y
    refine ⟨k, inferInstance, s ≫ pullback.diagonal d, ?_, (compare k _).mpr ?_⟩
    · exact congrArg (pullback.diagonal d).base
        (Scheme.fromSpecResidueField_apply y (IsLocalRing.closedPoint k))
    · change (s ≫ pullback.diagonal d) ≫ pullback.fst d d =
        (s ≫ pullback.diagonal d) ≫ pullback.snd d d
      rw [Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]

end Criterion

theorem isSeparated_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [LocallyOfFiniteType D.toBase] :
    IsSeparated D.toBase :=
  h.isSeparated_of_closed_triviality (P := algEquivZeroGroupCut c ε)
    (fun t _ M hM => isClosed_setOf_exists_fibreModule_iso_unit R c ε h𝔉 t M hM)

end AlgebraicGeometry.RelPicard

end
