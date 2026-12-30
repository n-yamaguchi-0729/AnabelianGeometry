/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import Nyll.SchemeTheory.Morphisms.GeometricallyConnectedDescent
import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

/-!
# Quotient fibres and subgroup action relations

Prove connectedness of quotient fibres, the subgroup-action equivalence relation, and separatedness.
-/

@[expose] public section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

/-- After pulling the quotient back along itself, its fibres are the
base changes of the kernel. Surjective descent therefore applies before
pulling the quotient back to any connected test scheme. -/
theorem connectedSpace_pullback_of_comp_eq_one_iff
    (k : Type u) [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [Mono i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    [GeometricallyConnected (i ≫ f)]
    (h : ℕ) [SmoothOfRelativeDimension h q.val] [Surjective q.val]
    {M : Scheme.{u}} (j : M ⟶ Q) [ConnectedSpace M] :
    ConnectedSpace ↥(pullback q.val j) := by
  have square := L.isPullback_action_of_comp_eq_one_iff k f i fQ LQ q hq hker
  have : GeometricallyConnected q.val :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @GeometricallyConnected) (Q := @Surjective) square.flip inferInstance
      (inferInstanceAs (GeometricallyConnected (pullback.snd (i ≫ f) f)))
  have : Smooth q.val := SmoothOfRelativeDimension.smooth h _
  infer_instance

section

variable {R : Type u} [CommRing R] {G N : Scheme.{u}} {f : G ⟶ Spec (.of R)}
    (L : RelativeGroupLaw R f) (i : N ⟶ G)

/-- Evaluate the action at an arbitrary arrow into the product. -/
theorem action_eval {T : Scheme.{u}} (φ : T ⟶ pullback (i ≫ f) f) (t : T ⟶ Spec (CommRingCat.of R))
    (ht : φ ≫ actionSource f i = t) :
    φ ≫ L.action i =
      (L.mul t ⟨φ ≫ pullback.fst (i ≫ f) f ≫ i, by rw [← ht, Category.assoc, Category.assoc,
        pullback.condition]⟩
        ⟨φ ≫ pullback.snd (i ≫ f) f, by rw [← ht, Category.assoc]⟩).val := by
  exact congrArg Subtype.val
    (L.mul_natural _ t φ ht (L.actionFstPoint i) (L.actionSndPoint i))

/-- Any relation given on points by left translations along a homomorphism is
an equivalence, including the relation restricted to a slice. -/
theorem orbit_equivalence (LN : RelativeGroupLaw R (i ≫ f)) (hi : LN.IsHom L ⟨i, rfl⟩)
    {T : Scheme.{u}} {X : Type*} (p : X → (T ⟶ G)) (r : X → X → Prop)
    (test : ∀ (t : T ⟶ Spec (.of R)) (x y : X) (a : SchemeHomOver t f), a.val = p x →
      (r x y ↔ ∃ n : SchemeHomOver t (i ≫ f),
        (L.mul t (NeronModelInfra.schemeHomOverComp n ⟨i, rfl⟩) a).val = p y)) :
    _root_.Equivalence r := by
  constructor
  · intro x
    apply (test (p x ≫ f) x x ⟨p x, rfl⟩ rfl).mpr
    exact ⟨LN.one _, by rw [hi.one, L.one_mul]⟩
  · intro x y hxy
    let t := p x ≫ f
    let a : SchemeHomOver t f := ⟨p x, rfl⟩
    obtain ⟨n, hn⟩ := (test t x y a rfl).mp hxy
    apply (test t y x (L.mul t (NeronModelInfra.schemeHomOverComp n ⟨i, rfl⟩) a) hn).mpr
    exact ⟨LN.inv t n, by rw [hi.inv, ← L.mul_assoc, L.inv_mul_cancel, L.one_mul]⟩
  · intro x y z hxy hyz
    let t := p x ≫ f
    let a : SchemeHomOver t f := ⟨p x, rfl⟩
    obtain ⟨n, hn⟩ := (test t x y a rfl).mp hxy
    obtain ⟨m, hm⟩ := (test t y z (L.mul t (NeronModelInfra.schemeHomOverComp n ⟨i,
      rfl⟩) a) hn).mp hyz
    apply (test t x z a rfl).mpr
    exact ⟨LN.mul t m n, by rw [hi.mul, L.mul_assoc]; exact hm⟩

open scoped CategoryTheory.MonObj in
open CategoryTheory.MonoidalCategory in
/-- The graph is the product inclusion followed by a shear automorphism. -/
private theorem isClosedImmersion_action_pair [IsClosedImmersion i]
    (h : pullback.snd (i ≫ f) f ≫ f = L.action i ≫ f) :
    IsClosedImmersion (pullback.lift (pullback.snd (i ≫ f) f) (L.action i) h) := by
  let X := Over.mk f
  let : GrpObj X := L.grpObjOverMk
  let p := CartesianMonoidalCategory.fst X X
  let q := CartesianMonoidalCategory.snd X X
  let shear := CartesianMonoidalCategory.lift q (p * q)
  have : IsIso shear := by
    refine ⟨CartesianMonoidalCategory.lift (q * p⁻¹) p, ?_, ?_⟩
    · rw [CartesianMonoidalCategory.comp_lift, MonObj.comp_mul, GrpObj.comp_inv,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst,
        mul_inv_cancel_right, CartesianMonoidalCategory.lift_fst_snd]
    · rw [CartesianMonoidalCategory.comp_lift, MonObj.comp_mul,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
        inv_mul_cancel_right, CartesianMonoidalCategory.lift_fst_snd]
  let j := pullback.map (i ≫ f) f f f i (𝟙 G) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : MorphismProperty.IsStableUnderComposition (@IsClosedImmersion.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : IsClosedImmersion j :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance inferInstance rfl
      (Category.id_comp _).symm
  let s := (Over.forget (Spec (.of R))).mapIso (asIso shear)
  have decomposition : pullback.lift (pullback.snd (i ≫ f) f) (L.action i) h =
      j ≫ s.hom := by
    have fst : s.hom ≫ pullback.fst f f = pullback.snd f f :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst q (p * q))
    have snd : s.hom ≫ pullback.snd f f = (p * q).left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd q (p * q))
    have jSnd : j ≫ pullback.snd f f = pullback.snd (i ≫ f) f := by
      dsimp only [j, pullback.map]
      rw [pullback.lift_snd, Category.comp_id]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, fst, jSnd]
    · rw [pullback.lift_snd, Category.assoc, snd]
      have nat := L.mul_natural _ _ j rfl
        (overHomEquivSchemeHomOver _ f p) (overHomEquivSchemeHomOver _ f q)
      rw [← L.overHomEquivSchemeHomOver_mul] at nat
      refine Eq.trans ?_ (congrArg Subtype.val nat).symm
      rw [L.action_def]
      apply L.mul_val_congr
      · change pullback.fst (i ≫ f) f ≫ i = j ≫ pullback.fst f f
        dsimp only [j, pullback.map]
        rw [pullback.lift_fst]
      · exact jSnd.symm
  rw [decomposition]
  infer_instance

end

theorem action_shear_and_equivalence_of_isClosedImmersion
    {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)} (L :
      RelativeGroupLaw R f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw R (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    L.action i ≫ f = CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ f ∧
    (∃ σ : CategoryTheory.Limits.pullback (i ≫ f) f ≅ CategoryTheory.Limits.pullback (i ≫ f) f,
      σ.hom ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = L.action i ∧
      σ.hom ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) f = CategoryTheory.Limits.pullback.fst (i ≫
        f) f) ∧
    (∀ {T : Scheme.{u}} (a b : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f),
      a ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = b ≫ CategoryTheory.Limits.pullback.snd (i ≫
        f) f → a ≫ L.action i = b ≫ L.action i → a = b) ∧
    (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ G =>
      ∃ φ : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f, φ ≫ CategoryTheory.Limits.pullback.snd (i
        ≫ f) f = x ∧ φ ≫ L.action i = y) := by
  obtain ⟨s, fst, snd⟩ := L.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul (i ≫ f) ⟨i, rfl⟩
  refine ⟨L.action_over i, ⟨s, ?_, fst⟩, ?_, ?_⟩
  · rw [snd, L.action_def]
    exact L.mul_val_congr rfl rfl
  · intro T a b ha hb
    have closed := isClosedImmersion_action_pair L i (L.action_over i).symm
    apply (cancel_mono (pullback.lift (pullback.snd (i ≫ f) f) (L.action i)
      (L.action_over i).symm)).mp
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst] using ha
    · simpa only [Category.assoc, pullback.lift_snd] using hb
  · intro T
    apply orbit_equivalence L i LN hi (T := T) (fun x : T ⟶ G => x)
    intro t x y a hx
    change a.val = x at hx
    subst x
    constructor
    · rintro ⟨φ, source, target⟩
      have over : φ ≫ actionSource f i = t :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) source).trans a.property)
      refine ⟨⟨φ ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition]; exact over⟩, ?_⟩
      rw [← target, action_eval L i φ t over]
      exact L.mul_val_congr (Category.assoc _ _ _) source.symm
    · rintro ⟨n, hn⟩
      let φ := pullback.lift n.val a.val (n.property.trans a.property.symm)
      refine ⟨φ, pullback.lift_snd _ _ _, ?_⟩
      have over : φ ≫ actionSource f i = t := by
        unfold actionSource
        rw [← Category.assoc, pullback.lift_snd, a.property]
      rw [action_eval L i φ t over]
      refine Eq.trans ?_ hn
      apply L.mul_val_congr
      · exact pullback.lift_fst_assoc _ _ _ i
      · exact pullback.lift_snd _ _ _

theorem isSeparated_and_quasiCompact_of_isPullback_action_of_surjective
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q) (hq : q ≫ fQ = f)
    [Flat q] [LocallyOfFinitePresentation q] [QuasiCompact q] [Surjective q]
    (hR : IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q q) :
    IsSeparated fQ ∧ QuasiCompact fQ := by
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace Q := q.surjective.compactSpace q.continuous
  refine ⟨?_, quasiCompact_of_compactSpace fQ⟩
  subst f
  let cover := pullback.map (q ≫ fQ) (q ≫ fQ) fQ fQ q q (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)
  have : MorphismProperty.IsStableUnderComposition (@Surjective.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative
      (fun {_ _ : Scheme.{u}} h => Surjective h)).toIsStableUnderComposition
  have fpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) cover :=
    ⟨⟨MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance rfl rfl,
      MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance rfl rfl⟩,
      MorphismProperty.pullbackMap (P := @QuasiCompact) inferInstance inferInstance rfl rfl⟩
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @IsClosedImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (pullback_map_diagonal_isPullback q q fQ).flip fpqc ?_⟩
  let graph := pullback.lift (pullback.snd (i ≫ q ≫ fQ) (q ≫ fQ)) (L.action i)
    (L.action_over i).symm
  have : IsClosedImmersion graph := isClosedImmersion_action_pair L i (L.action_over i).symm
  let d := pullback.map q q (q ≫ fQ) (q ≫ fQ) (𝟙 G) (𝟙 G) fQ
    (Category.id_comp _).symm (Category.id_comp _).symm
  have factor : d = hR.isoPullback.inv ≫ graph := by
    rw [Iso.eq_inv_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, hR.isoPullback_hom_fst,
        pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, hR.isoPullback_hom_snd,
        pullback.lift_snd]
  change IsClosedImmersion d
  rw [factor]
  infer_instance

end GoodReductionJacobian.RelativeGroupLaw
end
