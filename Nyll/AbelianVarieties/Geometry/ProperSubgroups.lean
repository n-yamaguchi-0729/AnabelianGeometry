/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.Geometry.PartialActions.Affineness
public import Nyll.AbelianVarieties.Geometry.PartialActions.Basic
public import Nyll.AbelianVarieties.Geometry.PartialActions.StableLocus
public import Nyll.AbelianVarieties.Geometry.Quotients.Action
public import Nyll.AbelianVarieties.Geometry.Quotients.Descent
public import Nyll.AbelianVarieties.Geometry.Subgroups
public import Nyll.AbelianVarieties.Geometry.Torsion.Degree
public import Nyll.AbelianVarieties.Geometry.Torsion.Trace
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.Etale.Neighborhoods
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcAffine
public import Nyll.SchemeTheory.LocalGeometry.Points
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.GeometricallyConnectedIdentityComponent
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.IrreducibleIdentityComponentIndex
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import Mathlib.Algebra.Group.TypeTags.Hom
import Nyll.ProCGroups.Abelian.AddMonoidHomNsmulEqZeroApplyEq

/-!
# Proper subgroups and the affine part of a commutative algebraic group

Lift affine subgroups through a quotient, construct a Rosenlicht complement,
and deduce the proper quotient from a maximal connected affine subgroup.
-/

@[expose] public section

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] [IsAffine N] [GeometricallyConnected (i ≫ f)]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ) (h : ℕ) [SmoothOfRelativeDimension h q.val] [Surjective q.val]
    [QuasiCompact q.val]
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
    {M : Scheme.{u}} (j : M ⟶ Q) [IsClosedImmersion j] [IsAffine M] [ConnectedSpace M]
    (LM : RelativeGroupLaw k (j ≫ fQ)) (m : ℕ) [SmoothOfRelativeDimension m (j ≫ fQ)]
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ fQ)),
      NeronModelInfra.schemeHomOverComp (LM.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))) :
    ∃ (P : Scheme.{u}) (ι : P ⟶ G) (LP : RelativeGroupLaw k (ι ≫ f)),
      IsClosedImmersion ι ∧ IsAffine P ∧ ConnectedSpace P ∧
      SmoothOfRelativeDimension (h + m) (ι ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)),
        NeronModelInfra.schemeHomOverComp (LP.mul t x y) (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        (∃ y : SchemeHomOver t (ι ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨ι, rfl⟩ : SchemeHomOver (ι ≫ f) f) = x) ↔
          ∃ z : SchemeHomOver t (j ≫ fQ),
            NeronModelInfra.schemeHomOverComp z (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
              NeronModelInfra.schemeHomOverComp x q) := by
  let u := pullback.fst q.val j
  let v := pullback.snd q.val j
  have sq : u ≫ q.val = v ≫ j := pullback.condition
  have hbase : u ≫ f = v ≫ j ≫ fQ := by
    rw [← Category.assoc v, ← sq, Category.assoc, q.property]
  have lifts {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : SchemeHomOver t f) :
      (∃ y : SchemeHomOver t (u ≫ f), ambientPoint u y = x) ↔
      ∃ z : SchemeHomOver t (j ≫ fQ), ambientPoint j z = NeronModelInfra.schemeHomOverComp x q := by
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨⟨y.val ≫ v, by rw [Category.assoc, ← hbase]; exact y.property⟩, Subtype.ext ?_⟩
      change (y.val ≫ v) ≫ j = (y.val ≫ u) ≫ q.val
      rw [Category.assoc, Category.assoc, sq]
    rintro ⟨z, eq⟩
    let m := pullback.lift x.val z.val (congrArg Subtype.val eq.symm)
    have e : m ≫ u = x.val := pullback.lift_fst _ _ _
    exact ⟨⟨m, (Category.assoc m u f).symm.trans
      ((congrArg (· ≫ f) e).trans x.property)⟩, Subtype.ext e⟩
  have hom : IsHom L LQ q := hq
  have sub : IsHom LM LQ (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) := hj
  have build : ∃ D : RelativeGroupLaw k (u ≫ f),
      IsHom D L (⟨u, rfl⟩ : SchemeHomOver (u ≫ f) f) := by
    apply existsLawOnMono u L
    · intro T t x y
      obtain ⟨a, ha⟩ := (lifts t _).mp ⟨x, rfl⟩
      obtain ⟨b, hb⟩ := (lifts t _).mp ⟨y, rfl⟩
      exact (lifts t _).mpr ⟨LM.mul t a b, (sub.mul t a b).trans
        ((congrArg₂ (LQ.mul t) ha hb).trans (hom.mul t _ _).symm)⟩
    · intro T t
      exact (lifts t _).mpr ⟨LM.one t, (sub.one t).trans (hom.one t).symm⟩
    intro T t x
    obtain ⟨a, ha⟩ := (lifts t _).mp ⟨x, rfl⟩
    exact (lifts t _).mpr ⟨LM.inv t a, (sub.inv t a).trans
      ((congrArg (LQ.inv t) ha).trans (hom.inv t _).symm)⟩
  obtain ⟨D, compat⟩ := build
  refine ⟨_, u, D, inferInstance, ?_, connectedSpace_pullback_of_comp_eq_one_iff
    k f L i fQ LQ q hq hker h j, ?_, compat, fun t x => lifts t x⟩
  · have : Smooth q.val := SmoothOfRelativeDimension.smooth h _
    have : MorphismProperty.DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
        (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
      Stacks.Descent.isAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact
    have torsor := isPullback_action_of_comp_eq_one_iff k f L i fQ LQ q hq hker
    have aff : IsAffineHom q.val := MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) torsor.flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback (i ≫ f) f) inferInstance)
    have : IsAffineHom v := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback q.val j) aff
    exact isAffine_of_isAffineHom v
  have : SmoothOfRelativeDimension h v :=
    (smoothOfRelativeDimension_isStableUnderBaseChange h).of_isPullback
      (IsPullback.of_hasPullback q.val j) inferInstance
  rw [hbase]
  infer_instance

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

open GoodReductionJacobian.PartialAction

theorem isAffine_or_exists_isClosedImmersion_lt_of_not_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ¬ IsProper f) :
    IsAffine G ∨
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i ∧ ConnectedSpace H ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      1 ≤ h ∧ h < g := by
  have smooth : Smooth f := SmoothOfRelativeDimension.smooth g _
  apply or_iff_not_imp_left.mpr
  intro nonaffine
  obtain ⟨U, nonempty, P, p, sep, finite, integral, j, op, hbase, a, compat, unit, assoc,
    W, closed, stable, bound, z, hz, defined⟩ :=
    exists_compatible_stable_defined_one_of_not_isProper k f L g hG
  have moving : ∃ x : SchemeHomOver (𝟙 _) f, ∃ d : a.Defined x z, a.act x z d ≠ z := by
    by_contra fixed
    apply nonaffine
    exact isAffine_of_forall_exists_defined_act_eq k f L p U j hbase a compat unit assoc z
      (fun t y => exists_defined_act_eq_of_forall_act_eq k f L p a assoc z defined
        (fun x d => Classical.byContradiction (fun h => fixed ⟨x, d, h⟩)) t y)
  obtain ⟨x, d, hx⟩ := moving
  obtain ⟨H, i, D, ci, hom, proper, pos⟩ := exists_isClosedImmersion_range_ne_univ_of_act_ne
    k f L g p a unit assoc W closed bound stable z hz defined x d hx
  exact exists_isClosedImmersion_connectedSpace_lt_of_range_ne_univ k f L g i D hom proper pos

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.TranslationAutomorphisms.Translations (rtIso comp_rt const)
open
  AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoid
    (onPoints)

universe u

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

variable {k : Type u} [Field k] [IsAlgClosed k] {G A : Scheme.{u}}
  {f : G ⟶ Spec (.of k)} {p : A ⟶ Spec (.of k)}

private theorem pointLift (q : SchemeHomOver f p) [Surjective q.val] [LocallyOfFiniteType q.val]
    (z : SchemeHomOver (𝟙 _) p) : ∃ x : SchemeHomOver (𝟙 _) f, x ⊚ q = z := by
  obtain ⟨a, e⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed q.val z.val
  exact ⟨⟨a, by rw [← q.property, ← Category.assoc, e, z.property]⟩, Subtype.ext e⟩

/-- A finite set of translates of a closed image covers an irreducible group
only if the image itself is the whole group. -/
private theorem ontoOfCosets [LocallyOfFiniteType p] [IrreducibleSpace A]
    (M : RelativeGroupLaw k p) (q : SchemeHomOver f p) (cl : IsClosed (Set.range q.val))
    (S : Set (SchemeHomOver (𝟙 _) p)) (fin : S.Finite)
    (cover : ∀ z : SchemeHomOver (𝟙 _) p, ∃ s ∈ S, ∃ x : SchemeHomOver (𝟙 _) f,
      z = M.mul (𝟙 _) (x ⊚ q) s) : Surjective q.val := by
  classical
  let Z := fun s : SchemeHomOver (𝟙 _) p => (rtIso M s).hom '' Set.range q.val
  have closed (s) : IsClosed (Z s) := (rtIso M s).schemeIsoToHomeo.isClosedMap _ cl
  have full : Set.univ ⊆ ⋃ s ∈ S, Z s := by
    refine onPoints p _ isClosed_univ _ (fin.isClosed_biUnion (fun s _ => closed s)) ?_
    intro z _
    obtain ⟨s, hs, x, rfl⟩ := cover z
    have h := comp_rt M s _ (x ⊚ q)
    rw [show const s (𝟙 _) = s from Subtype.ext (Category.id_comp _)] at h
    exact Set.mem_biUnion hs ⟨_, ⟨x.val (IsLocalRing.closedPoint k), rfl⟩,
      congrArg (fun m : Spec (.of k) ⟶ A => m (IsLocalRing.closedPoint k)) h⟩
  have irr := IrreducibleSpace.isIrreducible_univ A
  rw [isIrreducible_iff_sUnion_isClosed] at irr
  obtain ⟨T, mem, all⟩ := irr (fin.toFinset.image Z) (by
    intro T hT
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hT
    exact closed s) (by
      intro a ha
      obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.mp (full ha)
      exact Set.mem_sUnion.mpr ⟨Z s, Finset.mem_image.mpr ⟨s, fin.mem_toFinset.mpr hs, rfl⟩, h⟩)
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp mem
  refine ⟨fun a => ?_⟩
  obtain ⟨b, hb, e⟩ := all (Set.mem_univ ((rtIso M s).hom a))
  exact (rtIso M s).schemeIsoToHomeo.injective e ▸ hb

omit [IsAlgClosed k] in
private theorem bundleOfProper [ConnectedSpace G] [IsProper f] [Smooth f]
    (L : RelativeGroupLaw k f) : AbelianSchemePropertyBundle k f := by
  refine ⟨⟨inferInstance, inferInstance, ?_⟩, ⟨L⟩⟩
  intro z
  rw [show f.base ⁻¹' {z} = Set.univ from Set.eq_univ_of_forall
    (fun x => Subsingleton.elim (f x) z)]
  exact isConnected_univ

/-- A surjection with bounded kernel preserves all coprime torsion. -/
private theorem compareDimensions (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k p)
    (lc : L.IsCommutative) (mc : M.IsCommutative)
    (lf : AbelianSchemePropertyBundle k f) (mp : AbelianSchemePropertyBundle k p)
    (a b : ℕ) [SmoothOfRelativeDimension a f] [SmoothOfRelativeDimension b p]
    (q : SchemeHomOver f p) (hom : IsHom L M q) [Surjective q.val] [LocallyOfFiniteType q.val]
    (n : ℕ) (hn : 0 < n)
    (kill : ∀ x : SchemeHomOver (𝟙 _) f, x ⊚ q = M.one (𝟙 _) → L.nsmul (𝟙 _) n x = L.one (𝟙 _)) :
    a = b := by
  obtain ⟨d, pos, zero⟩ : ∃ d : ℕ, 0 < d ∧ ((n * d + 1 : ℕ) : k) ≠ 0 := by
    by_cases h : ringChar k = 0
    · refine ⟨1, Nat.zero_lt_one, ?_⟩
      intro e
      have hd := ringChar.dvd e
      rw [h, zero_dvd_iff] at hd
      exact Nat.succ_ne_zero _ hd
    refine ⟨ringChar k, Nat.pos_of_ne_zero h, ?_⟩
    have hc : (ringChar k : k) = 0 := ringChar.Nat.cast_ringChar (R := k)
    rw [Nat.cast_add, Nat.cast_mul, hc, mul_zero, zero_add, Nat.cast_one]
    exact one_ne_zero
  let m := n * d + 1
  have cop : m.Coprime n := (Nat.coprime_mul_left_add_left 1 n d).mpr (Nat.coprime_one_left _)
  have ge : 2 ≤ m := Nat.succ_le_succ (Nat.mul_pos hn pos)
  let := L.pointCommGroup lc (𝟙 (Spec (.of k)))
  let := M.pointCommGroup mc (𝟙 (Spec (.of k)))
  let u : SchemeHomOver (𝟙 _) f →* SchemeHomOver (𝟙 _) p := hom.pointMap (𝟙 _)
  have onto : Function.Surjective u := pointLift q
  have bij := u.toAdditive.nsmulTorsionMap_bijective_of_coprime n onto
    (fun x => kill x.toMul) m cop
  have eq : m ^ (2 * a) = m ^ (2 * b) := by
    rw [← natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero k f L lc lf a m zero,
      ← natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero k p M mc mp b m zero]
    exact Nat.card_eq_of_bijective _ bij
  have e := Nat.pow_right_injective ge eq
  omega

omit [IsAlgClosed k] in
/-- Restrict a group law to the closed unit equation of a homomorphism. -/
private theorem kernelSubgroup (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k p)
    (q : SchemeHomOver f p) (hom : IsHom L M q) :
    ∃ (B : Scheme.{u}) (u : B ⟶ G) (D : RelativeGroupLaw k (u ≫ f)),
      IsClosedImmersion u ∧ IsHom D L (⟨u, rfl⟩ : SchemeHomOver (u ≫ f) f) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : SchemeHomOver t f),
        x ⊚ q = M.one t ↔ ∃ y : SchemeHomOver t (u ≫ f), ambientPoint u y = x := by
  obtain ⟨B, u, ci, eq⟩ := M.unitEquationClosed q
  have test {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : SchemeHomOver t f) :
      x ⊚ q = M.one t ↔ ∃ y : SchemeHomOver t (u ≫ f), ambientPoint u y = x := by
    rw [eq]
    constructor
    · rintro ⟨b, h⟩
      exact ⟨⟨b, by rw [← Category.assoc, h, x.property]⟩, Subtype.ext h⟩
    rintro ⟨z, rfl⟩
    exact ⟨z.val, rfl⟩
  have zero {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t (u ≫ f)) :
      ambientPoint u x ⊚ q = M.one t := (test t _).mpr ⟨x, rfl⟩
  obtain ⟨D, incl⟩ := existsLawOnMono u L
    (fun T t x y => (test t _).mp (by rw [hom.mul, zero, zero, M.one_mul]))
    (fun T t => (test t _).mp (hom.one t))
    (fun T t x => (test t _).mp (by
      rw [hom.inv, zero]
      let := M.pointGroup t
      exact inv_one))
  exact ⟨B, u, D, ci, incl, test⟩

private theorem commuteUnderMono {k : Type u} [Field k] {G X : Scheme.{u}} {f : G ⟶ Spec (.of k)}
    {L : RelativeGroupLaw k f} (hc : L.IsCommutative) {i : X ⟶ G} [Mono i]
    {M : RelativeGroupLaw k (i ≫ f)} (h : IsHom M L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) :
    M.IsCommutative := by
  intro T t x y
  exact ambientPoint_injective i t ((h.mul t x y).trans ((hc t _ _).trans (h.mul t y x).symm))

theorem exists_isClosedImmersion_surjective_mul_of_isProper_of_isCommutative
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {A : Scheme.{u}} (j : A ⟶ G) [IsClosedImmersion j] [ConnectedSpace A] [IsProper (j ≫ f)]
    (LA : RelativeGroupLaw k (j ≫ f)) (a : ℕ) [SmoothOfRelativeDimension a (j ≫ f)]
    (hj : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (j ≫ f)),
      NeronModelInfra.schemeHomOverComp (LA.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f))) :
    ∃ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension (g - a) (i ≫ f) ∧
      a ≤ g ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      Surjective
        (L.mul (pullback.fst (j ≫ f) (i ≫ f) ≫ j ≫ f)
          ⟨pullback.fst (j ≫ f) (i ≫ f) ≫ j, Category.assoc _ _ _⟩
          ⟨pullback.snd (j ≫ f) (i ≫ f) ≫ i,
            (Category.assoc _ _ _).trans pullback.condition.symm⟩).val := by
  classical
  have smooth : Smooth f := SmoothOfRelativeDimension.smooth g f
  have sA : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth a _
  have sub : IsHom LA L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f) := hj
  have commA : LA.IsCommutative := commuteUnderMono hc sub
  have bundle := bundleOfProper LA
  obtain ⟨n, π, pos, hπ, retract⟩ :=
    exists_retraction_up_to_nsmul_of_proper_subgroup k f L hc j LA hj
  have projection : IsHom L LA π := hπ
  obtain ⟨B, u, D, cu, incl, kernel⟩ := kernelSubgroup L LA π projection
  obtain ⟨N, v, F, h, cv, irr, dim, _, _, _, _, hv, _, S, finite, reps⟩ :=
    exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
      k D
  have part : IsHom F D (⟨v, rfl⟩ : SchemeHomOver (v ≫ u ≫ f) (u ≫ f)) := hv
  let i := v ≫ u
  obtain ⟨E, degree, hom⟩ := homOnComposite L _ F (part.comp incl) h dim
  have : SmoothOfRelativeDimension h (i ≫ f) := degree
  have emb : IsHom E L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) := hom
  obtain ⟨Q, t, M, q, sep, qc, sm, le, rel, onto, mq, comm, test⟩ :=
    exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed k f L g i E h
      emb (fun r x y => ⟨y, by rw [hc r x, L.mul_assoc, L.mul_inv_cancel, L.mul_one]⟩)
  have quotient : IsHom L M q := mq
  have sq : Smooth q.val := SmoothOfRelativeDimension.smooth h _
  have st : Smooth t := SmoothOfRelativeDimension.smooth (g - h) _
  have connected : ConnectedSpace Q :=
    Function.Surjective.connectedSpace q.val.surjective q.val.continuous
  have integral : IsIntegral Q := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace t
  let b := 𝟙 (Spec (.of k))
  let e : SchemeHomOver (j ≫ f) f := ⟨j, rfl⟩
  let r := e ⊚ q
  have map : IsHom LA M r := sub.comp quotient
  have killed (y : SchemeHomOver b (i ≫ f)) : ambientPoint i y ⊚ π = LA.one b := by
    apply (kernel b _).mpr
    refine ⟨⟨y.val ≫ v, ?_⟩, Subtype.ext (Category.assoc _ _ _)⟩
    rw [Category.assoc, ← Category.assoc v]
    exact y.property
  have onPart (y : SchemeHomOver b (v ≫ u ≫ f)) :
      ambientPoint u (ambientPoint v y) ⊚ q = M.one b := by
    apply (test b _).mpr
    exact ⟨⟨y.val, by unfold i; rw [Category.assoc]; exact y.property⟩,
      Subtype.ext (Category.assoc _ _ _).symm⟩
  have finiteIndex : Surjective r.val := by
    let image := fun s : SchemeHomOver b (u ≫ f) => ambientPoint u s ⊚ q
    have cl := isClosed_range_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed LA M r map
    apply ontoOfCosets M r cl (image '' S) (finite.image _)
    intro z
    obtain ⟨x, rfl⟩ := pointLift q z
    obtain ⟨_, _, fin, _, surj, _⟩ :=
      isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
        k (j ≫ f) LA commA bundle a n pos.ne'
    let mult : SchemeHomOver (j ≫ f) (j ≫ f) := ⟨LA.schemeNsmul n, LA.schemeNsmul_over n⟩
    have : Surjective mult.val := ⟨surj⟩
    obtain ⟨y, hy⟩ := pointLift mult (x ⊚ π)
    have power : LA.nsmul b n y = y ⊚ mult := Subtype.ext (LA.nsmul_point_coe n y)
    have eq : (y ⊚ e) ⊚ π = x ⊚ π := (retract b y).trans (power.trans hy)
    let w := L.mul b (L.inv b (y ⊚ e)) x
    have zero : w ⊚ π = LA.one b := by
      unfold w
      rw [projection.mul, projection.inv, eq, LA.inv_mul_cancel]
    obtain ⟨c, hc'⟩ := (kernel b w).mp zero
    obtain ⟨s, hs, d, rd⟩ := reps c
    have hw : w ⊚ q = image s := by
      rw [← hc', rd]
      change (D.mul b s (ambientPoint v d) ⊚ (⟨u, rfl⟩ : SchemeHomOver (u ≫ f) f)) ⊚ q = _
      rw [incl.mul, quotient.mul, onPart, M.mul_one]
    refine ⟨image s, Set.mem_image_of_mem _ hs, y, ?_⟩
    have cancel : L.mul b (y ⊚ e) w = x := by
      unfold w
      rw [← L.mul_assoc, L.mul_inv_cancel, L.one_mul]
    have expand : y ⊚ r = (y ⊚ e) ⊚ q := (schemeHomOverComp_assoc _ _ _).symm
    rw [expand, ← hw, ← quotient.mul, cancel]
  have : LocallyOfFiniteType (r.val ≫ t) := by rw [r.property]; infer_instance
  have : LocallyOfFiniteType r.val := locallyOfFiniteType_of_comp _ t
  have : UniversallyClosed (r.val ≫ t) := by rw [r.property]; infer_instance
  have : IsProper t := (isProper_iff t).mpr ⟨inferInstance,
    UniversallyClosed.of_comp_surjective r.val t, inferInstance⟩
  have same : a = g - h := by
    apply compareDimensions LA M commA (comm hc) bundle (bundleOfProper M) a (g - h) r map n pos
    intro x eq
    have zero : (x ⊚ e) ⊚ q = M.one b := (schemeHomOverComp_assoc _ _ _).trans eq
    obtain ⟨y, hy⟩ := (test b _).mp zero
    exact (retract b x).symm.trans ((congrArg (fun z => z ⊚ π) hy.symm).trans (killed y))
  have desired : g - a = h := by omega
  refine ⟨N, i, E, inferInstance, inferInstance, ?_, by omega, emb, ?_⟩
  · rw [desired]
    exact degree
  let p := j ≫ f
  let d := i ≫ f
  let t' := pullback.fst p d ≫ p
  let left : SchemeHomOver t' p := ⟨pullback.fst p d, rfl⟩
  let right : SchemeHomOver t' d := ⟨pullback.snd p d, pullback.condition.symm⟩
  let m := L.mul t' (ambientPoint j left) (ambientPoint i right)
  change Surjective m.val
  have : Smooth d := SmoothOfRelativeDimension.smooth h _
  have : LocallyOfFiniteType (m.val ≫ f) := by rw [m.property]; infer_instance
  have : LocallyOfFiniteType m.val := locallyOfFiniteType_of_comp _ f
  have : QuasiCompact (m.val ≫ f) := by rw [m.property]; infer_instance
  have : QuasiCompact m.val := QuasiCompact.of_comp m.val f
  apply surjective_of_forall_exists_comp_eq_of_isAlgClosed m.val f
  intro z hz
  let x : SchemeHomOver b f := ⟨z, hz⟩
  obtain ⟨y, hy⟩ := pointLift r (x ⊚ q)
  have eq : (y ⊚ e) ⊚ q = x ⊚ q := (schemeHomOverComp_assoc _ _ _).trans hy
  have zero : L.mul b (L.inv b (y ⊚ e)) x ⊚ q = M.one b := by
    rw [quotient.mul, quotient.inv, eq, M.inv_mul_cancel]
  obtain ⟨w, hw⟩ := (test b _).mp zero
  let a' : SchemeHomOver b t' := ⟨pullback.lift y.val w.val (y.property.trans w.property.symm),
    by unfold t'; rw [pullback.lift_fst_assoc]; exact y.property⟩
  have l : a' ⊚ ambientPoint j left = y ⊚ e :=
    Subtype.ext (pullback.lift_fst_assoc _ _ _ _)
  have h' : a' ⊚ ambientPoint i right = ambientPoint i w :=
    Subtype.ext (pullback.lift_snd_assoc _ _ _ _)
  have result : a' ⊚ m = L.mul b (a' ⊚ ambientPoint j left) (a' ⊚ ambientPoint i right) :=
    L.mul_natural t' b a'.val a'.property (ambientPoint j left) (ambientPoint i right)
  change ambientPoint i w = L.mul b (L.inv b (y ⊚ e)) x at hw
  rw [l, h', hw, ← L.mul_assoc, L.mul_inv_cancel, L.one_mul] at result
  exact ⟨a'.val, congrArg Subtype.val result⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

private def AffineDimension {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (.of k)}
    (L : RelativeGroupLaw k f) (d : ℕ) : Prop :=
  ∃ (H : Scheme.{u}) (j : H ⟶ G) (M : RelativeGroupLaw k (j ≫ f)),
    IsClosedImmersion j ∧ IsAffine H ∧ ConnectedSpace H ∧ SmoothOfRelativeDimension d (j ≫ f) ∧
    IsHom M L (⟨j, rfl⟩ : SchemeHomOver (j ≫ f) f)

/-- Follow a nonproper factor until an affine subgroup is reached. -/
private theorem positiveAffine (k : Type u) [Field k] [IsAlgClosed k] (d : ℕ) :
    ∀ {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
      (L : RelativeGroupLaw k f), L.IsCommutative → ∀ [SmoothOfRelativeDimension d f],
      ¬ IsProper f → ∃ n, 0 < n ∧ AffineDimension L n := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro G f _ _ _ L hc dim bad
    have smooth : Smooth f := SmoothOfRelativeDimension.smooth d _
    have descend {X : Scheme.{u}} (i : X ⟶ G) [IsClosedImmersion i] [ConnectedSpace X]
        (M : RelativeGroupLaw k (i ≫ f)) (n : ℕ) [SmoothOfRelativeDimension n (i ≫ f)]
        (hom : IsHom M L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) (lt : n < d)
        (np : ¬ IsProper (i ≫ f)) : ∃ r, 0 < r ∧ AffineDimension L r := by
      obtain ⟨r, pos, Y, j, N, closed, aff, conn, sm, sub⟩ :=
        ih n lt (i ≫ f) M (commuteUnderMono hc hom) np
      obtain ⟨D, hd, hj⟩ := homOnComposite L _ N (sub.comp hom) r sm
      exact ⟨r, pos, Y, j ≫ i, D, inferInstance, aff, conn, hd, hj⟩
    rcases isAffine_or_exists_isClosedImmersion_lt_of_not_isProper k f L d bad with aff |
      ⟨X, i, M, n, ci, conn, sm, hom, pos, lt⟩
    · obtain ⟨D, hd, h⟩ := homOnComposite L _ L (IsHom.id L) d dim
      refine ⟨d, Nat.pos_of_ne_zero ?_, G, 𝟙 G, D, inferInstance, aff, inferInstance, hd, h⟩
      rintro rfl
      have : IsFinite f := IsFinite.of_smoothOfRelativeDimension_zero_of_field f
      exact bad inferInstance
    by_cases h : IsProper (i ≫ f)
    · obtain ⟨Y, j, N, cj, cy, sy, _, hj, onto⟩ :=
        exists_isClosedImmersion_surjective_mul_of_isProper_of_isCommutative k f L hc d i M n hom
      apply descend j N (d - n) hj (by omega)
      intro proper
      apply bad
      let p := i ≫ f
      let q := j ≫ f
      let m := L.mul (pullback.fst p q ≫ p)
        (ambientPoint i (⟨pullback.fst p q, rfl⟩ : SchemeHomOver (pullback.fst p q ≫ p) p))
        (ambientPoint j (⟨pullback.snd p q, pullback.condition.symm⟩ :
          SchemeHomOver (pullback.fst p q ≫ p) q))
      have : Surjective m.val := onto
      have : UniversallyClosed (m.val ≫ f) := by rw [m.property]; infer_instance
      exact (isProper_iff f).mpr ⟨inferInstance, UniversallyClosed.of_comp_surjective m.val f,
        inferInstance⟩
    exact descend i M n hom lt h

theorem isProper_of_forall_isAffine_isClosedImmersion_eq_zero
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (hG : ∀ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ),
      IsClosedImmersion i → IsAffine N → ConnectedSpace N → SmoothOfRelativeDimension h (i ≫ f) →
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) →
      h = 0) :
    IsProper f := by
  by_contra bad
  obtain ⟨d, pos, H, i, D, closed, aff, conn, sm, hom⟩ := positiveAffine k g f L hc bad
  exact pos.ne' (hG H i D d closed aff conn sm hom)

end GoodReductionJacobian.RelativeGroupLaw
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace AbelianVarieties.NOSProofs.ChevalleyAssembly.Assembly

theorem geometricallyConnected_of_connectedSpace {k : Type u} [Field k] {N : Scheme.{u}}
    {fN : N ⟶ Spec (.of k)} [LocallyOfFiniteType fN] [QuasiCompact fN] [ConnectedSpace N]
    (LN : GoodReductionJacobian.RelativeGroupLaw k fN) : GeometricallyConnected fN :=
  geometricallyConnected_of_connectedSpace_of_section fN (LN.one (𝟙 _)).val (LN.one (𝟙 _)).property

end AbelianVarieties.NOSProofs.ChevalleyAssembly.Assembly

namespace GoodReductionJacobian.RelativeGroupLaw

theorem exists_isAffine_isClosedImmersion_abelianSchemePropertyBundle_of_not_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (N : Scheme.{u}) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ)
      (A : Scheme.{u}) (fA : A ⟶ Spec (CommRingCat.of k)) (LA : RelativeGroupLaw k fA) (a : ℕ)
      (q : SchemeHomOver f fA),
      IsClosedImmersion i ∧ IsAffine N ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      LN.IsCommutative ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      AbelianSchemePropertyBundle k fA ∧ SmoothOfRelativeDimension a fA ∧ LA.IsCommutative ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
          LA.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
              ∧
      Surjective q.val ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x q = LA.one t ↔
          ∃ y : SchemeHomOver t (i ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) ∧
      g = h + a ∧ 1 ≤ h := by
  classical
  have smooth : Smooth f := SmoothOfRelativeDimension.smooth g _
  have bound (n : ℕ) (a : AffineDimension L n) : n ≤ g := by
    obtain ⟨H, j, M, ci, _, conn, dim, _⟩ := a
    have h := (SmoothOfRelativeDimension.le_topologicalKrullDim (j ≫ f) n).trans
      (j.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans
        (SmoothOfRelativeDimension.topologicalKrullDim_le f g))
    exact_mod_cast h
  let dims := (Finset.range (g + 1)).filter (AffineDimension L)
  have mem (n : ℕ) (a : AffineDimension L n) : n ∈ dims :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound n a)), a⟩
  obtain ⟨d, positive, a⟩ := positiveAffine k g f L hc hG
  let h := dims.max' ⟨d, mem d a⟩
  have largest (n : ℕ) (r : AffineDimension L n) : n ≤ h := Finset.le_max' dims n (mem n r)
  have chosen : AffineDimension L h := (Finset.mem_filter.mp (dims.max'_mem _)).2
  obtain ⟨N, i, D, ci, aff, conn, dim, sub⟩ := chosen
  obtain ⟨Q, p, M, q, sep, qc, sm, le, rel, onto, hom, commute, ker⟩ :=
    exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
      k f L g i D h sub (fun t x y =>
        ⟨y, by rw [hc t x, L.mul_assoc, L.mul_inv_cancel, L.mul_one]⟩)
  have cQ : ConnectedSpace Q :=
    Function.Surjective.connectedSpace q.val.surjective q.val.continuous
  have proper : IsProper p := by
    by_contra np
    obtain ⟨m, pos, B, j, E, cj, ab, cb, db, emb⟩ :=
      positiveAffine k (g - h) p M (commute hc) np
    have : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h _
    have : GeometricallyConnected (i ≫ f) :=
      geometricallyConnected_of_connectedSpace_of_section _ (D.one (𝟙 _)).val (D.one (𝟙 _)).property
    have : QuasiCompact (q.val ≫ p) := by rw [q.property]; infer_instance
    have : QuasiCompact q.val := QuasiCompact.of_comp q.val p
    obtain ⟨X, u, F, closed, affine, connected, degree, incl, _⟩ :=
      exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff
        k f L i p M q h hom ker j E m emb
    exact (Nat.not_le_of_gt (Nat.lt_add_of_pos_right pos))
      (largest (h + m) ⟨X, u, F, closed, affine, connected, degree, incl⟩)
  have bundle : AbelianSchemePropertyBundle k p := by
    refine ⟨⟨SmoothOfRelativeDimension.smooth (g - h) _, proper, ?_⟩, ⟨M⟩⟩
    intro z
    rw [show p.base ⁻¹' {z} = Set.univ from Set.eq_univ_of_forall
      (fun x => Subsingleton.elim (p x) z)]
    exact isConnected_univ
  exact ⟨N, i, D, h, Q, p, M, g - h, q, ci, aff, conn, dim, commuteUnderMono hc sub, sub,
    bundle, sm, commute hc, hom, onto, ker, (Nat.add_sub_of_le le).symm,
    positive.trans_le (largest d a)⟩

end GoodReductionJacobian.RelativeGroupLaw
end
