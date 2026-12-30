/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Choose
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.Geometry.Quotients.Action
public import Nyll.AbelianVarieties.Geometry.Quotients.FiniteSlices
public import Nyll.AbelianVarieties.Geometry.Quotients.Slices
public import Nyll.AbelianVarieties.Geometry.RelativeDimension
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.Descent.FlatMorphisms
public import Nyll.SchemeTheory.Descent.FiniteQuotients
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.Schemes.Quotients.QuotientFiniteLocallyFreeEquivalenceRelation
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import StacksFrontier.AlgebraicGeometry.Morphisms.Surjective.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# Descent of quotient group schemes

Descend the relative group law through a flat quotient and glue quotient charts
constructed from transverse étale slices. The quotient retains the expected
relative dimension and kernel.
-/

@[expose] public section

section
namespace AbelianVarieties.NOSProofs.QuotientGroupLaw.Laws

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

variable {R : Type u} [CommRing R] {J P : Scheme.{u}} {f : J ⟶ Spec (.of R)}
  (L : RelativeGroupLaw R f) (g : P ⟶ Spec (.of R)) (p : J ⟶ P) (hg : p ≫ g = f)

/-- Product functor applied to the quotient in both coordinates. -/
noncomputable def pp : pullback f f ⟶ pullback g g :=
  pullback.map f f g g p p (𝟙 _) ((Category.comp_id f).trans hg.symm)
    ((Category.comp_id f).trans hg.symm)

theorem pp_fst : pp g p hg ≫ pullback.fst g g = pullback.fst f f ≫ p :=
  pullback.lift_fst _ _ _

theorem pp_snd : pp g p hg ≫ pullback.snd g g = pullback.snd f f ≫ p :=
  pullback.lift_snd _ _ _

theorem lift_pp {T : Scheme.{u}} (a b : T ⟶ J) (h : a ≫ f = b ≫ f) :
    pullback.lift a b h ≫ pp g p hg =
      pullback.lift (a ≫ p) (b ≫ p) (by rw [Category.assoc, Category.assoc, hg, h]) := by
  apply pullback.hom_ext <;> simp only [Category.assoc, pp_fst, pp_snd, pullback.lift_fst_assoc,
    pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd]

private theorem productCover [Flat p] [Surjective p] :
    Flat (pp g p hg) ∧ Surjective (pp g p hg) := by
  have : MorphismProperty.IsStableUnderComposition
      (@Surjective : MorphismProperty Scheme.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative
      (@Surjective : MorphismProperty Scheme.{u})).toIsStableUnderComposition
  exact ⟨MorphismProperty.pullbackMap (P := @Flat) (inferInstance : Flat p)
    (inferInstance : Flat p) hg.symm hg.symm,
    MorphismProperty.pullbackMap (P := @Surjective) (inferInstance : Surjective p)
      (inferInstance : Surjective p) hg.symm hg.symm⟩

theorem epi_pp [Flat p] [Surjective p] : Epi (pp g p hg) := by
  obtain ⟨flat, surj⟩ := productCover g p hg
  exact Flat.epi_of_flat_of_surjective _

/-- Evaluate multiplication at the universal pair. -/
noncomputable def mJ : pullback f f ⟶ J :=
  let t := pullback.fst f f ≫ f
  let x : SchemeHomOver t f := ⟨pullback.fst f f, rfl⟩
  let y : SchemeHomOver t f := ⟨pullback.snd f f, pullback.condition.symm⟩
  (L.mul t x y).val

theorem comp_mJ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (a : T ⟶ pullback f f)
    (ha : a ≫ pullback.fst f f ≫ f = t) :
    a ≫ mJ L = (L.mul t ⟨a ≫ pullback.fst f f, by rw [Category.assoc, ha]⟩
      ⟨a ≫ pullback.snd f f, by rw [Category.assoc, ← pullback.condition, ha]⟩).val :=
  congrArg Subtype.val (L.mul_natural _ t a ha ⟨pullback.fst f f, rfl⟩
    ⟨pullback.snd f f, pullback.condition.symm⟩)

variable {g} (q : SchemeHomOver f g)

local notation "imagePt" => NeronModelInfra.schemeHomOverComp
local notation "resPt" => GoodReductionJacobian.schemeHomOverComp

/-- Descend an invariant arrow, including its structural equation. -/
private theorem descend {A B : Scheme.{u}} {a : A ⟶ Spec (.of R)} {b : B ⟶ Spec (.of R)}
    (r : A ⟶ B) [Flat r] [Surjective r] [QuasiCompact r] (hr : r ≫ b = a)
    (k : A ⟶ P) (hk : k ≫ g = a)
    (invariant : ∀ {Z : Scheme.{u}} (x y : Z ⟶ A), x ≫ r = y ≫ r → x ≫ k = y ≫ k) :
    ∃ d : B ⟶ P, d ≫ g = b ∧ r ≫ d = k := by
  have : Epi r := Flat.epi_of_flat_of_surjective _
  refine ⟨EffectiveEpi.desc r k invariant, (cancel_epi r).mp ?_, EffectiveEpi.fac r k invariant⟩
  rw [← Category.assoc, EffectiveEpi.fac, hk, hr]

private theorem descendMul [Flat q.val] [Surjective q.val] [QuasiCompact q.val]
    (compat : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y u v : SchemeHomOver t f),
      x.val ≫ q.val = u.val ≫ q.val → y.val ≫ q.val = v.val ≫ q.val →
      (L.mul t x y).val ≫ q.val = (L.mul t u v).val ≫ q.val) :
    ∃ m : pullback g g ⟶ P, m ≫ g = pullback.fst g g ≫ g ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
        (L.mul t x y).val ≫ q.val =
          pullback.lift (x.val ≫ q.val) (y.val ≫ q.val)
            (by rw [Category.assoc, Category.assoc, q.property, x.property, y.property]) ≫ m := by
  let r := pp g q.val q.property
  obtain ⟨flat, surj⟩ := productCover g q.val q.property
  have : QuasiCompact r := MorphismProperty.pullbackMap (P := @QuasiCompact)
    (inferInstance : QuasiCompact q.val) (inferInstance : QuasiCompact q.val)
    q.property.symm q.property.symm
  have hr : r ≫ pullback.fst g g ≫ g = pullback.fst f f ≫ f := by
    rw [← Category.assoc, pp_fst, Category.assoc, q.property]
  have hk : (mJ L ≫ q.val) ≫ g = pullback.fst f f ≫ f := by
    rw [Category.assoc, q.property]
    exact (L.mul _ ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).property
  have invariant : ∀ {Z : Scheme.{u}} (a b : Z ⟶ pullback f f), a ≫ r = b ≫ r →
      a ≫ mJ L ≫ q.val = b ≫ mJ L ≫ q.val := by
    intro Z a b hab
    have same : b ≫ pullback.fst f f ≫ f = a ≫ pullback.fst f f ≫ f := by
      rw [← hr, ← Category.assoc, ← hab, Category.assoc]
    rw [← Category.assoc, ← Category.assoc b, comp_mJ L _ a rfl, comp_mJ L _ b same]
    apply compat
    · rw [Category.assoc, Category.assoc, ← pp_fst g q.val q.property, ← Category.assoc,
        ← Category.assoc b, hab]
    · rw [Category.assoc, Category.assoc, ← pp_snd g q.val q.property, ← Category.assoc,
        ← Category.assoc b, hab]
  obtain ⟨m, hm, factor⟩ := descend r hr (mJ L ≫ q.val) hk invariant
  refine ⟨m, hm, ?_⟩
  intro T t x y
  let a := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have eval : a ≫ mJ L = (L.mul t x y).val := by
    rw [comp_mJ L t a (by rw [← Category.assoc, pullback.lift_fst, x.property])]
    exact L.mul_val_congr (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  rw [← eval, Category.assoc, ← factor, ← Category.assoc, lift_pp]

private theorem descendInv [Flat q.val] [Surjective q.val] [QuasiCompact q.val]
    (compat : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
      x.val ≫ q.val = y.val ≫ q.val → (L.inv t x).val ≫ q.val = (L.inv t y).val ≫ q.val) :
    ∃ d : P ⟶ P, d ≫ g = g ∧ ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
      (x : SchemeHomOver t f), (x.val ≫ q.val) ≫ d = (L.inv t x).val ≫ q.val := by
  let e : SchemeHomOver f f := ⟨𝟙 _, Category.id_comp _⟩
  let k := (L.inv f e).val ≫ q.val
  have eval {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :
      x.val ≫ k = (L.inv t x).val ≫ q.val := by
    have hx : resPt x.val x.property e = x := Subtype.ext (Category.comp_id _)
    have nat := L.inv_natural f t x.val x.property e
    rw [hx] at nat
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun z => z.val ≫ q.val) nat)
  have hk : k ≫ g = f := by
    unfold k
    rw [Category.assoc, q.property, (L.inv f e).property]
  have invariant : ∀ {T : Scheme.{u}} (x y : T ⟶ J), x ≫ q.val = y ≫ q.val → x ≫ k = y ≫ k := by
    intro T x y h
    have eq : y ≫ f = x ≫ f := by rw [← q.property, ← Category.assoc, ← h, Category.assoc]
    exact (eval _ ⟨x, rfl⟩).trans
      ((compat _ ⟨x, rfl⟩ ⟨y, eq⟩ h).trans (eval _ ⟨y, eq⟩).symm)
  obtain ⟨d, hd, factor⟩ := descend q.val q.property k hk invariant
  exact ⟨d, hd, fun t x => by rw [Category.assoc, factor, eval t x]⟩

/-- A common test cover on which three quotient points admit representatives. -/
private theorem liftTriple [Flat q.val] [Surjective q.val] {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (x y z : SchemeHomOver t g) :
    ∃ (U : Scheme.{u}) (a : U ⟶ T), Epi a ∧ ∃ X Y Z : SchemeHomOver (a ≫ t) f,
      resPt a rfl x = imagePt X q ∧ resPt a rfl y = imagePt Y q ∧ resPt a rfl z = imagePt Z q := by
  let b := pullback.fst x.val q.val
  let c := pullback.fst (b ≫ y.val) q.val
  let d := pullback.fst (c ≫ b ≫ z.val) q.val
  let a := d ≫ c ≫ b
  have : Epi b := Flat.epi_of_flat_of_surjective _
  have : Epi c := Flat.epi_of_flat_of_surjective _
  have : Epi d := Flat.epi_of_flat_of_surjective _
  have lift (u : SchemeHomOver t g) (v : _ ⟶ J) (h : a ≫ u.val = v ≫ q.val) :
      ∃ V : SchemeHomOver (a ≫ t) f, resPt a rfl u = imagePt V q := by
    have hv : v ≫ f = a ≫ t := by
      exact (congrArg (v ≫ ·) q.property.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) h.symm).trans ((Category.assoc _ _ _).trans
          (congrArg (a ≫ ·) u.property))))
    exact ⟨⟨v, hv⟩, Subtype.ext h⟩
  obtain ⟨X, hx⟩ := lift x (d ≫ c ≫ pullback.snd x.val q.val)
    (by simp only [a, b, Category.assoc, pullback.condition])
  obtain ⟨Y, hy⟩ := lift y (d ≫ pullback.snd (b ≫ y.val) q.val)
    (by simp only [a, c, Category.assoc, pullback.condition])
  obtain ⟨Z, hz⟩ := lift z (pullback.snd (c ≫ b ≫ z.val) q.val)
    (by simp only [a, d, Category.assoc, pullback.condition])
  exact ⟨_, a, inferInstance, X, Y, Z, hx, hy, hz⟩

private theorem detect {U T : Scheme.{u}} (a : U ⟶ T) [Epi a] {t : T ⟶ Spec (.of R)}
    {x y : SchemeHomOver t g} (h : resPt a rfl x = resPt a rfl y) : x = y :=
  Subtype.ext ((cancel_epi a).mp (congrArg Subtype.val h))

/-- Check the identities on local representatives. Only multiplication
and inversion require descent, since the original unit already maps to a section. -/
private theorem assemble [Flat q.val] [Surjective q.val]
    (m : pullback g g ⟶ P) (hm : m ≫ g = pullback.fst g g ≫ g)
    (fm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
        (L.mul t x y).val ≫ q.val =
          pullback.lift (x.val ≫ q.val) (y.val ≫ q.val)
            (by rw [Category.assoc, Category.assoc, q.property, x.property, y.property]) ≫ m)
    (d : P ⟶ P) (hd : d ≫ g = g) (fd : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
      (x : SchemeHomOver t f), (x.val ≫ q.val) ≫ d = (L.inv t x).val ≫ q.val) :
    ∃ H : RelativeGroupLaw R g, L.IsHom H q ∧ (L.IsCommutative → H.IsCommutative) := by
  let M {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t g) :
      SchemeHomOver t g :=
    ⟨pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ m, by
      rw [Category.assoc, hm, pullback.lift_fst_assoc, x.property]⟩
  let D {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t g) :
      SchemeHomOver t g := ⟨x.val ≫ d, by rw [Category.assoc, hd, x.property]⟩
  have nat {T U : Scheme.{u}} (t : T ⟶ Spec (.of R)) (s : U ⟶ Spec (.of R)) (a : U ⟶ T)
      (h : a ≫ t = s) (x y : SchemeHomOver t g) :
      resPt a h (M t x y) = M s (resPt a h x) (resPt a h y) := by
    apply Subtype.ext
    simp only [M, GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have mulImage {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f) :
      M t (imagePt x q) (imagePt y q) = imagePt (L.mul t x y) q := Subtype.ext (fm t x y).symm
  have invImage {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :
      D t (imagePt x q) = imagePt (L.inv t x) q := Subtype.ext (fd t x)
  have unit {T U : Scheme.{u}} (t : T ⟶ Spec (.of R)) (a : U ⟶ T) :
      resPt a rfl (imagePt (L.one t) q) = imagePt (L.one (a ≫ t)) q := by
    rw [← L.one_natural t _ a rfl]
    exact Subtype.ext (Category.assoc _ _ _).symm
  have invRes {T U : Scheme.{u}} (t : T ⟶ Spec (.of R)) (a : U ⟶ T) (x : SchemeHomOver t g) :
      resPt a rfl (D t x) = D (a ≫ t) (resPt a rfl x) := Subtype.ext (Category.assoc _ _ _).symm
  refine ⟨{ mul := M, one := fun t => imagePt (L.one t) q, inv := D,
            mul_natural := nat, mul_assoc := ?_, one_mul := ?_, mul_one := ?_,
            inv_mul_cancel := ?_ }, fun t x y => (mulImage t x y).symm, ?_⟩
  · intro T t x y z
    obtain ⟨U, a, ha, X, Y, Z, hx, hy, hz⟩ := liftTriple q t x y z
    apply detect a
    simp only [nat, hx, hy, hz, mulImage, L.mul_assoc]
  · intro T t x
    obtain ⟨U, a, ha, X, _, _, hx, _, _⟩ := liftTriple q t x x x
    apply detect a
    rw [nat, unit, hx, mulImage, L.one_mul]
  · intro T t x
    obtain ⟨U, a, ha, X, _, _, hx, _, _⟩ := liftTriple q t x x x
    apply detect a
    rw [nat, unit, hx, mulImage, L.mul_one]
  · intro T t x
    obtain ⟨U, a, ha, X, _, _, hx, _, _⟩ := liftTriple q t x x x
    apply detect a
    rw [nat, invRes, hx, invImage, mulImage, L.inv_mul_cancel, unit]
  · intro hc T t x y
    change M t x y = M t y x
    obtain ⟨U, a, ha, X, Y, _, hx, hy, _⟩ := liftTriple q t x y x
    apply detect a
    rw [nat, nat, hx, hy, mulImage, mulImage, hc _ X Y]

private theorem orbitCriterion {N : Scheme.{u}} (i : N ⟶ J)
    (pair : IsPullback (pullback.snd (i ≫ f) f) (L.action i) q.val q.val)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f) :
    x.val ≫ q.val = y.val ≫ q.val ↔
      ∃ n : SchemeHomOver t (i ≫ f), L.mul t (imagePt n ⟨i, rfl⟩) x = y := by
  have eval (b : T ⟶ pullback (i ≫ f) f) (n : SchemeHomOver t (i ≫ f))
      (fst : b ≫ pullback.fst (i ≫ f) f = n.val) (snd : b ≫ pullback.snd (i ≫ f) f = x.val) :
      b ≫ L.action i = (L.mul t (imagePt n ⟨i, rfl⟩) x).val := by
    have ht : b ≫ GoodReductionJacobian.RelativeGroupLaw.actionSource f i = t :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) snd)).trans x.property
    rw [L.action_eval i b t ht]
    exact L.mul_val_congr ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ i) fst)) snd
  constructor
  · intro h
    let b := pair.lift x.val y.val h
    have snd : b ≫ pullback.snd (i ≫ f) f = x.val := pair.lift_fst _ _ _
    let n : SchemeHomOver t (i ≫ f) := ⟨b ≫ pullback.fst _ _, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, snd, x.property]⟩
    exact ⟨n, Subtype.ext ((eval b n rfl snd).symm.trans (pair.lift_snd _ _ _))⟩
  · rintro ⟨n, rfl⟩
    let b := pullback.lift n.val x.val (n.property.trans x.property.symm)
    have snd : b ≫ pullback.snd (i ≫ f) f = x.val := pullback.lift_snd _ _ _
    rw [← eval b n (pullback.lift_fst _ _ _) snd, ← snd, Category.assoc, pair.w, Category.assoc]

end AbelianVarieties.NOSProofs.QuotientGroupLaw.Laws

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.QuotientGroupLaw.Laws

universe u

theorem exists_relativeGroupLaw_quotient_of_isPullback_action_of_surjective
    {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)} (L :
      RelativeGroupLaw R f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw R (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f)
      (n : SchemeHomOver t (i ≫ f)), ∃ n' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f)
            f)))
            (L.inv t x))
    {Q : Scheme.{u}} {fQ : Q ⟶ Spec (CommRingCat.of R)} (q : SchemeHomOver f fQ)
    [Flat q.val] [LocallyOfFinitePresentation q.val] [Surjective q.val] [QuasiCompact q.val]
    (w : CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ q.val = L.action i ≫ q.val)
    (hR : IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q.val q.val)
    (_hcoeq : IsColimit (Cofork.ofπ q.val w)) :
    ∃ LQ : RelativeGroupLaw R fQ,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
          LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
            ∧
      (L.IsCommutative → LQ.IsCommutative) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
          ∃ y : SchemeHomOver t (i ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) := by
  have inclusion : LN.IsHom L ⟨i, rfl⟩ := hi
  obtain ⟨m, hm, fm⟩ := descendMul L q (by
    intro T t x y u v xu yv
    obtain ⟨n, rfl⟩ := (orbitCriterion L q i hR t x u).mp xu
    obtain ⟨k, rfl⟩ := (orbitCriterion L q i hR t y v).mp yv
    obtain ⟨c, hc⟩ := hnormal t x k
    refine (orbitCriterion L q i hR t _ _).mpr ?_
    refine ⟨LN.mul t n c, ?_⟩
    rw [inclusion.mul, hc]
    let : Group (SchemeHomOver t f) := L.pointGroup t
    let j : SchemeHomOver (i ≫ f) f := ⟨i, rfl⟩
    let a := NeronModelInfra.schemeHomOverComp n j
    let b := NeronModelInfra.schemeHomOverComp k j
    change a * (x * b * x⁻¹) * (x * y) = a * x * (b * y)
    group)
  obtain ⟨d, hd, fd⟩ := descendInv L q (by
    intro T t x y h
    obtain ⟨n, rfl⟩ := (orbitCriterion L q i hR t x y).mp h
    obtain ⟨c, hc⟩ := hnormal t (L.inv t x) (LN.inv t n)
    refine (orbitCriterion L q i hR t _ _).mpr ?_
    refine ⟨c, ?_⟩
    rw [hc, inclusion.inv]
    let : Group (SchemeHomOver t f) := L.pointGroup t
    let a := NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)
    change x⁻¹ * a⁻¹ * (x⁻¹)⁻¹ * x⁻¹ = (a * x)⁻¹
    group)
  obtain ⟨H, hom, comm⟩ := assemble L q m hm fm d hd fd
  refine ⟨H, hom, comm, ?_⟩
  intro T t x
  rw [← hom.one t, eq_comm, Subtype.ext_iff, NeronModelInfra.schemeHomOverComp_coe,
    NeronModelInfra.schemeHomOverComp_coe, orbitCriterion L q i hR]
  simp only [L.mul_one]

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

/-- Transport a kernel pair by automorphisms commuting with the two
projections. The same quotient object works on the inverse image. -/
private theorem transportPair {X R Y : Scheme.{u}} (s t : R ⟶ X) (U : X.Opens)
    (stable : s ⁻¹ᵁ U = t ⁻¹ᵁ U) (p : U.toScheme ⟶ Y)
    (pair : IsPullback (s ∣_ U) ((R.isoOfEq stable).hom ≫ (t ∣_ U)) p p)
    (a : X ≅ X) (b : R ≅ R) (hs : b.hom ≫ s = s ≫ a.hom) (ht : b.hom ≫ t = t ≫ a.hom) :
    ∃ e : s ⁻¹ᵁ (a.hom ⁻¹ᵁ U) = t ⁻¹ᵁ (a.hom ⁻¹ᵁ U),
      IsPullback (s ∣_ (a.hom ⁻¹ᵁ U)) ((R.isoOfEq e).hom ≫ (t ∣_ (a.hom ⁻¹ᵁ U)))
        ((a.hom ∣_ U) ≫ p) ((a.hom ∣_ U) ≫ p) := by
  let W : X.Opens := a.hom ⁻¹ᵁ U
  have pull (r : R ⟶ X) (h : b.hom ≫ r = r ≫ a.hom) :
      r ⁻¹ᵁ W = b.hom ⁻¹ᵁ (r ⁻¹ᵁ U) := congrArg (fun f : R ⟶ X => f ⁻¹ᵁ U) h.symm
  have e : s ⁻¹ᵁ W = t ⁻¹ᵁ W := by rw [pull s hs, pull t ht, stable]
  let u := asIso (a.hom ∣_ U)
  let v := R.isoOfEq (pull s hs) ≪≫ asIso (b.hom ∣_ (s ⁻¹ᵁ U))
  have inc : v.hom ≫ (s ⁻¹ᵁ U).ι = (s ⁻¹ᵁ W).ι ≫ b.hom := by
    simp only [v, Iso.trans_hom, asIso_hom, Category.assoc, morphismRestrict_ι,
      Scheme.isoOfEq_hom_ι_assoc]
  have compare (r : R ⟶ X) (hr : b.hom ≫ r = r ≫ a.hom)
      (l : (s ⁻¹ᵁ U).toScheme ⟶ U.toScheme) (m : (s ⁻¹ᵁ W).toScheme ⟶ W.toScheme)
      (hl : l ≫ U.ι = (s ⁻¹ᵁ U).ι ≫ r) (hm : m ≫ W.ι = (s ⁻¹ᵁ W).ι ≫ r) :
      l ≫ u.inv = v.inv ≫ m := by
    apply (Iso.comp_inv_eq u).mpr
    rw [Category.assoc]
    apply (Iso.eq_inv_comp v).mpr
    apply (cancel_mono U.ι).mp
    have hu : u.hom ≫ U.ι = W.ι ≫ a.hom := morphismRestrict_ι _ _
    rw [Category.assoc, hl, ← Category.assoc, inc, Category.assoc, hr, Category.assoc, hu,
      ← Category.assoc m, hm, Category.assoc]
  refine ⟨e, IsPullback.of_iso pair v.symm u.symm u.symm (Iso.refl Y)
    (compare s hs _ _ (morphismRestrict_ι _ _) (morphismRestrict_ι _ _))
    (compare t ht _ _ ?_ ?_) ?_ ?_⟩
  · simp only [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  · rw [Category.assoc, morphismRestrict_ι t W, Scheme.isoOfEq_hom_ι_assoc]
  · exact (Category.comp_id p).trans (u.inv_hom_id_assoc p).symm
  · exact (Category.comp_id p).trans (u.inv_hom_id_assoc p).symm

/-- Translate a closed specialization into the chart, then lift the
translation to the action product by functoriality of the pullback. -/
theorem forall_exists_opens_saturated_fppf_quotient_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    (U : G.Opens) (hU : CategoryTheory.Limits.pullback.snd (i ≫ f) f ⁻¹ᵁ U = L.action i ⁻¹ᵁ U)
      [Nonempty (U.toScheme)]
    (hloc : ∃ (Y : Scheme.{u}) (p : (U).toScheme ⟶ Y),
        (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U) ≫ p =
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U)
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) p p) :
    ∀ x : G, ∃ (W : G.Opens) (hU : CategoryTheory.Limits.pullback.snd (i ≫ f) f ⁻¹ᵁ W = L.action i
      ⁻¹ᵁ W), x ∈ W ∧
      ∃ (Y : Scheme.{u}) (p : (W).toScheme ⟶ Y),
        (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ W) ≫ p =
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ W)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ W)
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫
            (L.action i ∣_ W)) p p := by
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨u⟩ := (inferInstance : Nonempty U.toScheme)
  obtain ⟨y, hy, cy⟩ := nonempty_inter_closedPoints (Z := (U : Set G))
    ⟨u.val, u.property⟩ U.isOpen.isLocallyClosed
  obtain ⟨Y, p, _, flat, lfp, qc, onto, pair⟩ := hloc
  intro x
  obtain ⟨z, hz, cz⟩ := nonempty_inter_closedPoints (Z := closure {x})
    ⟨x, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  let point (w : G) (c : IsClosed ({w} : Set G)) : SchemeHomOver (𝟙 (Spec (.of k))) f :=
    ⟨pointOfClosedPoint f w c, pointOfClosedPoint_comp f w c⟩
  let : Group (SchemeHomOver (𝟙 (Spec (.of k))) f) := L.pointGroup _
  let d := (point z cz)⁻¹ * point y cy
  obtain ⟨a, over, _, mul, _⟩ := exists_iso_hom_comp_eq_and_comp_hom_eq_mul k L d
  have into : z ∈ a.hom ⁻¹ᵁ U := by
    have unit : GoodReductionJacobian.schemeHomOverComp (𝟙 _) (Category.comp_id _) d = d :=
      Subtype.ext (Category.id_comp _)
    have eval := mul (𝟙 _) (point z cz)
    rw [unit] at eval
    have eq : (point z cz).val ≫ a.hom = (point y cy).val :=
      eval.trans (congrArg Subtype.val (mul_inv_cancel_left (point z cz) (point y cy)))
    let o : Spec (.of k) := IsLocalRing.closedPoint k
    have z₀ : (point z cz).val o = z := pointOfClosedPoint_apply f z cz o
    change a.hom z ∈ U
    rw [← z₀]
    change ((point z cz).val ≫ a.hom) o ∈ U
    rw [eq]
    exact (pointOfClosedPoint_apply f y cy o).symm ▸ hy
  let b := pullback.map (i ≫ f) f (i ≫ f) f (𝟙 N) a.hom (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans over.symm)
  have : IsIso b := by unfold b; infer_instance
  let q := pullback.snd (i ≫ f) f
  have snd : b ≫ q = q ≫ a.hom := pullback.lift_snd _ _ _
  have act : b ≫ L.action i = L.action i ≫ a.hom := by
    let t := actionSource f i
    have h : b ≫ t = t := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) snd).trans ((Category.assoc _ _ _).trans (congrArg (q ≫ ·) over)))
    rw [L.action_eval i b t h, L.action_def, mul, L.mul_assoc]
    apply L.mul_val_congr
    · change b ≫ pullback.fst (i ≫ f) f ≫ i = pullback.fst (i ≫ f) f ≫ i
      rw [← Category.assoc, show b ≫ pullback.fst (i ≫ f) f = _ from
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)]
    · exact snd.trans (mul t (L.actionSndPoint i))
  obtain ⟨stable, kernel⟩ := transportPair q _ U hU p pair a (asIso b) snd act
  exact ⟨_, stable, (specializes_iff_mem_closure.mpr hz).mem_open (a.hom ⁻¹ᵁ U).isOpen into,
    Y, _, kernel.w, inferInstance, inferInstance, inferInstance, inferInstance, kernel⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace AbelianVarieties.NOSProofs.QuotientSliceDescent

open SchemeTheory.Descent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SchemeTheory.Descent.InvariantAffineNeighborhoods.InvariantNeighborhoods

universe u

variable {X R Y A S : Scheme.{u}} (s t : R ⟶ X)

private def related {T : Scheme.{u}} (x y : T ⟶ X) : Prop :=
  ∃ a : T ⟶ R, a ≫ s = x ∧ a ≫ t = y

private theorem restrictIff (U : X.Opens) (stable : s ⁻¹ᵁ U = t ⁻¹ᵁ U)
    {T : Scheme.{u}} (x y : T ⟶ U.toScheme) :
    related (s ∣_ U) ((R.isoOfEq stable).hom ≫ (t ∣_ U)) x y ↔
      related s t (x ≫ U.ι) (y ≫ U.ι) := by
  let e := (s ⁻¹ᵁ U).ι
  let r := (R.isoOfEq stable).hom ≫ (t ∣_ U)
  have h : r ≫ U.ι = e ≫ t := by
    simp only [r, e, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a ≫ e, by rw [Category.assoc, Category.assoc, morphismRestrict_ι],
      by rw [Category.assoc, Category.assoc a, h]⟩
  · rintro ⟨a, ha, hb⟩
    let sq := isPullback_morphismRestrict s U
    let z := sq.lift x a ha.symm
    have hz : z ≫ e = a := sq.lift_snd _ _ _
    refine ⟨z, sq.lift_fst _ _ _, (cancel_mono U.ι).mp ?_⟩
    rw [Category.assoc, h, ← Category.assoc, hz, hb]

variable (unique : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (equiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)

include unique in
/-- A witness in a monic relation descends along an effective epimorphism,
because its two projections already descend. -/
private theorem descendRelation {B T : Scheme.{u}} (c : B ⟶ T) [EffectiveEpi c]
    (x y : T ⟶ X) (h : related s t (c ≫ x) (c ≫ y)) : related s t x y := by
  obtain ⟨a, ha, hb⟩ := h
  have agree {Z : Scheme.{u}} (u v : Z ⟶ B) (e : u ≫ c = v ≫ c) : u ≫ a = v ≫ a := by
    apply unique
    · rw [Category.assoc, Category.assoc, ha, ← Category.assoc, ← Category.assoc v, e]
    · rw [Category.assoc, Category.assoc, hb, ← Category.assoc, ← Category.assoc v, e]
  refine ⟨EffectiveEpi.desc c a agree, (cancel_epi c).mp ?_, (cancel_epi c).mp ?_⟩
  · rw [← Category.assoc, EffectiveEpi.fac, ha]
  · rw [← Category.assoc, EffectiveEpi.fac, hb]

include unique in
private theorem kernelOfTest (p : X ⟶ Y)
    (test : ∀ {T : Scheme.{u}} (x y : T ⟶ X), related s t x y ↔ x ≫ p = y ≫ p) :
    IsPullback s t p p := by
  have w := (test s t).mp ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
  obtain ⟨b, hs, ht⟩ := (test (pullback.fst p p) (pullback.snd p p)).mpr pullback.condition
  let e : R ≅ pullback p p :=
    { hom := pullback.lift s t w
      inv := b
      hom_inv_id := unique _ _ (by rw [Category.assoc, hs, pullback.lift_fst, Category.id_comp])
        (by rw [Category.assoc, ht, pullback.lift_snd, Category.id_comp])
      inv_hom_id := pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hs,
        Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, ht, Category.id_comp]) }
  exact IsPullback.of_iso_pullback ⟨w⟩ e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

include unique equiv in
/-- Descend the quotient from a cover on which equality is precisely the
given relation. The pullbacks of two test arrows give a common refinement. -/
private theorem fromAtlas (e : A ⟶ X) [Surjective e] [Flat e] [LocallyOfFinitePresentation e]
    (k : A ⟶ Y)
    (test : ∀ {T : Scheme.{u}} (a b : T ⟶ A), related s t (a ≫ e) (b ≫ e) ↔ a ≫ k = b ≫ k) :
    ∃ p : X ⟶ Y, e ≫ p = k ∧ IsPullback s t p p := by
  have invariant : ∀ {T : Scheme.{u}} (a b : T ⟶ A), a ≫ e = b ≫ e → a ≫ k = b ≫ k := by
    intro T a b h
    apply (test a b).mp
    exact h.symm ▸ (equiv T).refl (b ≫ e)
  let p := EffectiveEpi.desc e k invariant
  have hp : e ≫ p = k := EffectiveEpi.fac e k invariant
  refine ⟨p, hp, kernelOfTest s t unique p ?_⟩
  intro T x y
  let u := pullback.fst x e
  let v := pullback.fst (u ≫ y) e
  let c := v ≫ u
  let a := v ≫ pullback.snd x e
  let b := pullback.snd (u ≫ y) e
  have hx : c ≫ x = a ≫ e := by simp only [c, u, a, Category.assoc, pullback.condition]
  have hy : c ≫ y = b ≫ e := (Category.assoc v u y).trans pullback.condition
  have eq : related s t (c ≫ x) (c ≫ y) ↔ x ≫ p = y ≫ p := by
    rw [← cancel_epi c, ← Category.assoc, ← Category.assoc c y, hx, hy, test,
      Category.assoc a e p, Category.assoc b e p, hp]
  refine Iff.trans ⟨?_, descendRelation s t unique c x y⟩ eq
  rintro ⟨d, hd, hd'⟩
  exact ⟨c ≫ d, (Category.assoc _ _ _).trans (congrArg (c ≫ ·) hd),
    (Category.assoc _ _ _).trans (congrArg (c ≫ ·) hd')⟩

variable (j : S ⟶ X) (m : A ⟶ R) (a : A ⟶ S) (chart : IsPullback m a s j)

include chart equiv in
/-- Compute the saturation by point classes of the original relation. -/
private theorem stableImage [UniversallyOpen (m ≫ t)] (V : S.Opens) :
    let U : X.Opens := (m ≫ t).isOpenMap.functor.obj (a ⁻¹ᵁ V)
    s ⁻¹ᵁ U = t ⁻¹ᵁ U := by
  intro U
  have mem (x : X) : x ∈ U ↔ ∃ y ∈ V, x ∈ cls s t (j y) := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨a z, hz, m z, congrArg (fun f : A ⟶ X => f z) chart.w, rfl⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨w, hw, hw'⟩ := Scheme.exists_preimage_of_isPullback chart z y hz
      exact ⟨w, show a w ∈ V by rw [hw']; exact hy, congrArg (fun r => t r) hw⟩
  ext r
  change s r ∈ U ↔ t r ∈ U
  rw [mem, mem]
  have edge : t r ∈ cls s t (s r) := ⟨r, rfl, rfl⟩
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, cls_trans s t equiv h edge⟩,
    fun ⟨y, hy, h⟩ => ⟨y, hy, cls_trans s t equiv h (cls_symm s t equiv edge)⟩⟩

private noncomputable abbrev left := pullback.fst (m ≫ t) j ≫ a
private noncomputable abbrev right := pullback.snd (m ≫ t) j

include chart in
private theorem chartTest {T : Scheme.{u}} (x y : T ⟶ S) :
    related (left t j m a) (right t j m) x y ↔ related s t (x ≫ j) (y ≫ j) := by
  let d := pullback.fst (m ≫ t) j
  constructor
  · rintro ⟨b, rfl, rfl⟩
    refine ⟨b ≫ d ≫ m, ?_, ?_⟩
    · simp only [left, d, Category.assoc, chart.w]
    · simp only [right, d, Category.assoc, pullback.condition]
  · rintro ⟨b, hx, hy⟩
    let z := chart.lift b x hx
    have h : z ≫ m ≫ t = y ≫ j := by
      rw [← Category.assoc, show z ≫ m = b from chart.lift_fst _ _ _, hy]
    exact ⟨pullback.lift z y h,
      (pullback.lift_fst_assoc _ _ _ _).trans (chart.lift_snd _ _ _), pullback.lift_snd _ _ _⟩

private theorem equalityTest {T : Scheme.{u}} (p : X ⟶ Y) (pair : IsPullback s t p p)
    (x y : T ⟶ X) : related s t x y ↔ x ≫ p = y ≫ p := by
  constructor
  · rintro ⟨b, rfl, rfl⟩
    rw [Category.assoc, pair.w, Category.assoc]
  · intro h
    exact ⟨pair.lift x y h, pair.lift_fst _ _ _, pair.lift_snd _ _ _⟩

include unique equiv chart in
private theorem extendChart [UniversallyOpen (m ≫ t)] [Flat (m ≫ t)]
    [LocallyOfFinitePresentation (m ≫ t)] (V : S.Opens)
    (stable : left t j m a ⁻¹ᵁ V = right t j m ⁻¹ᵁ V)
    (π : V.toScheme ⟶ Y)
    (pair : IsPullback (left t j m a ∣_ V)
      (((pullback (m ≫ t) j).isoOfEq stable).hom ≫ (right t j m ∣_ V)) π π) :
    let U : X.Opens := (m ≫ t).isOpenMap.functor.obj (a ⁻¹ᵁ V)
    ∃ (h : s ⁻¹ᵁ U = t ⁻¹ᵁ U) (p : U.toScheme ⟶ Y),
      IsPullback (s ∣_ U) ((R.isoOfEq h).hom ≫ (t ∣_ U)) p p ∧
      ∃ e : (a ⁻¹ᵁ V).toScheme ⟶ U.toScheme,
        Surjective e ∧ Flat e ∧ LocallyOfFinitePresentation e ∧
        e ≫ U.ι = (a ⁻¹ᵁ V).ι ≫ m ≫ t ∧ e ≫ p = (a ∣_ V) ≫ π := by
  intro U
  let W : A.Opens := a ⁻¹ᵁ V
  have h : s ⁻¹ᵁ U = t ⁻¹ᵁ U := stableImage s t equiv j m a chart V
  let e : W.toScheme ⟶ U.toScheme :=
    (m ≫ t).resLE U W (fun _ hx => Set.mem_image_of_mem _ hx)
  have he : e ≫ U.ι = W.ι ≫ m ≫ t := Scheme.Hom.resLE_comp_ι _ _
  have surj : Surjective e := by
    constructor
    intro u
    obtain ⟨z, hz, eq⟩ := u.property
    have mem : z ∈ Set.range W.ι.base := by rw [Scheme.Opens.range_ι]; exact hz
    obtain ⟨v, rfl⟩ := mem
    refine ⟨v, U.ι.isOpenEmbedding.injective ?_⟩
    change (e ≫ U.ι) v = _
    rw [he]
    exact eq
  have : Flat e :=
    Flat.instResLE (m ≫ t) W U (fun _ hx => Set.mem_image_of_mem _ hx)
  have : LocallyOfFinitePresentation e :=
    instLocallyOfFinitePresentationResLE (m ≫ t) W U (fun _ hx => Set.mem_image_of_mem _ hx)
  let r := (R.isoOfEq h).hom ≫ (t ∣_ U)
  obtain ⟨mono, rel⟩ :=
    InvariantAffineDescent.AlgebraicGeometry.Scheme.equivalenceRelation_restrict
      s t U h unique equiv
  have test {T : Scheme.{u}} (x y : T ⟶ V.toScheme) :
      related s t ((x ≫ V.ι) ≫ j) ((y ≫ V.ι) ≫ j) ↔ x ≫ π = y ≫ π :=
    (chartTest s t j m a chart _ _).symm.trans
      ((restrictIff _ _ V stable x y).symm.trans (equalityTest _ _ π pair x y))
  have edge {T : Scheme.{u}} (x : T ⟶ W.toScheme) :
      related s t (((x ≫ (a ∣_ V)) ≫ V.ι) ≫ j) ((x ≫ e) ≫ U.ι) := by
    exact ⟨x ≫ W.ι ≫ m,
      by simp only [Category.assoc, morphismRestrict_ι_assoc, chart.w, W],
      by simp only [Category.assoc, he]⟩
  obtain ⟨p, hp, kernel⟩ := fromAtlas (s ∣_ U) r mono rel e ((a ∣_ V) ≫ π) (by
    intro T x y
    rw [restrictIff s t U h, ← Category.assoc x _ π, ← Category.assoc y _ π, ← test]
    have E := equiv T
    exact ⟨fun hxy => E.trans (E.trans (edge x) hxy) (E.symm (edge y)),
      fun hxy => E.trans (E.trans (E.symm (edge x)) hxy) (edge y)⟩)
  exact ⟨h, p, kernel, e, surj, inferInstance, inferInstance, he, hp⟩

end AbelianVarieties.NOSProofs.QuotientSliceDescent

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.QuotientSliceDescent
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

universe u

theorem exists_opens_saturated_fppf_quotient_of_sliceQuotient
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (V : S.Opens) (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫
      f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V =
            (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f)
            (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j) ⁻¹ᵁ V) [Nonempty (V.toScheme)]
    {Y : Scheme.{u}} (π : V.toScheme ⟶ Y) (w : ((CategoryTheory.Limits.pullback.fst
      (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ≫ π =
            (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i
            ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd
            (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j) ∣_ V)) ≫ π)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (hRπ : IsPullback ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫
      f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V)
            (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i
            ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd
            (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)
            j) ∣_ V)) π π) (hcoeq : IsColimit (Cofork.ofπ π w)) :
    ∃ (U : G.Opens) (hU : CategoryTheory.Limits.pullback.snd (i ≫ f) f ⁻¹ᵁ U = L.action i ⁻¹ᵁ U),
      Nonempty (U.toScheme) ∧
      ∃ (Y : Scheme.{u}) (p : (U).toScheme ⟶ Y),
        (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U) ≫ p =
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U)
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫
            (L.action i ∣_ U))
          p p := by
  let b := pullback.snd (i ≫ f) (j ≫ f)
  let m := pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  let s := pullback.snd (i ≫ f) f
  have chart : IsPullback m b s j := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback (i ≫ f) f)
    have fst : m ≫ pullback.fst (i ≫ f) f = pullback.fst (i ≫ f) (j ≫ f) :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    rw [fst]
    exact IsPullback.of_hasPullback _ _
  have : Etale (m ≫ L.action i) := hEt
  have : Smooth (m ≫ L.action i) := inferInstance
  have : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h _
  have : Smooth f := SmoothOfRelativeDimension.smooth g _
  obtain ⟨over, _, mono, rel⟩ := L.action_shear_and_equivalence_of_isClosedImmersion i LN hi
  let U : G.Opens := (m ≫ L.action i).isOpenMap.functor.obj (b ⁻¹ᵁ V)
  obtain ⟨stable, p, kernel, e, surj, flat, lfp, he, hp⟩ :=
    extendChart s (L.action i) mono rel j m b chart V hV π hRπ
  have : Surjective (i ≫ f) := by
    let n := LN.one (𝟙 (Spec (.of k)))
    exact ⟨fun x => ⟨n.val x, congrArg (fun d : Spec (.of k) ⟶ Spec (.of k) => d x) n.property⟩⟩
  have : Surjective (b ∣_ V) := IsZariskiLocalAtTarget.restrict
    (P := (@Surjective : MorphismProperty Scheme.{u})) (inferInstance : Surjective b) V
  have : QuasiCompact (i ≫ f) := inferInstance
  have : Surjective (e ≫ p) := by rw [hp]; infer_instance
  have : Flat (e ≫ p) := by rw [hp]; infer_instance
  have : QuasiCompact (e ≫ p) := by rw [hp]; infer_instance
  obtain ⟨v⟩ := (inferInstance : Nonempty V.toScheme)
  obtain ⟨z, _⟩ := (b ∣_ V).surjective v
  refine ⟨U, stable, ⟨e z⟩, Y, p, kernel.w, flat_of_comp_of_surjective_flat e p, ?_,
    quasiCompact_of_comp_surjective e p, Surjective.of_comp e p, kernel⟩
  have base {T : Scheme.{u}} (x y : T ⟶ V.toScheme) (eq : x ≫ π = y ≫ π) :
      x ≫ V.ι ≫ j ≫ f = y ≫ V.ι ≫ j ≫ f := by
    have hxy := (equalityTest _ _ π hRπ x y).mpr eq
    obtain ⟨d, hx, hy⟩ := (chartTest s (L.action i) j m b chart _ _).mp
      ((restrictIff _ _ V hV _ _).mp hxy)
    simpa only [Category.assoc] using
      (show ((x ≫ V.ι) ≫ j) ≫ f = ((y ≫ V.ι) ≫ j) ≫ f by
        rw [← hx, ← hy, Category.assoc, Category.assoc, over])
  let structureMap := V.ι ≫ j ≫ f
  obtain ⟨u, pu⟩ := Cofork.IsColimit.desc' hcoeq structureMap (base _ _ w)
  change π ≫ u = structureMap at pu
  have eq : p ≫ u = U.ι ≫ f := by
    apply (cancel_epi e).mp
    rw [← Category.assoc, hp, Category.assoc, pu, ← Category.assoc e, he,
      Category.assoc, amap_over]
    simp only [structureMap, b, ← Category.assoc, morphismRestrict_ι]
  have : LocallyOfFiniteType (p ≫ u) := by rw [eq]; infer_instance
  have : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p u
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (j ≫ f)
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact π
  infer_instance

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

variable (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k))
  [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
  (g : ℕ) [SmoothOfRelativeDimension g f]
  {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
  (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)] (hi : LN.IsHom L ⟨i, rfl⟩)

include LN g h hi in
theorem exists_opens_saturated_fppf_quotient_of_isClosedImmersion_of_isAlgClosed :
    ∃ (U : G.Opens) (stable : pullback.snd (i ≫ f) f ⁻¹ᵁ U = L.action i ⁻¹ᵁ U),
      Nonempty U.toScheme ∧ ∃ (Y : Scheme.{u}) (p : U.toScheme ⟶ Y),
        (pullback.snd (i ≫ f) f ∣_ U) ≫ p =
          (((pullback (i ≫ f) f).isoOfEq stable).hom ≫ (L.action i ∣_ U)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (pullback.snd (i ≫ f) f ∣_ U)
          (((pullback (i ≫ f) f).isoOfEq stable).hom ≫ (L.action i ∣_ U))
          p p := by
  obtain ⟨S, j, affine, inhabited, dimension, chart⟩ :=
    exists_affine_etale_slice_of_isAlgClosed k f L g i LN h hi
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth (g - h) _
  obtain ⟨V, stable, nonempty, f₁, flat₁, lfp₁, f₂, flat₂, lfp₂, mono, equiv, orbits⟩ :=
    exists_opens_saturated_finiteLocallyFree_sliceRelation_of_etale k f L g i LN h hi S j chart
  obtain ⟨Y, π, eq, finite, flat, lfp, onto, square, effective⟩ :=
    Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation _ _ mono equiv orbits
  exact exists_opens_saturated_fppf_quotient_of_sliceQuotient k f L g i LN h hi S j chart V
    stable π eq square effective.some

include LN g h hi in
/-- The homogeneous space and its dimensions are available before imposing
normality. Retain quasi-compactness of the orbit map supplied by gluing. -/
theorem existsSmoothOrbit :
    ∃ (Q : Scheme.{u}) (s : Q ⟶ Spec (.of k)) (q : SchemeHomOver f s)
      (eq : pullback.snd (i ≫ f) f ≫ q.val = L.action i ≫ q.val),
      IsSeparated s ∧ QuasiCompact s ∧ QuasiCompact q.val ∧ Surjective q.val ∧
      IsPullback (pullback.snd (i ≫ f) f) (L.action i) q.val q.val ∧
      Nonempty (IsColimit (Cofork.ofπ q.val eq)) ∧
      SmoothOfRelativeDimension h q.val ∧ SmoothOfRelativeDimension (g - h) s ∧ h ≤ g := by
  obtain ⟨U, stable, nonempty, model⟩ :=
    exists_opens_saturated_fppf_quotient_of_isClosedImmersion_of_isAlgClosed k f L g i LN h hi
  have : Smooth f := SmoothOfRelativeDimension.smooth g _
  choose W closed cover charts using
    forall_exists_opens_saturated_fppf_quotient_of_isAlgClosed k f L i U stable model
  obtain ⟨Q, p, eq, flat, lfp, qc, onto, pair, ⟨coeq⟩⟩ :=
    Scheme.exists_fppf_quotient_of_forall_exists_quotient_restrict (pullback.snd (i ≫ f) f)
      (L.action i) W cover closed charts
  let cone := Cofork.ofπ f (L.action_over i).symm
  let s := coeq.desc cone
  have over : p ≫ s = f := coeq.fac cone WalkingParallelPair.one
  obtain ⟨sep, compact⟩ :=
    isSeparated_and_quasiCompact_of_isPullback_action_of_surjective k f L i s p over pair
  have : Nonempty N := Nonempty.map (LN.one (𝟙 _)).val.base
    ⟨(show Spec (.of k) from IsLocalRing.closedPoint k)⟩
  exact ⟨Q, s, ⟨p, over⟩, eq, sep, compact, qc, onto, pair, ⟨coeq⟩,
    smoothOfRelativeDimension_of_isPullback_action_of_surjective k f L g i h s p over pair⟩

theorem exists_fppf_quotient_isPullback_action_of_isClosedImmersion
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (_hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (n : SchemeHomOver t (i ≫ f)), ∃ n' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f)
            f)))
            (L.inv t x)) :
    ∃ (Q : Scheme.{u}) (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q)
      (w : CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ q = L.action i ≫ q),
      q ≫ fQ = f ∧ IsSeparated fQ ∧ QuasiCompact fQ ∧
      Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q q ∧
      Nonempty (IsColimit (Cofork.ofπ q w)) := by
  obtain ⟨Q, s, q, eq, sep, compact, _, onto, pair, universal, dim, _⟩ :=
    existsSmoothOrbit k f L g i LN h hi
  have : Smooth q.val := SmoothOfRelativeDimension.smooth h _
  exact ⟨Q, s, q.val, eq, q.property, sep, compact, inferInstance, inferInstance, onto, pair,
    universal⟩

theorem exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (n : SchemeHomOver t (i ≫ f)), ∃ n' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f)
            f)))
            (L.inv t x)) :
    ∃ (Q : Scheme.{u}) (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
      (q : SchemeHomOver f fQ),
      IsSeparated fQ ∧ QuasiCompact fQ ∧ SmoothOfRelativeDimension (g - h) fQ ∧ h ≤ g ∧
      SmoothOfRelativeDimension h q.val ∧ Surjective q.val ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
          LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
            ∧
      (L.IsCommutative → LQ.IsCommutative) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
          ∃ y : SchemeHomOver t (i ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) := by
  obtain ⟨Q, s, q, eq, sep, compact, qc, onto, pair, universal, dim, dimQ, bound⟩ :=
    existsSmoothOrbit k f L g i LN h hi
  have : Smooth q.val := SmoothOfRelativeDimension.smooth h _
  obtain ⟨law, properties⟩ := exists_relativeGroupLaw_quotient_of_isPullback_action_of_surjective
    L i LN hi hnormal q eq pair universal.some
  exact ⟨Q, s, law, q, sep, compact, dimQ, bound, dim, onto, properties⟩

end GoodReductionJacobian.RelativeGroupLaw
end
