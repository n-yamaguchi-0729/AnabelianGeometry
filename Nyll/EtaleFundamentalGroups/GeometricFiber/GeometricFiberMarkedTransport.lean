/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticComposite
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-!
# Geometric fiber comparisons preserve the original arithmetic labels

Whiskering along the literal coefficient projection transports the geometric
fiber comparison to the actual arithmetic fiber functors. If the two
geometric points have the same point over the closed coefficient field,
the resulting arithmetic comparison preserves every original Galois label.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {Ω : Type u} [Field Ω]
variable {U V W : Scheme.{u}}

section DifferentSources

variable {Λ : Type u} [Field Λ]

/-- Transport an actual isomorphism of fiber functors along a scheme morphism. -/
noncomputable def fiberIsoPushAlong (r : U ⟶ V)
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ U) (t : fiber x ≅ fiber y) :
    fiber (x ≫ r) ≅ fiber (y ≫ r) :=
  (pullbackFiberIso r x).symm ≪≫
    Functor.isoWhiskerLeft (pullback r) t ≪≫ pullbackFiberIso r y

/-- Transporting a fibre comparison along a composite agrees with
successive transport along the two morphisms. -/
theorem fiberIsoPushAlong_comp
    (r : U ⟶ V) (f : V ⟶ W) (m : U ⟶ W) (hm : m = r ≫ f)
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ U) (t : fiber x ≅ fiber y)
    (hx : (x ≫ r) ≫ f = x ≫ m) (hy : (y ≫ r) ≫ f = y ≫ m) :
    fiberIsoPushAlong m x y t =
      (eqToIso (congrArg fiber hx)).symm ≪≫
        fiberIsoPushAlong f (x ≫ r) (y ≫ r) (fiberIsoPushAlong r x y t) ≪≫
      eqToIso (congrArg fiber hy) := by
  unfold fiberIsoPushAlong
  rw [← pullbackCompositeFiberIsoOfEq_eq_pullbackFiberIso r f m hm x hx,
    ← pullbackCompositeFiberIsoOfEq_eq_pullbackFiberIso r f m hm y hy]
  let pc : pullback m ≅ pullback f ⋙ pullback r :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) r f m hm
  have hcomp {L : Type u} [Field L] (z : Spec (.of L) ⟶ U) (hz : (z ≫ r) ≫ f = z ≫ m) :
      pullbackCompositeFiberIsoOfEq r f m hm z (z ≫ m) hz =
        Functor.isoWhiskerRight pc (fiber z) ≪≫ (pullback f).associator (pullback r) (fiber z) ≪≫
          Functor.isoWhiskerLeft (pullback f) (pullbackFiberIso r z) ≪≫
            pullbackFiberIso f (z ≫ r) ≪≫ eqToIso (congrArg fiber hz) := rfl
  rw [hcomp x hx, hcomp y hy]
  apply Iso.ext
  apply NatTrans.ext
  funext A
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc]
  rw [t.hom.naturality_assoc (pc.inv.app A), ← Functor.map_comp_assoc,
    pc.inv_hom_id_app, (fiber y).map_id, Category.id_comp]
  rfl

end DifferentSources

private theorem fiberIsoPushAlong_eqToIso
    (r : U ⟶ V) (x y : Spec (.of Ω) ⟶ U) (h : x = y) :
    fiberIsoPushAlong r x y (eqToIso (congrArg fiber h)) =
      eqToIso (congrArg (fun z : Spec (.of Ω) ⟶ U => fiber (z ≫ r)) h) := by
  subst y
  simp only [fiberIsoPushAlong, eqToIso_refl, Functor.isoWhiskerLeft_refl,
    Iso.refl_trans, Iso.symm_self_id]

variable [IsSepClosed Ω]

private theorem fiberIsoPushAlong_constantField
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x y : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)
    (t : fiber x ≅ fiber y) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let p := Limits.pullback.snd a f
    let q := Limits.pullback.fst a f
    ∀ (_ : x ≫ q = y ≫ q)
      (hbase : (x ≫ p) ≫ f = (y ≫ p) ≫ f),
      fiberIsoPushAlong f (x ≫ p) (y ≫ p) (fiberIsoPushAlong p x y t) =
        eqToIso (congrArg fiber hbase) := by
  intro a p q h hbase
  let m := p ≫ f
  have hm : m = q ≫ a := Limits.pullback.condition.symm
  have hxp : (x ≫ p) ≫ f = x ≫ m := Category.assoc _ _ _
  have hyp : (y ≫ p) ≫ f = y ≫ m := Category.assoc _ _ _
  have hxq : (x ≫ q) ≫ a = x ≫ m :=
    (Category.assoc _ _ _).trans (congrArg (fun d => x ≫ d) hm.symm)
  have hyq : (y ≫ q) ≫ a = y ≫ m :=
    (Category.assoc _ _ _).trans (congrArg (fun d => y ≫ d) hm.symm)
  let T := fiberIsoPushAlong q x y t
  let H := eqToIso (congrArg fiber h)
  have hTr : T = H := by
    have hs := subsingleton_fundamentalGroup_of_isSepClosed κ (y ≫ q)
    let C : Aut (fiber (y ≫ q)) := Aut.of (H.symm ≪≫ T)
    have hC : H.symm ≪≫ T = Iso.refl _ :=
      congrArg Aut.asIso (hs.elim C 1)
    rw [← Iso.refl_trans T, ← Iso.self_symm_id H, Iso.trans_assoc, hC, Iso.trans_refl]
  have hp := fiberIsoPushAlong_comp p f m rfl x y t hxp hyp
  have hq := fiberIsoPushAlong_comp q a m hm x y t hxq hyq
  have ht : fiberIsoPushAlong f (x ≫ p) (y ≫ p) (fiberIsoPushAlong p x y t) =
      eqToIso (congrArg fiber hxp) ≪≫ fiberIsoPushAlong m x y t ≪≫
        (eqToIso (congrArg fiber hyp)).symm := by
    let ex := eqToIso (congrArg fiber hxp)
    let ey := eqToIso (congrArg fiber hyp)
    let P := fiberIsoPushAlong f (x ≫ p) (y ≫ p) (fiberIsoPushAlong p x y t)
    change P = ex ≪≫ fiberIsoPushAlong m x y t ≪≫ ey.symm
    calc
      P = ex ≪≫ (ex.symm ≪≫ P ≪≫ ey) ≪≫ ey.symm := by
        rw [Iso.trans_assoc ex.symm (P ≪≫ ey) ey.symm]
        rw [Iso.trans_assoc P ey ey.symm, Iso.self_symm_id, Iso.trans_refl]
        rw [← Iso.trans_assoc ex ex.symm P, Iso.self_symm_id, Iso.refl_trans]
      _ = _ := congrArg (fun e => ex ≪≫ e ≪≫ ey.symm) hp.symm
  rw [ht, hq, show fiberIsoPushAlong q x y t = eqToIso (congrArg fiber h) from hTr,
    fiberIsoPushAlong_eqToIso a (x ≫ q) (y ≫ q) h]
  change eqToIso (congrArg fiber hxp) ≪≫
      (eqToIso (congrArg fiber hxq.symm) ≪≫
        eqToIso (congrArg (fun z : Spec (.of Ω) ⟶ Spec (.of κ) => fiber (z ≫ a)) h) ≪≫
        eqToIso (congrArg fiber hyq)) ≪≫
      eqToIso (congrArg fiber hyp.symm) =
    eqToIso (congrArg fiber hbase)
  simp only [eqToIso_trans]

private theorem arithmetic_labels_of_fiberIsoPushAlong_eqToIso
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x y : Spec (.of Ω) ⟶ X)
    (t : fiber x ≅ fiber y) (hb : x ≫ f = y ≫ f)
    (ht : fiberIsoPushAlong f x y t = eqToIso (congrArg fiber hb))
    (g : Aut (fiber x)) :
    arithmeticFundamentalGroupHom k κ f y (continuousConjAut t g) =
      arithmeticFundamentalGroupHom k κ f x g := by
  let : IsSepClosed κ := IsSepClosure.sep_closed k
  let label (η : Spec (.of Ω) ⟶ Spec (.of k)) (d : Aut (fiber η)) : κ ≃ₐ[k] κ :=
    (toAutHomeo (fib k κ) (κ ≃ₐ[k] κ)).symm
      (continuousConjAut ((nonempty_fiber_iso η (ξ k κ)).some) d)
  have hcast (η θ : Spec (.of Ω) ⟶ Spec (.of k)) (h : η = θ) (d : Aut (fiber η)) :
      label θ ((eqToIso (congrArg fiber h)).conjAut d) = label η d := by
    subst θ
    apply congrArg (label η)
    apply Aut.ext
    rw [eqToIso_refl, Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  have hs : (fiberIsoPushAlong f x y t).conjAut (fundamentalGroupHom f x g) =
      fundamentalGroupHom f y (continuousConjAut t g) :=
    fundamentalGroupHom_conjAut f x y t g
  rw [ht] at hs
  exact (congrArg (label (y ≫ f)) hs).symm.trans
    (hcast (x ≫ f) (y ≫ f) hb (fundamentalGroupHom f x g))

/-- The literal arithmetic fiber comparison associated to a geometric fiber
comparison over the same closed coefficient point preserves all Galois labels. -/
theorem fiberIsoPushAlong_coefficientProjection_over_base
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x y : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)
    (t : fiber x ≅ fiber y) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let p := Limits.pullback.snd a f
    let q := Limits.pullback.fst a f
    x ≫ q = y ≫ q → ∀ g : Aut (fiber (x ≫ p)),
      arithmeticFundamentalGroupHom k κ f (y ≫ p)
        (continuousConjAut (fiberIsoPushAlong p x y t) g) =
      arithmeticFundamentalGroupHom k κ f (x ≫ p) g := by
  intro a p q h g
  let : IsSepClosed κ := IsSepClosure.sep_closed k
  have hm : p ≫ f = q ≫ a := Limits.pullback.condition.symm
  have hbase : (x ≫ p) ≫ f = (y ≫ p) ≫ f := by
    rw [Category.assoc, Category.assoc, hm, ← Category.assoc, ← Category.assoc, h]
  exact arithmetic_labels_of_fiberIsoPushAlong_eqToIso k κ f (x ≫ p) (y ≫ p)
    (fiberIsoPushAlong p x y t) hbase (fiberIsoPushAlong_constantField k κ f x y t h hbase) g

end AlgebraicGeometry.FiniteEtale
