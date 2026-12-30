/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.CoefficientProjectionTower
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport

/-! # Arithmetic labels under a geometric comparison with different source fields -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AnabelianGeometry.ArithmeticIsomorphisms

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

variable {Ω Λ : Type u} [Field Ω] [Field Λ] {U V W : Scheme.{u}}

section Coefficients

variable {E K : Type u} [Field E] [Field K] [Algebra E K] [IsSepClosure E K]
  [IsSepClosed K] [IsSepClosed Ω] [IsSepClosed Λ]
  [Algebra E Ω] [Algebra E Λ] [Algebra K Ω] [Algebra K Λ]
  [IsScalarTower E K Ω] [IsScalarTower E K Λ]

private theorem fieldFiberExtensionIso_comp_path
    (q : fib K Ω ≅ fib K Λ) :
    fieldFiberExtensionIso K K Ω ≪≫ q = fieldFiberExtensionIso K K Λ := by
  let a := fieldFiberExtensionIso K K Ω ≪≫ q
  let b := fieldFiberExtensionIso K K Λ
  let c : Aut (fib K Λ) := Aut.of (b.symm ≪≫ a)
  let : Subsingleton (π₁ᵉᵗ(ξ K Λ)) :=
    subsingleton_fundamentalGroup_of_isSepClosed K (ξ K Λ)
  have h : b.symm ≪≫ a = Iso.refl _ := congrArg Aut.asIso (Subsingleton.elim c 1)
  change a = b
  calc
    a = b ≪≫ (b.symm ≪≫ a) := by rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
    _ = b := by rw [h, Iso.trans_refl]

omit [IsSepClosure E K] in
private theorem fieldPathMap_agrees_extension
    (q : fib K Ω ≅ fib K Λ) :
    fieldFiberExtensionIso E K Ω ≪≫
      (fieldPullbackFiberIso E K Ω).symm ≪≫
        Functor.isoWhiskerLeft (pullback (ξ E K)) q ≪≫ fieldPullbackFiberIso E K Λ =
      fieldFiberExtensionIso E K Λ := by
  let W := pullback (ξ E K)
  let t := fieldPullbackFiberIso E K K
  let a := fieldPullbackFiberIso E K Ω
  let b := fieldPullbackFiberIso E K Λ
  let u := fieldFiberExtensionIso K K Ω
  let v := fieldFiberExtensionIso K K Λ
  have hΩ : W.isoWhiskerLeft u ≪≫ a = t ≪≫ fieldFiberExtensionIso E K Ω :=
    fieldFiberExtensionIso_pullback E K K Ω
  have hΛ : W.isoWhiskerLeft v ≪≫ b = t ≪≫ fieldFiberExtensionIso E K Λ :=
    fieldFiberExtensionIso_pullback E K K Λ
  change fieldFiberExtensionIso E K Ω ≪≫ a.symm ≪≫ W.isoWhiskerLeft q ≪≫ b =
    fieldFiberExtensionIso E K Λ
  have hu : fieldFiberExtensionIso E K Ω ≪≫ a.symm =
      t.symm ≪≫ Functor.isoWhiskerLeft W u := by
    calc
      _ = t.symm ≪≫ (t ≪≫ fieldFiberExtensionIso E K Ω) ≪≫ a.symm := by
        simp only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      _ = _ := by
        rw [← hΩ]
        simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  calc
    _ = (fieldFiberExtensionIso E K Ω ≪≫ a.symm) ≪≫
          Functor.isoWhiskerLeft W q ≪≫ b := by simp only [Iso.trans_assoc]
    _ = t.symm ≪≫ Functor.isoWhiskerLeft W (u ≪≫ q) ≪≫ b := by
      rw [hu, Functor.isoWhiskerLeft_trans]
      simp only [Iso.trans_assoc]
    _ = _ := by
      rw [fieldFiberExtensionIso_comp_path, ← Iso.trans_assoc t.symm, Iso.trans_assoc
        t.symm (Functor.isoWhiskerLeft W v) b, hΛ, ← Iso.trans_assoc,
        Iso.symm_self_id, Iso.refl_trans]

private theorem inverseEqToIso {C : Type*} [Category C] {a b : C} (h : a = b) :
    (eqToIso h).symm = eqToIso h.symm := by
  subst b
  rfl

omit [IsSepClosure E K] [IsSepClosed K] in
private theorem fieldPathMap_eq_standard
    (x : Spec (.of Ω) ⟶ Spec (.of K)) (y : Spec (.of Λ) ⟶ Spec (.of K))
    (t : fiber x ≅ fiber y) (hx : x = ξ K Ω) (hy : y = ξ K Λ)
    (hxb : x ≫ ξ E K = ξ E Ω) (hyb : y ≫ ξ E K = ξ E Λ) :
    (eqToIso (congrArg fiber hxb)).symm ≪≫ fiberIsoPushAlong (ξ E K) x y t ≪≫
        eqToIso (congrArg fiber hyb) =
      (fieldPullbackFiberIso E K Ω).symm ≪≫
        Functor.isoWhiskerLeft (pullback (ξ E K))
          ((eqToIso (congrArg fiber hx)).symm ≪≫ t ≪≫ eqToIso (congrArg fiber hy)) ≪≫
        fieldPullbackFiberIso E K Λ := by
  subst x
  subst y
  have hΩ : fieldPullbackFiberIso E K Ω =
      pullbackFiberIso (ξ E K) (ξ K Ω) ≪≫ eqToIso (congrArg fiber hxb) :=
    fieldPullbackFiberIso_eq_pointed E K Ω
  have hΛ : fieldPullbackFiberIso E K Λ =
      pullbackFiberIso (ξ E K) (ξ K Λ) ≪≫ eqToIso (congrArg fiber hyb) :=
    fieldPullbackFiberIso_eq_pointed E K Λ
  rw [hΩ, hΛ]
  simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl,
    fiberIsoPushAlong, Iso.trans_symm, Iso.trans_assoc]

/-- A comparison over the same algebraically closed coefficient field has
exact compatibility with the coefficient projections at both endpoints. -/
theorem coefficientProjection_fiberIsoPushAlong
    {X : Scheme.{u}} (f : X ⟶ Spec (.of E))
    (x : Spec (.of Ω) ⟶ Limits.pullback (ξ E K) f)
    (y : Spec (.of Λ) ⟶ Limits.pullback (ξ E K) f)
    (t : fiber x ≅ fiber y)
    (hx : x ≫ Limits.pullback.fst (ξ E K) f = ξ K Ω)
    (hy : y ≫ Limits.pullback.fst (ξ E K) f = ξ K Λ)
    (hxb : (x ≫ Limits.pullback.snd (ξ E K) f) ≫ f = ξ E Ω)
    (hyb : (y ≫ Limits.pullback.snd (ξ E K) f) ≫ f = ξ E Λ)
    (g : π₁ᵉᵗ(x ≫ Limits.pullback.snd (ξ E K) f)) :
    let r := Limits.pullback.snd (ξ E K) f
    coefficientProjection E K Λ f (y ≫ r) hyb
        (continuousConjAut (fiberIsoPushAlong r x y t) g) =
      coefficientProjection E K Ω f (x ≫ r) hxb g := by
  intro r
  let p := Limits.pullback.fst (ξ E K) f
  let m := p ≫ ξ E K
  let eΩ := eqToIso (congrArg fiber hxb)
  let eΛ := eqToIso (congrArg fiber hyb)
  let q := (eqToIso (congrArg fiber hx)).symm ≪≫
    fiberIsoPushAlong p x y t ≪≫ eqToIso (congrArg fiber hy)
  have hm : m = r ≫ f := Limits.pullback.condition
  have hxm : (x ≫ r) ≫ f = x ≫ m := (Category.assoc _ _ _).trans (congrArg (x ≫ ·) hm.symm)
  have hym : (y ≫ r) ≫ f = y ≫ m := (Category.assoc _ _ _).trans (congrArg (y ≫ ·) hm.symm)
  have hxp : (x ≫ p) ≫ ξ E K = x ≫ m := Category.assoc _ _ _
  have hyp : (y ≫ p) ≫ ξ E K = y ≫ m := Category.assoc _ _ _
  let P := fiberIsoPushAlong f (x ≫ r) (y ≫ r) (fiberIsoPushAlong r x y t)
  let A := (fieldPullbackFiberIso E K Ω).symm ≪≫
    Functor.isoWhiskerLeft (pullback (ξ E K)) q ≪≫ fieldPullbackFiberIso E K Λ
  have hA : P ≪≫ eΛ = eΩ ≪≫ A := by
    let ex := eqToIso (congrArg fiber hxm)
    let ey := eqToIso (congrArg fiber hym)
    let ax := eqToIso (congrArg fiber hxp)
    let ay := eqToIso (congrArg fiber hyp)
    let H := fiberIsoPushAlong (ξ E K) (x ≫ p) (y ≫ p) (fiberIsoPushAlong p x y t)
    have hmx : fiberIsoPushAlong m x y t = ex.symm ≪≫ P ≪≫ ey :=
      fiberIsoPushAlong_comp r f m hm x y t hxm hym
    have hmp : fiberIsoPushAlong m x y t = ax.symm ≪≫ H ≪≫ ay :=
      fiberIsoPushAlong_comp p (ξ E K) m rfl x y t hxp hyp
    have hxq : (x ≫ p) ≫ ξ E K = ξ E Ω := (hxp.trans hxm.symm).trans hxb
    have hyq : (y ≫ p) ≫ ξ E K = ξ E Λ := (hyp.trans hym.symm).trans hyb
    have hcast : (eqToIso (congrArg fiber hxq)).symm ≪≫ H ≪≫
        eqToIso (congrArg fiber hyq) = A :=
      fieldPathMap_eq_standard (x ≫ p) (y ≫ p) _ hx hy hxq hyq
    have hxIso : (eqToIso (congrArg fiber hxq)).symm = eΩ.symm ≪≫ ex ≪≫ ax.symm := by
      change eqToIso (congrArg fiber hxq.symm) = _
      simp only [eΩ, ex, ax, inverseEqToIso, eqToIso_trans]
    have hyIso : eqToIso (congrArg fiber hyq) = ay ≪≫ ey.symm ≪≫ eΛ := by
      simp only [ay, ey, eΛ, inverseEqToIso, eqToIso_trans]
    calc
      P ≪≫ eΛ = ex ≪≫ (ex.symm ≪≫ P ≪≫ ey) ≪≫ ey.symm ≪≫ eΛ := by
        simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
      _ = ex ≪≫ (ax.symm ≪≫ H ≪≫ ay) ≪≫ ey.symm ≪≫ eΛ :=
        congrArg (fun z => ex ≪≫ z ≪≫ ey.symm ≪≫ eΛ) (hmx.symm.trans hmp)
      _ = eΩ ≪≫ ((eqToIso (congrArg fiber hxq)).symm ≪≫ H ≪≫
           eqToIso (congrArg fiber hyq)) := by
        rw [hxIso, hyIso]
        simp only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
      _ = eΩ ≪≫ A := congrArg (eΩ ≪≫ ·) hcast
  have hA' : A ≪≫ (fieldFiberExtensionIso E K Λ).symm =
      (fieldFiberExtensionIso E K Ω).symm := by
    have h := fieldPathMap_agrees_extension (E := E) q
    change fieldFiberExtensionIso E K Ω ≪≫ A = _ at h
    calc
      _ = A ≪≫ (fieldFiberExtensionIso E K Ω ≪≫ A).symm :=
        congrArg (fun z => A ≪≫ z.symm) h.symm
      _ = _ := by rw [Iso.trans_symm, Iso.self_symm_id_assoc]
  have ht : P ≪≫ coefficientFiberComparison E K Λ f (y ≫ r) hyb =
      coefficientFiberComparison E K Ω f (x ≫ r) hxb := by
    change P ≪≫ eΛ ≪≫ (fieldFiberExtensionIso E K Λ).symm =
      eΩ ≪≫ (fieldFiberExtensionIso E K Ω).symm
    rw [← Iso.trans_assoc P, hA, Iso.trans_assoc, hA']
  have hmon : P.conjAut (fundamentalGroupHom f (x ≫ r) g) =
      fundamentalGroupHom f (y ≫ r) (continuousConjAut (fiberIsoPushAlong r x y t) g) :=
    fundamentalGroupHom_conjAut f (x ≫ r) (y ≫ r) (fiberIsoPushAlong r x y t) g
  let ε := suppliedGaloisEquivFundamentalGroup E K
  change ε.symm ((coefficientFiberComparison E K Λ f (y ≫ r) hyb).conjAut
      (fundamentalGroupHom f (y ≫ r) (continuousConjAut (fiberIsoPushAlong r x y t) g))) =
    ε.symm ((coefficientFiberComparison E K Ω f (x ≫ r) hxb).conjAut
      (fundamentalGroupHom f (x ≫ r) g))
  rw [← hmon, ← Iso.trans_conjAut, ht]

end Coefficients

end AlgebraicGeometry.FiniteEtale
