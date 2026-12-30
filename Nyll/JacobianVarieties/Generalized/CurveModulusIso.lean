/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.ModulusGroundScalarPullback
public import Nyll.JacobianVarieties.Generalized.ModulusIsoGroupSheaf
public import Nyll.SchemeTheory.CategoryTheory.RepresentedGroupIso
public import Nyll.JacobianVarieties.Generalized.RigidifiedSquareEquivalence

/-! # Generalized Jacobians under isomorphisms of curves with full modulus -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

open AlgebraicGeometry.RelPicard RigidifiedLineBundle

universe u

section Pullback

variable {A A' S T : Scheme.{u}} {f : A ⟶ S} {f' : A' ⟶ S}
  (e : A' ≅ A) (he : e.hom ≫ f = f') (t : T ⟶ S)

/-- Pullback of an isomorphism over the common base. -/
def pullbackCurveIso : pullback f' t ≅ pullback f t where
  hom := pullback.lift (pullback.fst f' t ≫ e.hom) (pullback.snd f' t)
    (by rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (pullback.fst f t ≫ e.inv) (pullback.snd f t)
    (by rw [Category.assoc, ← he, e.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        e.inv_hom_id, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]

@[reassoc] theorem pullbackCurveIso_hom_fst :
    (pullbackCurveIso e he t).hom ≫ pullback.fst f t = pullback.fst f' t ≫ e.hom :=
  pullback.lift_fst _ _ _

@[reassoc] theorem pullbackCurveIso_hom_snd :
    (pullbackCurveIso e he t).hom ≫ pullback.snd f t = pullback.snd f' t :=
  pullback.lift_snd _ _ _

end Pullback

section Picard

variable {R : Type u} [CommRing R] {X X' D D' : Scheme.{u}}
  {c : X ⟶ Spec (CommRingCat.of R)} {c' : X' ⟶ Spec (CommRingCat.of R)}
  {i : D ⟶ X} {i' : D' ⟶ X'}
  (e : X' ≅ X) (he : e.hom ≫ c = c')
  (a : D' ≅ D) (w : i' ≫ e.hom = a.hom ≫ i)

include he w in
/-- The isomorphism of moduli lies over the common base. -/
theorem modulusIsoOverBase : a.hom ≫ (i ≫ c) = i' ≫ c' := by
  rw [← Category.assoc, ← w, Category.assoc, he]

/-- The comparison of whole modulus inclusions after changing the test scheme. -/
theorem modulusCurveIso_square {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    modulusBaseChange c' i' t ≫ (pullbackCurveIso e he t).hom =
      (pullbackCurveIso a (modulusIsoOverBase e he a w) t).hom ≫ modulusBaseChange c i t := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackCurveIso_hom_fst, modulusBaseChange_fst,
      modulusBaseChange_fst_assoc, pullbackCurveIso_hom_fst_assoc]
    exact congrArg (pullback.fst (i' ≫ c') t ≫ ·) w
  · simp only [Category.assoc, pullbackCurveIso_hom_snd, modulusBaseChange_snd]

include he w in
/-- Pullback through the original isomorphism of curves and entire moduli
preserves the chosen modulus trivializations on every test scheme. -/
def modulusCurveIsoClassesEquiv {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    Classes (modulusBaseChange c i t) ≃* Classes (modulusBaseChange c' i' t) :=
  classesPullbackMulEquiv (pullbackCurveIso e he t)
    (pullbackCurveIso a (modulusIsoOverBase e he a w) t) (modulusCurveIso_square e he a w t)

private theorem pullbackCurveIso_naturality {C C' T T' : Scheme.{u}}
    {f : C ⟶ Spec (.of R)} {f' : C' ⟶ Spec (.of R)}
    (g : C' ≅ C) (hg : g.hom ≫ f = f')
    {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)} (ψ : SchemeHomOver t' t) :
    baseChangeSnd f' ψ ≫ (pullbackCurveIso g hg t).hom =
      (pullbackCurveIso g hg t').hom ≫ baseChangeSnd f ψ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackCurveIso_hom_fst,
      baseChangeSnd, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
  · simp only [Category.assoc, pullbackCurveIso_hom_snd, pullbackCurveIso_hom_snd_assoc,
      baseChangeSnd, pullback.lift_snd]

/-- The comparison is natural in the actual parameter scheme. -/
theorem modulusCurveIsoClassesEquiv_naturality {T T' : Over (Spec (.of R))}
    (f : T' ⟶ T) (x : (modulusPicardGroupPresheaf c i).obj (op T)) :
    modulusCurveIsoClassesEquiv e he a w T'.hom ((modulusPicardGroupPresheaf c i).map f.op x) =
      (modulusPicardGroupPresheaf c' i').map f.op
        (modulusCurveIsoClassesEquiv e he a w T.hom x) := by
  change Classes (modulusBaseChange c i T.hom) at x
  let ψ : SchemeHomOver T'.hom T.hom := ⟨f.left, f.w⟩
  let h := modulusIsoOverBase e he a w
  change classesPullback (pullbackCurveIso e he T'.hom).hom
      (pullbackCurveIso a h T'.hom).hom _
      (classesPullback (baseChangeSnd c ψ) (baseChangeSnd (i ≫ c) ψ) _ x) =
    classesPullback (baseChangeSnd c' ψ) (baseChangeSnd (i' ≫ c') ψ) _
      (classesPullback (pullbackCurveIso e he T.hom).hom (pullbackCurveIso a h T.hom).hom _ x)
  rw [classesPullback_comp, classesPullback_comp]
  exact classesPullback_congr (pullbackCurveIso_naturality e he ψ).symm
    (pullbackCurveIso_naturality a h ψ).symm _ _ x

private theorem isAlgEquivZero_pullbackIso_iff {k : Type u} [Field k] {A A' : Scheme.{u}}
    {f : A ⟶ Spec (.of k)} {f' : A' ⟶ Spec (.of k)}
    (g : A' ≅ A) (hg : g.hom ≫ f = f') (M : A.Modules) :
    IsAlgEquivZero f' ((Scheme.Modules.pullback g.hom).obj M) ↔ IsAlgEquivZero f M := by
  constructor
  · intro h
    have h' : g.inv ≫ f' = f := by rw [← hg, g.inv_hom_id_assoc]
    refine (h.pullback g.inv h').of_iso ?_
    exact (Scheme.Modules.pullbackComp g.inv g.hom).app M ≪≫
      (Scheme.Modules.pullbackCongr g.inv_hom_id).app M ≪≫
      (Scheme.Modules.pullbackId A).app M
  · intro h
    exact h.pullback g.hom hg

private theorem isAlgEquivZero_fibre_pullbackCurveIso_iff {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) {k : Type u} [Field k]
    (s : Spec (.of k) ⟶ T) (M : (pullback c t : Scheme).Modules) :
    IsAlgEquivZero (fibreAt c' t s)
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd c' t) s)).obj
        ((Scheme.Modules.pullback (pullbackCurveIso e he t).hom).obj M)) ↔
    IsAlgEquivZero (fibreAt c t s)
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj M) := by
  let E := pullbackCurveIso e he t
  let G := pullbackCurveIso E (pullbackCurveIso_hom_snd e he t) s
  have hG : G.hom ≫ fibreAt c t s = fibreAt c' t s :=
    pullbackCurveIso_hom_snd E (pullbackCurveIso_hom_snd e he t) s
  let p := pullback.fst (pullback.snd c t) s
  let q := pullback.fst (pullback.snd c' t) s
  have hp : G.hom ≫ p = q ≫ E.hom :=
    pullbackCurveIso_hom_fst E (pullbackCurveIso_hom_snd e he t) s
  let hM := (Scheme.Modules.pullbackComp q E.hom).app M ≪≫
    (Scheme.Modules.pullbackCongr hp.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp G.hom p).app M).symm
  exact ⟨fun h => (isAlgEquivZero_pullbackIso_iff G hG _).mp (h.of_iso hM),
    fun h => ((isAlgEquivZero_pullbackIso_iff G hG _).mpr h).of_iso hM.symm⟩

/-- Isomorphic curve and modulus diagrams give the same geometric-fibre
degree-zero condition. -/
theorem modulusCurveIsoClassesEquiv_zero_iff {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (x : Classes (modulusBaseChange c i t)) :
    modulusCurveIsoClassesEquiv e he a w t x ∈
      (modulusPicardZeroSubfunctor c' i').obj (op (Over.mk t)) ↔
      x ∈ (modulusPicardZeroSubfunctor c i).obj (op (Over.mk t)) := by
  induction x using Quotient.ind with
  | _ M =>
    change Unrigidified.FibrewiseZero (c := c') (t := t)
        ⟨(Scheme.Modules.pullback (pullbackCurveIso e he t).hom).obj M.L, _⟩ ↔
      Unrigidified.FibrewiseZero (c := c) (t := t) ⟨M.L, M.isInvertible⟩
    exact ⟨fun h k _ _ s => (isAlgEquivZero_fibre_pullbackCurveIso_iff e he t s M.L).mp (h k s),
      fun h k _ _ s => (isAlgEquivZero_fibre_pullbackCurveIso_iff e he t s M.L).mpr (h k s)⟩

include he w in
/-- The isomorphism of curve-modulus diagrams on the degree-zero classes. -/
def modulusCurveIsoZeroClassesEquiv (T : Over (Spec (.of R))) :
    (modulusPicardZeroGroupPresheaf c i).obj (op T) ≃*
      (modulusPicardZeroGroupPresheaf c' i').obj (op T) where
  toFun x := ⟨modulusCurveIsoClassesEquiv e he a w T.hom x.val,
    (modulusCurveIsoClassesEquiv_zero_iff e he a w T.hom x.val).mpr x.property⟩
  invFun y := ⟨(modulusCurveIsoClassesEquiv e he a w T.hom).symm y.val,
    (modulusCurveIsoClassesEquiv_zero_iff e he a w T.hom _).mp (by
      rw [MulEquiv.apply_symm_apply]
      exact y.property)⟩
  left_inv x := Subtype.ext ((modulusCurveIsoClassesEquiv e he a w T.hom).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((modulusCurveIsoClassesEquiv e he a w T.hom).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext ((modulusCurveIsoClassesEquiv e he a w T.hom).map_mul x.val y.val)

include he w in
/-- The comparison on the original Picard-zero group presheaves. -/
def modulusPicardZeroGroupCurveIso :
    modulusPicardZeroGroupPresheaf c i ≅ modulusPicardZeroGroupPresheaf c' i' :=
  NatIso.ofComponents (fun T => (modulusCurveIsoZeroClassesEquiv e he a w T.unop).toCommGrpIso)
    (fun f => by
      refine CommGrpCat.hom_ext (MonoidHom.ext fun x => ?_)
      apply Subtype.ext
      exact modulusCurveIsoClassesEquiv_naturality e he a w f.unop x.val)

attribute [local instance] filteredCommGrpHasColimitsOfShape

include he w in
/-- The comparison of the fppf Picard-zero group sheaves. -/
def modulusPicardZeroGroupSheafCurveIso :
    modulusPicardZeroGroupSheaf c i ≅ modulusPicardZeroGroupSheaf c' i' :=
  (presheafToSheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))
    CommGrpCat.{u + 1}).mapIso (modulusPicardZeroGroupCurveIso e he a w)

end Picard

section ClosedModulus

variable {K : Type u} [Field K] {C C' A A' : Scheme.{u}}
  {c : C ⟶ Spec (.of K)} {c' : C' ⟶ Spec (.of K)}
  {i : A ⟶ C} {i' : A' ⟶ C'} [IsClosedImmersion i] [IsClosedImmersion i']
  (e : C' ≅ C) (he : e.hom ≫ c = c') (a : A' ≅ A)
  (w : i' ≫ e.hom = a.hom ≫ i)

include he w in
/-- Transport of the class on the original curve agrees with transport
on the identity test scheme. -/
theorem closedModulusIdentityClassesEquiv_curveIso
    (g : i'.ker.subscheme ⟶ i.ker.subscheme)
    (wg : i'.ker.subschemeι ≫ e.hom = g ≫ i.ker.subschemeι)
    (z : Classes i.ker.subschemeι) :
    modulusCurveIsoClassesEquiv e he a w (𝟙 (Spec (.of K)))
        (closedModulusIdentityClassesEquiv c i z) =
      closedModulusIdentityClassesEquiv c' i' (classesPullback e.hom g wg z) := by
  let t := 𝟙 (Spec (.of K))
  let b := pullbackCurveIso a (modulusIsoOverBase e he a w) t
  have hg : a.hom ≫ i.toImage = i'.toImage ≫ g := by
    apply (cancel_mono i.ker.subschemeι).mp
    rw [Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, ← wg,
      Scheme.Hom.toImage_imageι_assoc, w]
  change classesPullback (pullbackCurveIso e he t).hom b.hom _
      (closedModulusIdentityClassesEquiv c i z) = _
  rw [closedModulusIdentityClassesEquiv_apply, closedModulusIdentityClassesEquiv_apply,
    classesPullback_comp, classesPullback_comp]
  refine classesPullback_congr (pullbackCurveIso_hom_fst e he t) ?_ _ _ z
  change b.hom ≫ (pullback.fst (i ≫ c) t ≫ i.toImage) =
    (pullback.fst (i' ≫ c') t ≫ i'.toImage) ≫ g
  rw [pullbackCurveIso_hom_fst_assoc]
  exact congrArg (pullback.fst (i' ≫ c') t ≫ ·) hg

end ClosedModulus

section Schemes

attribute [local instance] filteredCommGrpHasColimitsOfShape

variable {K : Type u} [Field K] {C C' : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) (c' : C' ⟶ Spec (.of K))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c']
  {d d' : ℕ}
  (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (D' : RelEffCartierDiv c' d' (𝟙 (Spec (.of K))))
  (e : C' ≅ C) (he : e.hom ≫ c = c')

local notation "J" => Scheme.fppfTopology.over (Spec (CommRingCat.of K))
local notation "i" => modulusCurveMap D
local notation "i'" => modulusCurveMap D'

include he in
/-- Isomorphic curves with isomorphic full modulus schemes have canonically
isomorphic generalized Jacobians, via pullback of rigidified line bundles. -/
def groupSchemeCurveIso
    (a : D'.I.subscheme ≅ D.I.subscheme) (w : i' ≫ e.hom = a.hom ≫ i) :
    groupScheme c D ≅ groupScheme c' D' := by
  cases d <;> cases d'
  all_goals
    exact SchemeTheory.RepresentedGroups.iso _ _
      (groupRepresentable c D) (groupRepresentable c' D')
      ((sheafToPresheaf J CommGrpCat.{u + 1}).mapIso
        (modulusPicardZeroGroupSheafCurveIso e he a w))

/-- The comparison of generalized Jacobians acts by the given pullback
on the classifying sheaf at every test point. -/
theorem groupSchemeCurveIso_classifies
    (a : D'.I.subscheme ≅ D.I.subscheme) (w : i' ≫ e.hom = a.hom ≫ i)
    {T : Over (Spec (.of K))} (p : T ⟶ (groupScheme c D).X) :
    pointEquiv c' D' T (p ≫ (groupSchemeCurveIso c c' D D' e he a w).hom.hom.hom.hom) =
      ((modulusPicardZeroGroupSheafCurveIso e he a w).hom.hom.app (op T)).hom
        (pointEquiv c D T p) := by
  cases d <;> cases d'
  all_goals
    exact SchemeTheory.RepresentedGroups.mapMorphism_homEquiv _ _
      (groupRepresentable c D) (groupRepresentable c' D')
      (modulusPicardZeroGroupSheafCurveIso e he a w).hom.hom p

/-- On a test scheme where the class is given by a rigidified bundle, the
Jacobian comparison sends that point to the point of its actual pullback. -/
theorem groupSchemeCurveIso_classifies_raw
    (a : D'.I.subscheme ≅ D.I.subscheme) (w : i' ≫ e.hom = a.hom ≫ i)
    {T : Over (Spec (.of K))} (x : modulusPicardZeroSubgroup c i T) :
    let P := modulusPicardZeroGroupPresheaf c i
    let P' := modulusPicardZeroGroupPresheaf c' i'
    let y := modulusCurveIsoZeroClassesEquiv e he a w T x
    (pointEquiv c D T).symm (((toSheafify J P).app (op T)).hom x) ≫
        (groupSchemeCurveIso c c' D D' e he a w).hom.hom.hom.hom =
      (pointEquiv c' D' T).symm (((toSheafify J P').app (op T)).hom y) := by
  intro P P' y
  apply (pointEquiv c' D' T).injective
  let a₀ := (modulusPicardZeroGroupCurveIso e he a w).hom
  let H := ((modulusPicardZeroGroupSheafCurveIso e he a w).hom.hom.app (op T)).hom
  let x₀ : (modulusPicardZeroGroupSheaf c i).obj.obj (op T) :=
    ((toSheafify J P).app (op T)).hom x
  let y₀ : (modulusPicardZeroGroupSheaf c' i').obj.obj (op T) :=
    ((toSheafify J P').app (op T)).hom y
  rw [groupSchemeCurveIso_classifies]
  change H (pointEquiv c D T ((pointEquiv c D T).symm x₀)) =
    pointEquiv c' D' T ((pointEquiv c' D' T).symm y₀)
  calc
    _ = H x₀ := congrArg H ((pointEquiv c D T).apply_symm_apply x₀)
    _ = y₀ := (ConcreteCategory.congr_hom
      (NatTrans.congr_app (toSheafify_naturality J a₀) (op T)) x).symm
    _ = _ := ((pointEquiv c' D' T).apply_symm_apply y₀).symm

end Schemes

end AlgebraicGeometry.GeneralizedJacobian
