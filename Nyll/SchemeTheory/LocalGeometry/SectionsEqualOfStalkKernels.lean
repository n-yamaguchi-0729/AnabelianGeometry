/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Equality of sections of a local spectrum from their stalk kernels
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace eq_of_section_of_base_closedPoint_eq_of_ker_stalkMap_le

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace B12C5

theorem presheaf_map_eqToHom_op_apply {X : Scheme.{u}} {U V : X.Opens} (h : U = V)
    (t : Γ(X, V)) : (X.presheaf.map (eqToHom h).op).hom t = cast (by rw [h]) t := by
  subst h
  change (X.presheaf.map (𝟙 (Opposite.op U))).hom t = t
  exact congrArg (fun f : Γ(X, U) ⟶ Γ(X, U) => f.hom t)
    (X.presheaf.map_id (Opposite.op U))

variable {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of
  A))

/-- The global section obtained by pulling back an element of the base ring. -/
noncomputable def const (a : A) : Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ c.appTop).hom a

omit [IsLocalRing A] in
theorem app_top_const (σ : Spec (CommRingCat.of A) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (a : A) :
    (σ.app ⊤).hom (const c a) = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a := by
  change (c.appTop ≫ σ.appTop) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
  rw [← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem topGerm_stalkClosedPointTo_const (σ : Spec (CommRingCat.of A) ⟶ X)
    (hσ : σ ≫ c = 𝟙 _) (a : A) :
    (X.presheaf.germ ⊤ (σ.base (IsLocalRing.closedPoint A)) trivial ≫
      Scheme.stalkClosedPointTo σ).hom (const c a) = a := by
  have h :
      X.presheaf.germ ⊤ (σ.base (IsLocalRing.closedPoint A)) trivial ≫
        Scheme.stalkClosedPointTo σ = σ.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom :=
    Scheme.germ_stalkClosedPointTo σ ⊤ trivial
  rw [h]
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
    ((σ.appTop).hom (const c a)) = a
  have happ :
      (σ.appTop).hom (const c a) = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a :=
    app_top_const c σ hσ a
  rw [happ]
  exact (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.apply_symm_apply a

theorem stalkClosedPointTo_germ_const (σ : Spec (CommRingCat.of A) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (a : A)
    (U : X.Opens) (hU : σ.base (IsLocalRing.closedPoint A) ∈ U) :
    (Scheme.stalkClosedPointTo σ).hom
      ((X.presheaf.germ U (σ.base (IsLocalRing.closedPoint A)) hU).hom
        ((X.presheaf.map (homOfLE (le_top (a := U))).op).hom (const c a))) = a := by
  rw [← CommRingCat.comp_apply (X.presheaf.map _), TopCat.Presheaf.germ_res]
  exact topGerm_stalkClosedPointTo_const c σ hσ a
omit [IsLocalRing A] in
theorem stalkClosedPointTo_apply [IsLocalRing A] (σ : Spec (CommRingCat.of A) ⟶ X) (z :
  X.presheaf.stalk (σ.base (IsLocalRing.closedPoint A))) :
    (Scheme.stalkClosedPointTo σ).hom z = (stalkClosedPointIso (CommRingCat.of A)).hom.hom
      ((σ.stalkMap (IsLocalRing.closedPoint A)).hom z) := rfl

theorem stalkMap_eq_zero_iff (σ : Spec (CommRingCat.of A) ⟶ X) (z : X.presheaf.stalk (σ.base
  (IsLocalRing.closedPoint A))) :
    (σ.stalkMap (IsLocalRing.closedPoint A)).hom z = 0 ↔ (Scheme.stalkClosedPointTo σ).hom z =
      0 := by
  rw [stalkClosedPointTo_apply]
  exact (map_eq_zero_iff _
    (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso
      (CommRingCat.of A)).hom).injective).symm

end B12C5

open B12C5 in
theorem _root_.AlgebraicGeometry.eq_of_section_of_base_closedPoint_eq_of_ker_stalkMap_le
    {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    (σ σ' : Spec (CommRingCat.of A) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (hσ' : σ' ≫ c = 𝟙 _)
    (hx : σ'.base (IsLocalRing.closedPoint A) = σ.base (IsLocalRing.closedPoint A))
    (hker : ∀ (U : X.Opens) (hU : σ.base (IsLocalRing.closedPoint A) ∈ U) (s : X.presheaf.obj
      (Opposite.op U)),
      (σ.stalkMap (IsLocalRing.closedPoint A)).hom (X.presheaf.germ U (σ.base
        (IsLocalRing.closedPoint A)) hU s) = 0 →
      (σ'.stalkMap (IsLocalRing.closedPoint A)).hom
        (X.presheaf.germ U (σ'.base (IsLocalRing.closedPoint A)) (by rw [hx]; exact hU) s) = 0) :
    σ = σ' := by
  let p := IsLocalRing.closedPoint A
  let e := X.presheaf.stalkCongr (Inseparable.of_eq hx.symm)
  let f : X.presheaf.stalk (σ p) →+* A := (Scheme.stalkClosedPointTo σ).hom
  let g : X.presheaf.stalk (σ p) →+* A := (e.hom ≫ Scheme.stalkClosedPointTo σ').hom
  let r : A →+* X.presheaf.stalk (σ p) :=
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ c.appTop ≫
      X.presheaf.germ ⊤ (σ p) trivial).hom
  have hf : f.comp r = RingHom.id A := by
    ext a
    change (Scheme.stalkClosedPointTo σ).hom
      ((X.presheaf.germ ⊤ (σ p) trivial).hom (const c a)) = a
    exact topGerm_stalkClosedPointTo_const c σ hσ a
  have htransport (U : X.Opens) (hp : σ p ∈ U) :
      X.presheaf.germ U (σ p) hp ≫ e.hom =
        X.presheaf.germ U (σ' p) (hx.symm ▸ hp) :=
    X.presheaf.germ_stalkSpecializes hp (Inseparable.of_eq hx.symm).ge
  have hg : g.comp r = RingHom.id A := by
    ext a
    change ((X.presheaf.germ ⊤ (σ p) trivial ≫ e.hom) ≫ Scheme.stalkClosedPointTo σ').hom
      (const c a) = a
    refine (congrArg (fun m : Γ(X, ⊤) ⟶ X.presheaf.stalk (σ' p) =>
      (m ≫ Scheme.stalkClosedPointTo σ').hom (const c a)) (htransport ⊤ trivial)).trans ?_
    exact topGerm_stalkClosedPointTo_const c σ' hσ' a
  have hle : RingHom.ker f ≤ RingHom.ker g := by
    intro z hz
    obtain ⟨U, hp, s, rfl⟩ := X.presheaf.exists_germ_eq z
    have hz' := hker U hp s ((stalkMap_eq_zero_iff σ _).2 hz)
    change ((X.presheaf.germ U (σ p) hp ≫ e.hom) ≫ Scheme.stalkClosedPointTo σ').hom s = 0
    rw [htransport]
    exact (stalkMap_eq_zero_iff σ' _).1 hz'
  have hs : Function.Surjective f := fun a => ⟨r a, DFunLike.congr_fun hf a⟩
  let d : A →+* A := (Ideal.Quotient.lift (RingHom.ker f) g (fun z hz => hle hz)).comp
    (f.quotientKerEquivOfSurjective hs).symm.toRingHom
  have hd : d.comp f = g := by
    dsimp only [d]
    rw [RingHom.comp_assoc, RingHom.quotientKerEquivOfSurjective_symm_comp]
    rfl
  have hd_id : d = RingHom.id A := by
    simpa only [RingHom.comp_assoc, hf, hg, RingHom.comp_id] using
      congrArg (fun k : X.presheaf.stalk (σ p) →+* A => k.comp r) hd
  apply (SpecToEquivOfLocalRing X (CommRingCat.of A)).injective
  rw [SpecToEquivOfLocalRing_eq_iff]
  refine ⟨hx.symm, CommRingCat.hom_ext ?_⟩
  change f = g
  simpa only [hd_id, RingHom.id_comp] using hd
end AlgebraicCurves.Geometry.Schemes.Proofs.eq_of_section_of_base_closedPoint_eq_of_ker_stalkMap_le
end ProofImplementation
