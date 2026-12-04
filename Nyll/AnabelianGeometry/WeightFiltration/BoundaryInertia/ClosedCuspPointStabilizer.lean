module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspStalkResiduePoint

/-! # The literal geometric cusp stabilizer from its original local coefficients -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

universe u

/-- A lifted point of a constant pullback is fixed by coefficient transport
if and only if all original local coefficients evaluated at it are fixed. -/
theorem baseChange_point_fixed_iff_stalkClosedPointTo
    {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    {C Z : Scheme.{u}} (c : C ⟶ Spec (.of k))
    (e : Z ≅ pullback c (Spec.map (CommRingCat.ofHom (algebraMap k κ))))
    (x : Spec (.of κ) ⟶ Z) (θ : Z ≅ Z) (σ : κ ≃+* κ) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let f := e.hom ≫ pullback.fst c b
    let g := e.hom ≫ pullback.snd c b
    let σS := Spec.map (CommRingCat.ofHom σ.toRingHom)
    x ≫ g = 𝟙 _ →
    θ.hom ≫ f = f →
    θ.hom ≫ g = g ≫ σS →
    (x ≫ θ.hom = σS ≫ x ↔
      ∀ a : C.presheaf.stalk (f (x (IsLocalRing.closedPoint κ))),
        σ ((stalkClosedPointTo x).hom ((f.stalkMap (x (IsLocalRing.closedPoint κ))).hom a)) =
          (stalkClosedPointTo x).hom ((f.stalkMap (x (IsLocalRing.closedPoint κ))).hom a)) := by
  intro b f g σS hx hθf hθg
  constructor
  · intro h a
    exact fixed_stalkClosedPointTo_comp_of_fixed_point f x θ σ hθf h a
  · intro h
    let z := x (IsLocalRing.closedPoint κ)
    let y := f z
    let ρ : C.presheaf.stalk y ⟶ CommRingCat.of κ := f.stalkMap z ≫ stalkClosedPointTo x
    have hρ : Spec.map ρ ≫ C.fromSpecStalk y = x ≫ f := by
      change Spec.map (f.stalkMap z ≫ stalkClosedPointTo x) ≫ C.fromSpecStalk y = _
      rw [Spec.map_comp, Category.assoc, SpecMap_stalkMap_fromSpecStalk,
        ← Category.assoc, Spec_stalkClosedPointTo_fromSpecStalk]
    have hσρ : ρ ≫ CommRingCat.ofHom σ.toRingHom = ρ := by
      apply CommRingCat.hom_ext
      exact RingHom.ext h
    have hσ : σS ≫ Spec.map ρ = Spec.map ρ :=
      (Spec.map_comp ρ (CommRingCat.ofHom σ.toRingHom)).symm.trans
        (congrArg (fun m => Spec.map m) hσρ)
    have hproj : x ≫ f = σS ≫ (x ≫ f) := by
      calc
        x ≫ f = Spec.map ρ ≫ C.fromSpecStalk y := hρ.symm
        _ = (σS ≫ Spec.map ρ) ≫ C.fromSpecStalk y :=
          congrArg (· ≫ C.fromSpecStalk y) hσ.symm
        _ = σS ≫ (x ≫ f) := (Category.assoc _ _ _).trans (congrArg (σS ≫ ·) hρ)
    apply (cancel_mono e.hom).mp
    apply pullback.hom_ext
    · change ((x ≫ θ.hom) ≫ e.hom) ≫ pullback.fst c b =
        ((σS ≫ x) ≫ e.hom) ≫ pullback.fst c b
      simp only [Category.assoc]
      change x ≫ θ.hom ≫ f = σS ≫ x ≫ f
      rw [hθf]
      exact hproj
    · change ((x ≫ θ.hom) ≫ e.hom) ≫ pullback.snd c b =
        ((σS ≫ x) ≫ e.hom) ≫ pullback.snd c b
      simp only [Category.assoc]
      change x ≫ θ.hom ≫ g = σS ≫ x ≫ g
      rw [hθg, ← Category.assoc x g σS, hx, Category.id_comp, Category.comp_id]

end AlgebraicGeometry.Scheme
