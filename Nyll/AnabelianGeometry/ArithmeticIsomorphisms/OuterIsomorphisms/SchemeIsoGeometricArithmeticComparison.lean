/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterSchemeIsomorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport

/-!
# One scheme isomorphism on the original geometric and arithmetic groups

The map of geometric schemes is the actual base change of the given
isomorphism. An isomorphism between the geometric point fibers gives the
comparison on the arithmetic fibers by whiskering along the coefficient
projection. The resulting two group maps commute with this projection
and the arithmetic map lies over the original Galois group.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

section BaseChange

variable {S T X Y : Scheme.{u}} (a : T ⟶ S) (f : X ⟶ S) (g : Y ⟶ S)
    (I : X ≅ Y) (hi : I.hom ≫ g = f)

/-- Base change of the actual scheme isomorphism over the given common base. -/
noncomputable def coefficientBaseChangeSchemeIso :
    Limits.pullback a f ≅ Limits.pullback a g := by
  have hi' : I.inv ≫ f = g := by rw [← hi, Iso.inv_hom_id_assoc]
  let h : (Limits.pullback a f : Scheme) ⟶ Limits.pullback a g :=
    Limits.pullback.lift (Limits.pullback.fst a f) (Limits.pullback.snd a f ≫ I.hom)
      (by rw [Category.assoc, hi, Limits.pullback.condition])
  let v : (Limits.pullback a g : Scheme) ⟶ Limits.pullback a f :=
    Limits.pullback.lift (Limits.pullback.fst a g) (Limits.pullback.snd a g ≫ I.inv)
      (by rw [Category.assoc, hi', Limits.pullback.condition])
  have hh : h ≫ Limits.pullback.snd a g = Limits.pullback.snd a f ≫ I.hom :=
    Limits.pullback.lift_snd _ _ _
  have hv : v ≫ Limits.pullback.snd a f = Limits.pullback.snd a g ≫ I.inv :=
    Limits.pullback.lift_snd _ _ _
  refine ⟨h, v, ?_, ?_⟩
  · apply Limits.pullback.hom_ext
    · simp only [h, v, Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, hv, ← Category.assoc, hh, Category.assoc,
        I.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply Limits.pullback.hom_ext
    · simp only [h, v, Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, hh, ← Category.assoc, hv, Category.assoc,
        I.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The base change keeps the original coefficient projection. -/
theorem coefficientBaseChangeSchemeIso_fst :
    (coefficientBaseChangeSchemeIso a f g I hi).hom ≫ Limits.pullback.fst a g =
      Limits.pullback.fst a f :=
  Limits.pullback.lift_fst _ _ _

/-- The base change projects to the specified original isomorphism. -/
theorem coefficientBaseChangeSchemeIso_snd :
    (coefficientBaseChangeSchemeIso a f g I hi).hom ≫ Limits.pullback.snd a g =
      Limits.pullback.snd a f ≫ I.hom :=
  Limits.pullback.lift_snd _ _ _

end BaseChange

section Marked

variable {Ω : Type u} [Field Ω]

private theorem eqToIso_fiber_conjAut
    {S : Scheme.{u}} {a b : Spec (.of Ω) ⟶ S} (h : a = b) (z : Aut (fiber a)) :
    (eqToIso (congrArg fiber h)).conjAut z = h ▸ z := by
  subst b
  apply Aut.ext
  rw [eqToIso_refl, Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]

/-- The two original fundamental-group homomorphisms around a commuting
scheme square agree under its actual equality of geometric points. -/
theorem conjugation_fundamentalGroupHom_commuting_square
    {U V X Y : Scheme.{u}} (p : U ⟶ X) (q : V ⟶ Y)
    (j : U ⟶ V) (i : X ⟶ Y) (hsquare : j ≫ q = p ≫ i)
    (x : Spec (.of Ω) ⟶ U) (z : Aut (fiber x)) :
    let ha : (x ≫ p) ≫ i = (x ≫ j) ≫ q := by
      simp only [Category.assoc, hsquare]
    (eqToIso (congrArg fiber ha)).conjAut
        (fundamentalGroupHom i (x ≫ p) (fundamentalGroupHom p x z)) =
      fundamentalGroupHom q (x ≫ j) (fundamentalGroupHom j x z) := by
  intro ha
  let y := (x ≫ j) ≫ q
  have h₁ := DFunLike.congr_fun
    (pointedFundamentalGroupHom_comp p i x (x ≫ p) y rfl ha) z
  have h₂ := DFunLike.congr_fun
    (pointedFundamentalGroupHom_comp j q x (x ≫ j) y rfl rfl) z
  have hmap (m n : U ⟶ Y) (h : m = n) (hm : x ≫ m = y) (hn : x ≫ n = y) :
      pointedFundamentalGroupHom m x y hm = pointedFundamentalGroupHom n x y hn := by
    subst n
    rfl
  have hc := DFunLike.congr_fun (hmap (p ≫ i) (j ≫ q) hsquare.symm
    (by rw [← Category.assoc, ha]) (Category.assoc x j q).symm) z
  let b := fundamentalGroupHom p x z
  have hl : (eqToIso (congrArg fiber ha)).conjAut (fundamentalGroupHom i (x ≫ p) b) =
      pointedFundamentalGroupHom i (x ≫ p) y ha b :=
    (eqToIso_fiber_conjAut ha _).trans (pointedFundamentalGroupHom_apply i (x ≫ p) y ha b).symm
  exact hl.trans (h₁.trans (hc.trans h₂.symm))

variable [IsSepClosed Ω]

private theorem arithmeticFundamentalGroupHom_conjAut_eqToIso
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) {x y : Spec (.of Ω) ⟶ Y}
    (h : x = y) (a : Aut (fiber x)) :
    arithmeticFundamentalGroupHom k κ g y ((eqToIso (congrArg fiber h)).conjAut a) =
      arithmeticFundamentalGroupHom k κ g x a := by
  subst y
  exact congrArg (arithmeticFundamentalGroupHom k κ g x)
    (eqToIso_fiber_conjAut (rfl : x = x) a)

/-- The actual scheme isomorphism induces marked arithmetic and geometric
isomorphisms agreeing on the original geometric subgroup. The chosen
geometric comparison and the resulting arithmetic comparison are retained. -/
theorem exists_schemeIso_marked_geometric_comparison
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (I : X ≅ Y) (hi : I.hom ≫ g = f)
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)]
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) g)]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)
    (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) g) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let p := Limits.pullback.snd a f
    let q := Limits.pullback.snd a g
    let J := coefficientBaseChangeSchemeIso a f g I hi
    x ≫ Limits.pullback.fst a f = y ≫ Limits.pullback.fst a g →
      ∀ t : fiber (x ≫ J.hom) ≅ fiber y,
        ∃ e : OverQuotientEquiv
            (arithmeticFundamentalGroupHom k κ f (x ≫ p)).toMonoidHom
            (arithmeticFundamentalGroupHom k κ g (y ≫ q)).toMonoidHom,
          (∃ u : fiber ((x ≫ p) ≫ I.hom) ≅ fiber (y ≫ q), ∀ b,
            e.val b = continuousConjAut u (fundamentalGroupHom I.hom (x ≫ p) b)) ∧
          ∀ z : Aut (fiber x), e.val (fundamentalGroupHom p x z) =
            fundamentalGroupHom q y (continuousConjAut t (fundamentalGroupHom J.hom x z)) := by
  intro a p q J hx t
  let x' := x ≫ J.hom
  have hsquare : J.hom ≫ q = p ≫ I.hom := coefficientBaseChangeSchemeIso_snd a f g I hi
  have ha : (x ≫ p) ≫ I.hom = x' ≫ q := by
    simp only [x', Category.assoc, hsquare]
  have hcoeff : x' ≫ Limits.pullback.fst a g = y ≫ Limits.pullback.fst a g := by
    change (x ≫ J.hom) ≫ Limits.pullback.fst a g = _
    rw [Category.assoc, coefficientBaseChangeSchemeIso_fst a f g I hi]
    exact hx
  let M := fiberIsoPushAlong q x' y t
  let u := eqToIso (congrArg fiber ha) ≪≫ M
  let e := FullOuterEquiv.schemeIsoGroupEquiv (x ≫ p) (y ≫ q) I
    (pullbackFiberIso I.hom (x ≫ p) ≪≫ u)
  have he (b : Aut (fiber (x ≫ p))) :
      e b = continuousConjAut u (fundamentalGroupHom I.hom (x ≫ p) b) := by
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have hmark (b : Aut (fiber (x ≫ p))) :
      arithmeticFundamentalGroupHom k κ g (y ≫ q) (e b) =
        arithmeticFundamentalGroupHom k κ f (x ≫ p) b := by
    rw [he]
    let d := fundamentalGroupHom I.hom (x ≫ p) b
    change arithmeticFundamentalGroupHom k κ g (y ≫ q)
      (u.conjAut d) = _
    rw [Iso.trans_conjAut]
    change arithmeticFundamentalGroupHom k κ g (y ≫ q)
      (continuousConjAut M ((eqToIso (congrArg fiber ha)).conjAut d)) = _
    exact (fiberIsoPushAlong_coefficientProjection_over_base k κ g x' y t hcoeff
      ((eqToIso (congrArg fiber ha)).conjAut d)).trans
      ((arithmeticFundamentalGroupHom_conjAut_eqToIso k κ g ha d).trans
        (by
          change arithmeticFundamentalGroupHom k κ g ((x ≫ p) ≫ I.hom)
              (fundamentalGroupHom I.hom (x ≫ p) b) = _
          rw [arithmeticFundamentalGroupHom_comp, hi]))
  refine ⟨⟨e, hmark⟩, ⟨u, he⟩, ?_⟩
  intro z
  rw [he]
  change u.conjAut (fundamentalGroupHom I.hom (x ≫ p)
    (fundamentalGroupHom p x z)) = _
  rw [Iso.trans_conjAut]
  have hstep := conjugation_fundamentalGroupHom_commuting_square p q J.hom I.hom hsquare x z
  rw [hstep]
  exact fundamentalGroupHom_conjAut q x' y t (fundamentalGroupHom J.hom x z)

end Marked

end AnabelianGeometry.ArithmeticIsomorphisms
