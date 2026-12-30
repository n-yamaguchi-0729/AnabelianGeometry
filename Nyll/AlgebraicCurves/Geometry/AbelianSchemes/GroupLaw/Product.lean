/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TransferInstance
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action

/-! # Products by transport of the groups of test points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GoodReductionJacobian

section

variable {R : Type u} [CommRing R] {B C : Scheme.{u}}
  (g : B ⟶ Spec (.of R)) (h : C ⟶ Spec (.of R))

/-- Structure morphism of the fibre product. -/
abbrev prodStr := pullback.fst g h ≫ g

theorem pullback_snd_comp_eq_prodStr : pullback.snd g h ≫ h = prodStr g h :=
  (pullback.condition (f := g) (g := h)).symm

variable {g h}

/-- First projection over the base. -/
def prodFst : SchemeHomOver (prodStr g h) g :=
  SchemeHomOver.castBase (pullback_snd_comp_eq_prodStr g h) (RelativeGroupLaw.projections g h).1

/-- Second projection over the base. -/
def prodSnd : SchemeHomOver (prodStr g h) h :=
  SchemeHomOver.castBase (pullback_snd_comp_eq_prodStr g h) (RelativeGroupLaw.projections g h).2

@[simp] theorem prodFst_coe : (prodFst (g := g) (h := h)).val = pullback.fst g h := rfl
@[simp] theorem prodSnd_coe : (prodSnd (g := g) (h := h)).val = pullback.snd g h := rfl

section

variable {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}

/-- Express the universal property in relative points. -/
def prodPointEquiv (t : T ⟶ Spec (.of R)) :
    SchemeHomOver t (prodStr g h) ≃ SchemeHomOver t g × SchemeHomOver t h where
  toFun z := (NeronModelInfra.schemeHomOverComp z prodFst,
    NeronModelInfra.schemeHomOverComp z prodSnd)
  invFun p := ⟨pullback.lift p.1.val p.2.val (p.1.property.trans p.2.property.symm), by
    rw [prodStr, pullback.lift_fst_assoc, p.1.property]⟩
  left_inv z := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  right_inv p := Prod.ext (Subtype.ext (pullback.lift_fst _ _ _))
    (Subtype.ext (pullback.lift_snd _ _ _))

/-- First component of a point of the product. -/
def prodFstPt (z : SchemeHomOver t (prodStr g h)) := (prodPointEquiv t z).1
/-- Second component of a point of the product. -/
def prodSndPt (z : SchemeHomOver t (prodStr g h)) := (prodPointEquiv t z).2
/-- Pair two points over a common test scheme. -/
def prodPairPt (x : SchemeHomOver t g) (y : SchemeHomOver t h) := (prodPointEquiv t).symm (x, y)

@[simp] theorem prodFstPt_coe (z : SchemeHomOver t (prodStr g h)) :
    (prodFstPt z).val = z.val ≫ pullback.fst g h := rfl

@[simp] theorem prodSndPt_coe (z : SchemeHomOver t (prodStr g h)) :
    (prodSndPt z).val = z.val ≫ pullback.snd g h := rfl

@[simp] theorem prodPairPt_coe (x : SchemeHomOver t g) (y : SchemeHomOver t h) :
    (prodPairPt x y).val = pullback.lift x.val y.val (x.property.trans y.property.symm) := rfl

@[simp] theorem prodFstPt_prodPairPt (x : SchemeHomOver t g) (y : SchemeHomOver t h) :
    prodFstPt (prodPairPt x y) = x :=
  congrArg Prod.fst ((prodPointEquiv t).apply_symm_apply (x, y))

@[simp] theorem prodSndPt_prodPairPt (x : SchemeHomOver t g) (y : SchemeHomOver t h) :
    prodSndPt (prodPairPt x y) = y :=
  congrArg Prod.snd ((prodPointEquiv t).apply_symm_apply (x, y))

theorem prodPt_ext {z w : SchemeHomOver t (prodStr g h)} (h1 : prodFstPt z = prodFstPt w)
    (h2 : prodSndPt z = prodSndPt w) : z = w :=
  (prodPointEquiv t).injective (Prod.ext h1 h2)

@[simp] theorem prodPairPt_prodFstPt_prodSndPt (z : SchemeHomOver t (prodStr g h)) :
    prodPairPt (prodFstPt z) (prodSndPt z) = z :=
  (prodPointEquiv t).symm_apply_apply z

theorem prodFstPt_schemeHomOverComp {S : Scheme.{u}} {s : S ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver s t) (z : SchemeHomOver t (prodStr g h)) :
    prodFstPt (NeronModelInfra.schemeHomOverComp x z) = NeronModelInfra.schemeHomOverComp x
      (prodFstPt z) :=
  schemeHomOverComp_assoc x z prodFst

theorem prodFstPt_natural {T' : Scheme.{u}} {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (z : SchemeHomOver t (prodStr g h)) :
    prodFstPt (schemeHomOverComp ψ hψ z) = schemeHomOverComp ψ hψ (prodFstPt z) :=
  prodFstPt_schemeHomOverComp ⟨ψ, hψ⟩ z

theorem prodSndPt_schemeHomOverComp {S : Scheme.{u}} {s : S ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver s t) (z : SchemeHomOver t (prodStr g h)) :
    prodSndPt (NeronModelInfra.schemeHomOverComp x z) = NeronModelInfra.schemeHomOverComp x
      (prodSndPt z) :=
  schemeHomOverComp_assoc x z prodSnd

theorem prodSndPt_natural {T' : Scheme.{u}} {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (z : SchemeHomOver t (prodStr g h)) :
    prodSndPt (schemeHomOverComp ψ hψ z) = schemeHomOverComp ψ hψ (prodSndPt z) :=
  prodSndPt_schemeHomOverComp ⟨ψ, hψ⟩ z

theorem schemeHomOverComp_prodPairPt {S : Scheme.{u}} {s : S ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver s t) (y : SchemeHomOver t g) (z : SchemeHomOver t h) :
    NeronModelInfra.schemeHomOverComp x (prodPairPt y z) =
      prodPairPt (NeronModelInfra.schemeHomOverComp x y)
        (NeronModelInfra.schemeHomOverComp x z) := by
  apply Subtype.ext
  apply pullback.hom_ext <;>
    simp only [NeronModelInfra.schemeHomOverComp_coe, prodPairPt_coe, Category.assoc,
      pullback.lift_fst, pullback.lift_snd]

theorem prodPairPt_natural {T' : Scheme.{u}} {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver t g) (y : SchemeHomOver t h) :
    schemeHomOverComp ψ hψ (prodPairPt x y) =
      prodPairPt (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) :=
  schemeHomOverComp_prodPairPt ⟨ψ, hψ⟩ x y

end

namespace RelativeGroupLaw

variable (GB : RelativeGroupLaw R g) (GC : RelativeGroupLaw R h)

/-- Take products in groups first, then transport to the represented functor. -/
def prod : RelativeGroupLaw R (prodStr g h) :=
  ofPointGroups (fun _ t =>
    let _ := GB.pointGroup t
    let _ := GC.pointGroup t
    (prodPointEquiv (g := g) (h := h) t).group) (by
      intro T T' t t' ψ hψ x y
      change schemeHomOverComp ψ hψ (prodPairPt
        (GB.mul t (prodFstPt x) (prodFstPt y)) (GC.mul t (prodSndPt x) (prodSndPt y))) =
        prodPairPt (GB.mul t' (prodFstPt (schemeHomOverComp ψ hψ x))
          (prodFstPt (schemeHomOverComp ψ hψ y)))
          (GC.mul t' (prodSndPt (schemeHomOverComp ψ hψ x))
            (prodSndPt (schemeHomOverComp ψ hψ y)))
      simp only [prodPairPt_natural, prodFstPt_natural, prodSndPt_natural,
        GB.mul_natural, GC.mul_natural])

variable {T : Scheme.{u}} (t : T ⟶ Spec (.of R))

@[simp] theorem prod_mul (z w : SchemeHomOver t (prodStr g h)) :
    (GB.prod GC).mul t z w =
      prodPairPt (GB.mul t (prodFstPt z) (prodFstPt w)) (GC.mul t (prodSndPt z) (prodSndPt w)) :=
        rfl

@[simp] theorem prod_one : (GB.prod GC).one t = prodPairPt (GB.one t) (GC.one t) := rfl

@[simp] theorem prod_inv (z : SchemeHomOver t (prodStr g h)) :
    (GB.prod GC).inv t z = prodPairPt (GB.inv t (prodFstPt z)) (GC.inv t (prodSndPt z)) := rfl

theorem prodFstPt_mul (z w : SchemeHomOver t (prodStr g h)) :
    prodFstPt ((GB.prod GC).mul t z w) = GB.mul t (prodFstPt z) (prodFstPt w) := by rw [prod_mul,
      prodFstPt_prodPairPt]

theorem prodSndPt_mul (z w : SchemeHomOver t (prodStr g h)) :
    prodSndPt ((GB.prod GC).mul t z w) = GC.mul t (prodSndPt z) (prodSndPt w) := by rw [prod_mul,
      prodSndPt_prodPairPt]

theorem prodPairPt_mul_prodPairPt (x x' : SchemeHomOver t g) (y y' : SchemeHomOver t h) :
    (GB.prod GC).mul t (prodPairPt x y) (prodPairPt x' y') = prodPairPt (GB.mul t x x') (GC.mul t y
      y') := by
  apply prodPt_ext
  · simp only [prodFstPt_mul, prodFstPt_prodPairPt]
  · simp only [prodSndPt_mul, prodSndPt_prodPairPt]

theorem IsCommutative.prod {GB : RelativeGroupLaw R g} {GC : RelativeGroupLaw R h} (hB :
  GB.IsCommutative)
    (hC : GC.IsCommutative) : (GB.prod GC).IsCommutative := by
  intro T t u v
  apply prodPt_ext
  · rw [prodFstPt_mul, prodFstPt_mul]
    exact hB t _ _
  · rw [prodSndPt_mul, prodSndPt_mul]
    exact hC t _ _

end RelativeGroupLaw

variable (GB : RelativeGroupLaw R g) (GC : RelativeGroupLaw R h)

/-- Include the first factor using the identity of the second. -/
def prodInl : SchemeHomOver g (prodStr g h) :=
  (prodPointEquiv g).symm (schemeHomOverId g, GC.one g)

/-- Include the second factor using the identity of the first. -/
def prodInr : SchemeHomOver h (prodStr g h) :=
  (prodPointEquiv h).symm (GB.one h, schemeHomOverId h)

variable {T : Scheme.{u}} (t : T ⟶ Spec (.of R))

theorem schemeHomOverComp_prodFst (z : SchemeHomOver t (prodStr g h)) :
    NeronModelInfra.schemeHomOverComp z (prodFst (g := g) (h := h)) = prodFstPt z := rfl

theorem schemeHomOverComp_prodSnd (z : SchemeHomOver t (prodStr g h)) :
    NeronModelInfra.schemeHomOverComp z (prodSnd (g := g) (h := h)) = prodSndPt z := rfl

theorem schemeHomOverComp_prodInl (x : SchemeHomOver t g) :
    NeronModelInfra.schemeHomOverComp x (prodInl GC) = prodPairPt x (GC.one t) :=
  (schemeHomOverComp_prodPairPt x (schemeHomOverId g) (GC.one g)).trans
    (congrArg₂ prodPairPt (schemeHomOverComp_id_right x) (GC.one_natural g t x.val x.property))

theorem schemeHomOverComp_prodInr (y : SchemeHomOver t h) :
    NeronModelInfra.schemeHomOverComp y (prodInr GB) = prodPairPt (GB.one t) y :=
  (schemeHomOverComp_prodPairPt y (GB.one h) (schemeHomOverId h)).trans
    (congrArg₂ prodPairPt (GB.one_natural h t y.val y.property) (schemeHomOverComp_id_right y))

theorem prodFst_hom (x y : SchemeHomOver t (prodStr g h)) :
    NeronModelInfra.schemeHomOverComp ((GB.prod GC).mul t x y) (prodFst (g := g) (h := h)) =
      GB.mul t (NeronModelInfra.schemeHomOverComp x prodFst) (NeronModelInfra.schemeHomOverComp y
        prodFst) :=
  RelativeGroupLaw.prodFstPt_mul GB GC t x y

theorem prodSnd_hom (x y : SchemeHomOver t (prodStr g h)) :
    NeronModelInfra.schemeHomOverComp ((GB.prod GC).mul t x y) (prodSnd (g := g) (h := h)) =
      GC.mul t (NeronModelInfra.schemeHomOverComp x prodSnd) (NeronModelInfra.schemeHomOverComp y
        prodSnd) :=
  RelativeGroupLaw.prodSndPt_mul GB GC t x y

theorem prodInl_hom (x y : SchemeHomOver t g) :
    NeronModelInfra.schemeHomOverComp (GB.mul t x y) (prodInl GC) =
      (GB.prod GC).mul t (NeronModelInfra.schemeHomOverComp x (prodInl GC))
        (NeronModelInfra.schemeHomOverComp y (prodInl GC)) := by
  simp only [schemeHomOverComp_prodInl, RelativeGroupLaw.prodPairPt_mul_prodPairPt,
    GC.mul_one]

theorem prodInr_hom (x y : SchemeHomOver t h) :
    NeronModelInfra.schemeHomOverComp (GC.mul t x y) (prodInr GB) =
      (GB.prod GC).mul t (NeronModelInfra.schemeHomOverComp x (prodInr GB))
        (NeronModelInfra.schemeHomOverComp y (prodInr GB)) := by
  simp only [schemeHomOverComp_prodInr, RelativeGroupLaw.prodPairPt_mul_prodPairPt,
    GB.mul_one]

theorem prodPairPt_hom {X : Scheme.{u}} {e : X ⟶ Spec (CommRingCat.of R)} (GX : RelativeGroupLaw R
  e)
    (u : SchemeHomOver e g) (v : SchemeHomOver e h)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t e),
      NeronModelInfra.schemeHomOverComp (GX.mul t x y) u =
        GB.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u))
    (hv : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t e),
      NeronModelInfra.schemeHomOverComp (GX.mul t x y) v =
        GC.mul t (NeronModelInfra.schemeHomOverComp x v) (NeronModelInfra.schemeHomOverComp y v))
    (x y : SchemeHomOver t e) :
    NeronModelInfra.schemeHomOverComp (GX.mul t x y) (prodPairPt u v) =
      (GB.prod GC).mul t (NeronModelInfra.schemeHomOverComp x (prodPairPt u v))
        (NeronModelInfra.schemeHomOverComp y (prodPairPt u v)) := by
  simp only [schemeHomOverComp_prodPairPt, hu, hv, RelativeGroupLaw.prodPairPt_mul_prodPairPt]

theorem prodPt_eq_mul_prodInl_prodInr (z : SchemeHomOver t (prodStr g h)) :
    z = (GB.prod GC).mul t (NeronModelInfra.schemeHomOverComp (prodFstPt z) (prodInl GC))
      (NeronModelInfra.schemeHomOverComp (prodSndPt z) (prodInr GB)) := by
  apply prodPt_ext
  · simp only [RelativeGroupLaw.prodFstPt_mul, schemeHomOverComp_prodInl, schemeHomOverComp_prodInr,
      prodFstPt_prodPairPt, GB.mul_one]
  · simp only [RelativeGroupLaw.prodSndPt_mul, schemeHomOverComp_prodInl, schemeHomOverComp_prodInr,
      prodSndPt_prodPairPt, GC.one_mul]

@[simp] theorem prodInl_comp_prodFst :
    NeronModelInfra.schemeHomOverComp (prodInl GC) prodFst = schemeHomOverId g :=
  prodFstPt_prodPairPt (schemeHomOverId g) (GC.one g)

@[simp] theorem prodInl_comp_prodSnd :
    NeronModelInfra.schemeHomOverComp (prodInl GC) prodSnd = GC.one g :=
  prodSndPt_prodPairPt (schemeHomOverId g) (GC.one g)

@[simp] theorem prodInr_comp_prodFst :
    NeronModelInfra.schemeHomOverComp (prodInr GB) prodFst = GB.one h :=
  prodFstPt_prodPairPt (GB.one h) (schemeHomOverId h)

@[simp] theorem prodInr_comp_prodSnd :
    NeronModelInfra.schemeHomOverComp (prodInr (g := g) GB) prodSnd = schemeHomOverId h :=
  prodSndPt_prodPairPt (GB.one h) (schemeHomOverId h)

theorem prod_mul_prodFst_prodInl_prodSnd_prodInr :
    (GB.prod GC).mul (prodStr g h) (NeronModelInfra.schemeHomOverComp prodFst (prodInl GC))
      (NeronModelInfra.schemeHomOverComp prodSnd (prodInr GB)) = schemeHomOverId (prodStr g h) := by
  have split := (prodPt_eq_mul_prodInl_prodInr GB GC _ (schemeHomOverId (prodStr g h))).symm
  rw [← schemeHomOverComp_prodFst, ← schemeHomOverComp_prodSnd,
    schemeHomOverComp_id_left, schemeHomOverComp_id_left] at split
  exact split

theorem eq_one_of_prodInl_comp_of_prodInr_comp (β : SchemeHomOver (prodStr g h) (prodStr g h))
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (prodStr g
      h)),
      NeronModelInfra.schemeHomOverComp ((GB.prod GC).mul t x y) β =
        (GB.prod GC).mul t (NeronModelInfra.schemeHomOverComp x β)
          (NeronModelInfra.schemeHomOverComp y β))
    (h1 : NeronModelInfra.schemeHomOverComp (prodInl GC) β = (GB.prod GC).one g)
    (h2 : NeronModelInfra.schemeHomOverComp (prodInr GB) β = (GB.prod GC).one h) :
    β = (GB.prod GC).one (prodStr g h) := by
  have null {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} {B : Scheme.{u}}
      {b : B ⟶ Spec (.of R)} (x : SchemeHomOver t b) :
      NeronModelInfra.schemeHomOverComp x ((GB.prod GC).one b) = (GB.prod GC).one t :=
    (GB.prod GC).one_natural b t x.val x.property
  have eq := hβ (prodStr g h)
    (NeronModelInfra.schemeHomOverComp prodFst (prodInl GC))
    (NeronModelInfra.schemeHomOverComp prodSnd (prodInr GB))
  rw [prod_mul_prodFst_prodInl_prodSnd_prodInr, schemeHomOverComp_id_left] at eq
  exact eq.trans (by simp only [schemeHomOverComp_assoc, h1, h2, null, (GB.prod GC).one_mul])

theorem eq_one_of_prod_entries_eq_one (β : SchemeHomOver (prodStr g h) (prodStr g h))
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (prodStr g
      h)),
      NeronModelInfra.schemeHomOverComp ((GB.prod GC).mul t x y) β =
        (GB.prod GC).mul t (NeronModelInfra.schemeHomOverComp x β)
          (NeronModelInfra.schemeHomOverComp y β))
    (h11 : NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (prodInl GC) β)
      prodFst = GB.one g)
    (h12 : NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (prodInl GC) β)
      prodSnd = GC.one g)
    (h21 : NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (prodInr GB) β)
      prodFst = GB.one h)
    (h22 : NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (prodInr GB) β)
      prodSnd = GC.one h) :
    β = (GB.prod GC).one (prodStr g h) := by
  have zero {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} {z : SchemeHomOver t (prodStr g h)}
      (a : prodFstPt z = GB.one t) (b : prodSndPt z = GC.one t) :
      z = (GB.prod GC).one t :=
    (prodPairPt_prodFstPt_prodSndPt z).symm.trans (congrArg₂ prodPairPt a b)
  exact eq_one_of_prodInl_comp_of_prodInr_comp GB GC β hβ (zero h11 h12) (zero h21 h22)

end

theorem schemeHomOver_eq_of_epi_comp {R : Type u} [CommRing R] {X A A' : Scheme.{u}}
    {e : X ⟶ Spec (CommRingCat.of R)} {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec
      (CommRingCat.of R)}
    (σ : SchemeHomOver e f) [Epi σ.val] (β γ : SchemeHomOver f f')
    (hσ : NeronModelInfra.schemeHomOverComp σ β = NeronModelInfra.schemeHomOverComp σ γ) : β = γ :=
  Subtype.ext ((cancel_epi σ.val).mp (congrArg Subtype.val hσ))

end GoodReductionJacobian

end
