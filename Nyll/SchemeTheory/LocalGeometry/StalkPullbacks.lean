/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Nyll.SchemeTheory.RingTheory.Differentials.Basic
public import Nyll.SchemeTheory.LocalGeometry.StalkPullbackLocalization
public import StacksFrontier.AlgebraicGeometry.Pullback.StalkTensorTwoSided

/-!
# Stalks and cotangent modules of fibre products

Tensor-product localizations identify the stalk of a fibre product. The general maximal-ideal
formula at a pair of sections supplies both affine and unrestricted inclusion corollaries.
The differential comparison identifies the corresponding localized Kähler differentials.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

private lemma projectedAlgebra {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (x : X) [alg : Algebra R (X.presheaf.stalk x)]
    (h : X.fromSpecStalk x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk x)))) :
    alg = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial).hom.toAlgebra :=
  Algebra.algebra_ext _ _ fun r =>
    ConcreteCategory.congr_hom (Spec.map_injective
      (h.symm.trans (specMap_stalkStructureMap f x).symm)) r

/-- The Stacks localization description with the specified base algebra structures. -/
lemma projectedLocalization
    {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : Z ⟶ Spec (CommRingCat.of R))
    (p : ↥(pullback z f))
    [az : Algebra R (Z.presheaf.stalk ((pullback.fst z f).base p))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z f).base p) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z f).base p)))))
    [ax : Algebra R (X.presheaf.stalk ((pullback.snd z f).base p))]
    (halgX : X.fromSpecStalk ((pullback.snd z f).base p) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base p))))) :
    ∃ ψ : Z.presheaf.stalk (pullback.fst z f p) ⊗[R] X.presheaf.stalk (pullback.snd z f p)
          →+* (pullback z f).presheaf.stalk p,
      ψ.comp Algebra.TensorProduct.includeLeftRingHom = ((pullback.fst z f).stalkMap p).hom ∧
      ψ.comp Algebra.TensorProduct.includeRight.toRingHom = ((pullback.snd z f).stalkMap p).hom ∧
      let : Algebra (Z.presheaf.stalk (pullback.fst z f p) ⊗[R]
        X.presheaf.stalk (pullback.snd z f p)) ((pullback z f).presheaf.stalk p) := ψ.toAlgebra
      IsLocalization.AtPrime ((pullback z f).presheaf.stalk p)
        (Ideal.comap ψ (IsLocalRing.maximalIdeal ((pullback z f).presheaf.stalk p))) := by
  have hz := projectedAlgebra z _ halgZ
  have hx := projectedAlgebra f _ halgX
  subst az
  subst ax
  exact exists_isLocalization_atPrime_stalk_pullback_tensorProduct R z f p

theorem
    exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_stalk
    {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : Z ⟶ Spec (CommRingCat.of R))
    (p : ↥(pullback z f))
    [Algebra R (Z.presheaf.stalk ((pullback.fst z f).base p))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z f).base p) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z f).base p)))))
    [Algebra R (X.presheaf.stalk ((pullback.snd z f).base p))]
    (halgX : X.fromSpecStalk ((pullback.snd z f).base p) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base p))))) :
    ∃ (𝔔 : Ideal ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk
        ((pullback.snd z f).base p))))
      (_ : 𝔔.IsPrime)
      (e : (pullback z f).presheaf.stalk p ≃+* Localization.AtPrime 𝔔),
      (∀ s : Z.presheaf.stalk ((pullback.fst z f).base p),
        e (((pullback.fst z f).stalkMap p).hom s) =
          algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk
              ((pullback.snd z f).base p)))
            (Localization.AtPrime 𝔔) (s ⊗ₜ[R] (1 : X.presheaf.stalk ((pullback.snd z f).base p)))) ∧
      (∀ t : X.presheaf.stalk ((pullback.snd z f).base p),
        e (((pullback.snd z f).stalkMap p).hom t) =
          algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk
              ((pullback.snd z f).base p)))
            (Localization.AtPrime 𝔔) ((1 : Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗ₜ[R] t))
                := by
  obtain ⟨ψ, left, right, loc⟩ := projectedLocalization f z p halgZ halgX
  let T := Z.presheaf.stalk (pullback.fst z f p) ⊗[R] X.presheaf.stalk (pullback.snd z f p)
  let C := (pullback z f).presheaf.stalk p
  let : Algebra T C := ψ.toAlgebra
  let q := Ideal.comap ψ (IsLocalRing.maximalIdeal C)
  have : q.IsPrime := Ideal.comap_isPrime (IsLocalRing.maximalIdeal C) ψ
  have : IsLocalization.AtPrime C q := loc
  let e := IsLocalization.algEquiv q.primeCompl C (Localization.AtPrime q)
  have image (t : T) : e (ψ t) = algebraMap T (Localization.AtPrime q) t := e.commutes t
  refine ⟨q, inferInstance, e.toRingEquiv, fun a => ?_, fun b => ?_⟩
  · exact (congrArg e (DFunLike.congr_fun left a).symm).trans (image (a ⊗ₜ[R] 1))
  · exact (congrArg e (DFunLike.congr_fun right b).symm).trans (image (1 ⊗ₜ[R] b))

theorem bijective_kaehlerDifferential_map_comp_mapBaseChange_stalk_pullback
    {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : Z ⟶ Spec (CommRingCat.of R))
    (p : ↥(pullback z f))
    [Algebra R (Z.presheaf.stalk ((pullback.fst z f).base p))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z f).base p) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z f).base p)))))
    [Algebra R (X.presheaf.stalk ((pullback.snd z f).base p))]
    (halgX : X.fromSpecStalk ((pullback.snd z f).base p) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base p)))))
    [Algebra R ((pullback z f).presheaf.stalk p)] :
    let : Algebra (Z.presheaf.stalk ((pullback.fst z f).base p)) ((pullback z f).presheaf.stalk
        p) :=
      ((pullback.fst z f).stalkMap p).hom.toAlgebra
    let : Algebra (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk
        p) :=
      ((pullback.snd z f).stalkMap p).hom.toAlgebra
    ∀ [IsScalarTower R (Z.presheaf.stalk ((pullback.fst z f).base p)) ((pullback z
        f).presheaf.stalk p)]
      [IsScalarTower R (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z
          f).presheaf.stalk p)],
      Function.Bijective
        ((KaehlerDifferential.map R (Z.presheaf.stalk ((pullback.fst z f).base p))
              ((pullback z f).presheaf.stalk p) ((pullback z f).presheaf.stalk p)).restrictScalars
            ((pullback z f).presheaf.stalk p) ∘ₗ
          KaehlerDifferential.mapBaseChange R (X.presheaf.stalk ((pullback.snd z f).base p))
            ((pullback z f).presheaf.stalk p)) := by
  intro algA algB hTA hTB
  obtain ⟨ψ, left, right, loc⟩ := projectedLocalization f z p halgZ halgX
  let A := Z.presheaf.stalk (pullback.fst z f p)
  let B := X.presheaf.stalk (pullback.snd z f p)
  let C := (pullback z f).presheaf.stalk p
  let : Algebra (A ⊗[R] B) C := ψ.toAlgebra
  let q := Ideal.comap ψ (IsLocalRing.maximalIdeal C)
  have : q.IsPrime := Ideal.comap_isPrime (IsLocalRing.maximalIdeal C) ψ
  have : IsLocalization q.primeCompl C := loc
  have : IsScalarTower A (A ⊗[R] B) C := IsScalarTower.of_algebraMap_eq fun a => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact (DFunLike.congr_fun left a).symm
  have : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  exact KaehlerDifferential.bijective_map_comp_mapBaseChange_of_isLocalization_tensorProduct
    R A A B C ⊥ right q.primeCompl

open IsLocalRing

/-- The point retraction and the identity agree modulo the two projected ideals.
Check this on the factors and extend across the localization. -/
private lemma sectionIdeal {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C] [Algebra k A] [Algebra k B]
    (i : A →+* C) (j : B →+* C) [IsLocalHom i] [IsLocalHom j]
    (ε : C →+* k) [IsLocalHom ε] (hε : ∀ r : k, ε (i (algebraMap k A r)) = r)
    (ψ : A ⊗[k] B →+* C)
    (left : ψ.comp Algebra.TensorProduct.includeLeftRingHom = i)
    (right : ψ.comp Algebra.TensorProduct.includeRight.toRingHom = j)
    (loc : let : Algebra (A ⊗[k] B) C := ψ.toAlgebra
           IsLocalization.AtPrime C (Ideal.comap ψ (maximalIdeal C))) :
    maximalIdeal C = (maximalIdeal A).map i ⊔ (maximalIdeal B).map j := by
  apply le_antisymm
  · let I := (maximalIdeal A).map i ⊔ (maximalIdeal B).map j
    let π := Ideal.Quotient.mk I
    let c := i.comp (algebraMap k A)
    have hl (a : A) : ψ (a ⊗ₜ[k] 1) = i a := DFunLike.congr_fun left a
    have hr (b : B) : ψ (1 ⊗ₜ[k] b) = j b := DFunLike.congr_fun right b
    have hc (r : k) : c r = j (algebraMap k B r) := by
      change i (algebraMap k A r) = _
      rw [← hl, ← hr, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    let ρ := π.comp (c.comp ε)
    have factor {D : Type u} [CommRing D] [IsLocalRing D] [Algebra k D]
        (g : D →+* C) [IsLocalHom g] (hg : ∀ r : k, c r = g (algebraMap k D r))
        (incl : (maximalIdeal D).map g ≤ I) (a : D) : π (g a) = ρ (g a) := by
      change π (g a) = π (c (ε (g a)))
      rw [hg]
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      apply incl
      apply Ideal.mem_map_of_mem
      rw [← maximalIdeal_comap g, ← maximalIdeal_comap ε, maximalIdeal_eq_bot,
        Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_bot, map_sub, map_sub, ← hg]
      exact sub_eq_zero.mpr (hε _).symm
    let : Algebra (A ⊗[k] B) C := ψ.toAlgebra
    let q := Ideal.comap ψ (maximalIdeal C)
    have : q.IsPrime := Ideal.comap_isPrime (maximalIdeal C) ψ
    have : IsLocalization q.primeCompl C := loc
    have agree : π = ρ := by
      apply IsLocalization.ringHom_ext q.primeCompl
      refine RingHom.ext fun t => ?_
      change π (ψ t) = ρ (ψ t)
      induction t using TensorProduct.inductionOn
      · rename_i a b
        have h : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [h, map_mul, hl, hr, map_mul, map_mul, factor i (fun _ => rfl) le_sup_left,
          factor j hc le_sup_right]
      · rename_i a b ha hb
        rw [map_add, map_add, map_add, ha, hb]
    intro x hx
    rw [← maximalIdeal_comap ε, maximalIdeal_eq_bot, Ideal.mem_comap, Ideal.mem_bot] at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [agree]
    change π (c (ε x)) = 0
    rw [hx, map_zero, map_zero]
  · apply sup_le
    · rw [Ideal.map_le_iff_le_comap, maximalIdeal_comap]
    · rw [Ideal.map_le_iff_le_comap, maximalIdeal_comap]

theorem maximalIdeal_stalk_pullback_eq_map_stalkMap_fst_sup_map_stalkMap_snd_of_section
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    (x : Spec (CommRingCat.of k) ⟶ X) (hx : x ≫ fX = 𝟙 _)
    (y : Spec (CommRingCat.of k) ⟶ Y) (hy : y ≫ fY = 𝟙 _) :
    IsLocalRing.maximalIdeal ((Limits.pullback fX fY).presheaf.stalk
        (Limits.pullback.lift x y (hx.trans hy.symm) (IsLocalRing.closedPoint k))) =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk
          (Limits.pullback.fst fX fY (Limits.pullback.lift x y (hx.trans hy.symm)
            (IsLocalRing.closedPoint k))))).map
        ((Limits.pullback.fst fX fY).stalkMap
          (Limits.pullback.lift x y (hx.trans hy.symm) (IsLocalRing.closedPoint k))).hom ⊔
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk
          (Limits.pullback.snd fX fY (Limits.pullback.lift x y (hx.trans hy.symm)
            (IsLocalRing.closedPoint k))))).map
        ((Limits.pullback.snd fX fY).stalkMap
          (Limits.pullback.lift x y (hx.trans hy.symm) (IsLocalRing.closedPoint k))).hom := by
  let s := pullback.lift x y (hx.trans hy.symm)
  let w := s (closedPoint k)
  let l := pullback.fst fX fY
  let r := pullback.snd fX fY
  let : Algebra k (X.presheaf.stalk (l w)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ fX.appTop ≫ X.presheaf.germ ⊤ (l w) trivial).hom.toAlgebra
  let : Algebra k (Y.presheaf.stalk (r w)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ fY.appTop ≫ Y.presheaf.germ ⊤ (r w) trivial).hom.toAlgebra
  obtain ⟨ψ, left, right, loc⟩ :=
    exists_isLocalization_atPrime_stalk_pullback_tensorProduct k fX fY w
  refine sectionIdeal (l.stalkMap w).hom (r.stalkMap w).hom (Scheme.stalkClosedPointTo s).hom
    ?_ ψ left right loc
  have h : (s ≫ l) ≫ fX = 𝟙 _ := by rw [show s ≫ l = x from pullback.lift_fst _ _ _, hx]
  have hg : X.presheaf.germ ⊤ ((s ≫ l) (closedPoint k)) trivial ≫
      Scheme.stalkClosedPointTo (s ≫ l) = (s ≫ l).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom :=
    Scheme.germ_stalkClosedPointTo (s ≫ l) ⊤ trivial
  have he : (Scheme.ΓSpecIso (.of k)).inv ≫ fX.appTop ≫
      X.presheaf.germ ⊤ ((s ≫ l) (closedPoint k)) trivial ≫
      (l.stalkMap w ≫ Scheme.stalkClosedPointTo s) = 𝟙 _ := by
    change (Scheme.ΓSpecIso (.of k)).inv ≫ fX.appTop ≫
      X.presheaf.germ ⊤ ((s ≫ l) (closedPoint k)) trivial ≫
      (l.stalkMap (s (closedPoint k)) ≫ Scheme.stalkClosedPointTo s) = _
    erw [← Scheme.stalkClosedPointTo_comp s l]
    rw [hg, ← Category.assoc fX.appTop,
      ← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  exact fun a => ConcreteCategory.congr_hom he a

theorem maximalIdeal_stalk_pullback_le_of_sections
    {k : Type u} [Field k] {Y Z : Scheme.{u}} (pY : Y ⟶ Spec (.of k)) (pZ : Z ⟶ Spec (.of k))
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ pY = 𝟙 _) (z : Spec (.of k) ⟶ Z) (hz : z ≫ pZ = 𝟙 _)
    (w : ↑(pullback pY pZ)) (hw : w = (pullback.lift y z (hy.trans hz.symm)) (closedPoint k)) :
    maximalIdeal ((pullback pY pZ).presheaf.stalk w) ≤
      (maximalIdeal _).map ((pullback.fst pY pZ).stalkMap w).hom ⊔
        (maximalIdeal _).map ((pullback.snd pY pZ).stalkMap w).hom := by
  cases hw
  exact le_of_eq (maximalIdeal_stalk_pullback_eq_map_stalkMap_fst_sup_map_stalkMap_snd_of_section
    pY pZ y hy z hz)

theorem maximalIdeal_stalk_pullback_le_of_sections_of_isAffine
    {k : Type u} [Field k] {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
    (pY : Y ⟶ Spec (.of k)) (pZ : Z ⟶ Spec (.of k))
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ pY = 𝟙 _) (z : Spec (.of k) ⟶ Z) (hz : z ≫ pZ = 𝟙 _)
    (w : ↑(pullback pY pZ)) (hw : w = (pullback.lift y z (hy.trans hz.symm)) (closedPoint k)) :
    maximalIdeal ((pullback pY pZ).presheaf.stalk w) ≤
      (maximalIdeal _).map ((pullback.fst pY pZ).stalkMap w).hom ⊔
        (maximalIdeal _).map ((pullback.snd pY pZ).stalkMap w).hom := by
  exact maximalIdeal_stalk_pullback_le_of_sections pY pZ y hy z hz w hw

end AlgebraicGeometry
