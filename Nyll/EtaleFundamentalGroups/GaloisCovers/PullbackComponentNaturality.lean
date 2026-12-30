/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroupComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProsolvableCriterion
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.ProCGroups.Profinite.OpenSubgroups
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Fundamental-group squares from pointed pullback components

A connected Galois component containing the chosen point of a pulled-back
Galois cover realizes the restriction of the original fundamental-group map.
The unavoidable comparison between two factorizations is an inner
automorphism.  Normality of the target stabilizer absorbs this conjugation and
produces a strictly commuting square of topological groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

private noncomputable def subgroupContinuousMulEquivOfEq
    {G : Type u} [TopologicalSpace G] [Group G]
    {H K : Subgroup G} (h : H = K) : H ≃ₜ* K := by
  subst K
  exact ContinuousMulEquiv.refl H

private theorem subgroupContinuousMulEquivOfEq_coe
    {G : Type u} [TopologicalSpace G] [Group G]
    {H K : Subgroup G} (h : H = K) (x : H) :
    ((subgroupContinuousMulEquivOfEq h x : K) : G) = x := by
  subst K
  rfl

private theorem restrictPreimage_coe
    {G Q : Type u}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace Q] [Group Q] [IsTopologicalGroup Q]
    (f : G →ₜ* Q) (H : Subgroup Q)
    (x : H.comap f.toMonoidHom) :
    ((ProCGroups.ContinuousMonoidHom.restrictPreimage f H x : H) : Q) = f x :=
  rfl

variable {Omega : Type u} [Field Omega]

private theorem fundamentalGroupHom_transport_source
    {S T : Scheme.{u}} (f : S ⟶ T)
    {xi xi' : Spec (.of Omega) ⟶ S} (hxi : xi = xi')
    (a : π₁ᵉᵗ(xi)) :
    (congrArg (fun q ↦ q ≫ f) hxi) ▸ fundamentalGroupHom f xi a =
      fundamentalGroupHom f xi' (hxi ▸ a) := by
  subst xi'
  rfl

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
variable [IsSepClosed Omega]

/-- Actual pointed component data of a pulled-back Galois cover produces a
strictly commuting square between its fundamental groups and the preimage of
the target point stabilizer. -/
theorem exists_fundamentalGroup_square_of_galoisPullbackComponent
    (f : X ⟶ Y) (xi : Spec (.of Omega) ⟶ X)
    (A : FiniteEtale Y) (hA : IsGalois A)
    (x : (fiber (xi ≫ f)).obj A)
    (Z : FiniteEtale X) (i : Z ⟶ (pullback f).obj A)
    (z : (fiber xi).obj Z)
    (hiz : (fiber xi).map i z =
      transportedPointOfCompIso (pullback f) (pullbackFiberIso f xi) A x)
    (hi : Mono i) :
    let xiZ := (fiberObjEquivHom xi Z z).left
    let g := i.left ≫ Limits.pullback.fst A.hom f
    ∃ (eSource : π₁ᵉᵗ(xiZ) ≃ₜ*
        (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
          (fundamentalGroupHom f xi).toMonoidHom)
      (eTarget : π₁ᵉᵗ(xiZ ≫ g) ≃ₜ*
        MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x),
      ∀ a,
        eTarget (fundamentalGroupHom g xiZ a) =
          ProCGroups.ContinuousMonoidHom.restrictPreimage
            (fundamentalGroupHom f xi)
            (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x) (eSource a) := by
  dsimp only
  let : Mono i := hi
  let : IsGalois A := hA
  let y : (fiber xi).obj ((pullback f).obj A) :=
    transportedPointOfCompIso (pullback f) (pullbackFiberIso f xi) A x
  let xiZ : Spec (.of Omega) ⟶ Z.left := (fiberObjEquivHom xi Z z).left
  let g : Z.left ⟶ A.left := i.left ≫ Limits.pullback.fst A.hom f
  have hxiZ : xiZ ≫ Z.hom = xi := (fiberObjEquivHom xi Z z).w
  have hstab_component := stabilizer_eq_of_mono xi i z y hiz
  have hstab :
      MulAction.stabilizer π₁ᵉᵗ(xi) z =
        (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
          (fundamentalGroupHom f xi).toMonoidHom := by
    exact hstab_component.trans
      (stabilizer_transportedPointOfCompIso (pullback f) (pullbackFiberIso f xi) A x)
  have hliftZ :
      (fiberObjEquivHom xi Z).symm (Over.homMk xiZ hxiZ) = z := by
    apply (fiberObjEquivHom xi Z).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rfl
  have htransportZ :
      (hxiZ ▸ MulAction.stabilizer π₁ᵉᵗ(xiZ ≫ Z.hom)
        (liftedFiberPointOverComposite Z xiZ)) =
          MulAction.stabilizer π₁ᵉᵗ(xi)
            ((fiberObjEquivHom xi Z).symm (Over.homMk xiZ hxiZ)) :=
    transported_stabilizer_liftedFiberPointOverComposite Z xiZ hxiZ
  have hSourceSub :
      (hxiZ ▸ MulAction.stabilizer π₁ᵉᵗ(xiZ ≫ Z.hom)
        (liftedFiberPointOverComposite Z xiZ)) =
        (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
          (fundamentalGroupHom f xi).toMonoidHom := by
    exact htransportZ.trans ((congrArg
      (MulAction.stabilizer π₁ᵉᵗ(xi)) hliftZ).trans hstab)
  let eSource : π₁ᵉᵗ(xiZ) ≃ₜ*
      (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
        (fundamentalGroupHom f xi).toMonoidHom :=
    (fundamentalGroupEquivStabilizerOfLiftOfEq Z xiZ hxiZ).trans
      (subgroupContinuousMulEquivOfEq hSourceSub)
  have hsquare : g ≫ A.hom = Z.hom ≫ f :=
    (Category.assoc i.left (Limits.pullback.fst A.hom f) A.hom).trans
      ((congrArg (fun k : Limits.pullback A.hom f ⟶ Y => i.left ≫ k)
        (Limits.pullback.condition (f := A.hom) (g := f))).trans
        ((Category.assoc i.left (Limits.pullback.snd A.hom f) f).symm.trans
          (congrArg (fun k : Z.left ⟶ X => k ≫ f) i.w)))
  have hxiA : (xiZ ≫ g) ≫ A.hom = xi ≫ f := by
    rw [Category.assoc, hsquare, ← Category.assoc, hxiZ]
  have hzmap : xiZ ≫ i.left =
      (fiberObjEquivHom xi ((pullback f).obj A) ((fiber xi).map i z)).left := by
    exact congrArg (fun q ↦ q.left) (fiberObjEquivHom_naturality xi i z)
  have hytransport : (pullbackFiberIso f xi).hom.app A y = x := by
    exact FintypeCat.inv_hom_id_apply ((pullbackFiberIso f xi).app A) x
  have hyprojection :
      (fiberObjEquivHom xi ((pullback f).obj A) y).left ≫
          Limits.pullback.fst A.hom f =
        (fiberObjEquivHom (xi ≫ f) A x).left := by
    have h := pullbackFiberIso_hom_fiberObjEquivHom_left f xi A y
    rw [hytransport] at h
    exact h.symm
  have hxiApoint : xiZ ≫ g = (fiberObjEquivHom (xi ≫ f) A x).left := by
    rw [hiz] at hzmap
    exact (Category.assoc xiZ i.left (Limits.pullback.fst A.hom f)).symm.trans
      ((congrArg (· ≫ Limits.pullback.fst A.hom f) hzmap).trans hyprojection)
  have hliftA :
      (fiberObjEquivHom (xi ≫ f) A).symm
          (Over.homMk (xiZ ≫ g) hxiA) = x := by
    apply (fiberObjEquivHom (xi ≫ f) A).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    exact hxiApoint
  have htransportA :
      (hxiA ▸ MulAction.stabilizer π₁ᵉᵗ((xiZ ≫ g) ≫ A.hom)
        (liftedFiberPointOverComposite A (xiZ ≫ g))) =
          MulAction.stabilizer π₁ᵉᵗ(xi ≫ f)
            ((fiberObjEquivHom (xi ≫ f) A).symm
              (Over.homMk (xiZ ≫ g) hxiA)) :=
    transported_stabilizer_liftedFiberPointOverComposite A (xiZ ≫ g) hxiA
  have hTargetSub :
      (hxiA ▸ MulAction.stabilizer π₁ᵉᵗ((xiZ ≫ g) ≫ A.hom)
        (liftedFiberPointOverComposite A (xiZ ≫ g))) =
          MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x := by
    exact htransportA.trans (congrArg
      (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f)) hliftA)
  let eTarget0 : π₁ᵉᵗ(xiZ ≫ g) ≃ₜ*
      MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x :=
    (fundamentalGroupEquivStabilizerOfLiftOfEq A (xiZ ≫ g) hxiA).trans
      (subgroupContinuousMulEquivOfEq hTargetSub)
  let m : Z.left ⟶ Y := Z.hom ≫ f
  have hm1 : m = g ≫ A.hom := hsquare.symm
  have hm2 : m = Z.hom ≫ f := rfl
  have hxi2 : (xiZ ≫ Z.hom) ≫ f = xi ≫ f :=
    congrArg (fun q ↦ q ≫ f) hxiZ
  let k : π₁ᵉᵗ(xi ≫ f) := fundamentalGroupFactorizationConjugator
    g A.hom Z.hom f m hm1 hm2 xiZ (xi ≫ f) hxiA hxi2
  let H : Subgroup π₁ᵉᵗ(xi ≫ f) :=
    MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x
  let : H.Normal := stabilizer_normal_of_isGalois (fiber (xi ≫ f)) A x
  let eTarget : π₁ᵉᵗ(xiZ ≫ g) ≃ₜ* H :=
    eTarget0.trans (ProCGroups.Subgroup.conjNormalContinuousMulEquiv H k⁻¹)
  refine ⟨eSource, eTarget, ?_⟩
  intro a
  apply Subtype.ext
  have hSourceCoe :
      ((eSource a :
          (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
            (fundamentalGroupHom f xi).toMonoidHom) : π₁ᵉᵗ(xi)) =
        hxiZ ▸ fundamentalGroupHom Z.hom xiZ a := by
    dsimp only [eSource, ContinuousMulEquiv.trans_apply]
    rw [subgroupContinuousMulEquivOfEq_coe]
    exact fundamentalGroupEquivStabilizerOfLiftOfEq_coe Z xiZ hxiZ a
  have hTargetCoe (b : π₁ᵉᵗ(xiZ ≫ g)) :
      ((eTarget0 b : MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x) :
          π₁ᵉᵗ(xi ≫ f)) =
        hxiA ▸ fundamentalGroupHom A.hom (xiZ ≫ g) b := by
    dsimp only [eTarget0, ContinuousMulEquiv.trans_apply]
    rw [subgroupContinuousMulEquivOfEq_coe]
    exact fundamentalGroupEquivStabilizerOfLiftOfEq_coe
      A (xiZ ≫ g) hxiA b
  have htransportF :
      hxi2 ▸ fundamentalGroupHom f (xiZ ≫ Z.hom)
          (fundamentalGroupHom Z.hom xiZ a) =
        fundamentalGroupHom f xi (hxiZ ▸
          fundamentalGroupHom Z.hom xiZ a) := by
    exact fundamentalGroupHom_transport_source f hxiZ
      (fundamentalGroupHom Z.hom xiZ a)
  have hfactor := fundamentalGroupHom_comp_conj_of_common_composite
    g A.hom Z.hom f m hm1 hm2 xiZ (xi ≫ f) hxiA hxi2 a
  have hfactor' :
      ((eTarget0 (fundamentalGroupHom g xiZ a) : H) : π₁ᵉᵗ(xi ≫ f)) =
        MulAut.conj k
          (fundamentalGroupHom f xi ((eSource a : _) : π₁ᵉᵗ(xi))) := by
    rw [hTargetCoe, hSourceCoe, ← htransportF]
    exact hfactor
  change ((eTarget (fundamentalGroupHom g xiZ a) : H) :
      π₁ᵉᵗ(xi ≫ f)) =
    fundamentalGroupHom f xi ((eSource a : _) : π₁ᵉᵗ(xi))
  dsimp only [eTarget, ContinuousMulEquiv.trans_apply,
    ProCGroups.Subgroup.conjNormalContinuousMulEquiv_apply]
  rw [MulAut.conjNormal_apply, hfactor', inv_inv]
  exact (MulAut.conj k).symm_apply_apply _

/-- Choosing the connected Galois component supplied by
`exists_galoisComponent_pullback` gives the strict fundamental-group square
without any abstract naturality hypothesis. -/
theorem exists_galoisPullbackComponent_fundamentalGroup_square
    (f : X ⟶ Y) (xi : Spec (.of Omega) ⟶ X)
    (A : FiniteEtale Y) (hA : IsGalois A)
    (x : (fiber (xi ≫ f)).obj A) :
    ∃ (Z : FiniteEtale X) (i : Z ⟶ (pullback f).obj A)
      (z : (fiber xi).obj Z),
      IsGalois Z ∧ Mono i ∧
        let xiZ := (fiberObjEquivHom xi Z z).left
        let g := i.left ≫ Limits.pullback.fst A.hom f
        ∃ (eSource : π₁ᵉᵗ(xiZ) ≃ₜ*
            (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
              (fundamentalGroupHom f xi).toMonoidHom)
          (eTarget : π₁ᵉᵗ(xiZ ≫ g) ≃ₜ*
            MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x),
          ∀ a,
            eTarget (fundamentalGroupHom g xiZ a) =
              ProCGroups.ContinuousMonoidHom.restrictPreimage
                (fundamentalGroupHom f xi)
                (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x) (eSource a) := by
  obtain ⟨Z, i, z, hiz, hZ, hi⟩ :=
    exists_galoisComponent_pullback f xi A hA x
  refine ⟨Z, i, z, hZ, hi, ?_⟩
  exact exists_fundamentalGroup_square_of_galoisPullbackComponent
    f xi A hA x Z i z hiz hi

/-- Every open normal subgroup of the target fundamental group is realized by
an actual pointed Galois cover and an actual pointed connected component of
its pullback.  The resulting fundamental-group square commutes strictly. -/
theorem exists_openNormal_galoisPullbackComponent_fundamentalGroup_square
    (f : X ⟶ Y) (xi : Spec (.of Omega) ⟶ X)
    (U : OpenNormalSubgroup π₁ᵉᵗ(xi ≫ f)) :
    ∃ (A : FiniteEtale Y) (_x : (fiber (xi ≫ f)).obj A)
      (Z : FiniteEtale X) (i : Z ⟶ (pullback f).obj A)
      (z : (fiber xi).obj Z),
      IsGalois A ∧ IsGalois Z ∧ Mono i ∧
        let xiZ := (fiberObjEquivHom xi Z z).left
        let g := i.left ≫ Limits.pullback.fst A.hom f
        ∃ (eSource : π₁ᵉᵗ(xiZ) ≃ₜ*
            ProCGroups.OpenNormalSubgroup.comap
              (fundamentalGroupHom f xi).toMonoidHom
              (fundamentalGroupHom f xi).continuous_toFun U)
          (eTarget : π₁ᵉᵗ(xiZ ≫ g) ≃ₜ* U),
          ∀ a,
            eTarget (fundamentalGroupHom g xiZ a) =
              ProCGroups.ContinuousMonoidHom.restrictPreimage
                (fundamentalGroupHom f xi)
                (U : Subgroup π₁ᵉᵗ(xi ≫ f)) (eSource a) := by
  obtain ⟨A, hA, x, hx⟩ :=
    exists_galois_object_point_stabilizer_eq_any_universe
      (C := FiniteEtale Y) (fiber (xi ≫ f)) U
  obtain ⟨Z, i, z, hZ, hi, hsq⟩ :=
    exists_galoisPullbackComponent_fundamentalGroup_square f xi A hA x
  dsimp only at hsq
  obtain ⟨eSource, eTarget, hcomm⟩ := hsq
  have hSourceSub :
      (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
          (fundamentalGroupHom f xi).toMonoidHom =
        ((ProCGroups.OpenNormalSubgroup.comap
          (fundamentalGroupHom f xi).toMonoidHom
          (fundamentalGroupHom f xi).continuous_toFun U :
            OpenNormalSubgroup π₁ᵉᵗ(xi)) : Subgroup π₁ᵉᵗ(xi)) := by
    change (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
        (fundamentalGroupHom f xi).toMonoidHom =
      (U : Subgroup π₁ᵉᵗ(xi ≫ f)).comap
        (fundamentalGroupHom f xi).toMonoidHom
    exact congrArg
      (fun K : Subgroup π₁ᵉᵗ(xi ≫ f) ↦
        K.comap (fundamentalGroupHom f xi).toMonoidHom) hx
  let eSourceU := eSource.trans (subgroupContinuousMulEquivOfEq hSourceSub)
  let eTargetU := eTarget.trans (subgroupContinuousMulEquivOfEq hx)
  refine ⟨A, x, Z, i, z, hA, hZ, hi, eSourceU, eTargetU, ?_⟩
  intro a
  apply Subtype.ext
  let b := fundamentalGroupHom
    (i.left ≫ Limits.pullback.fst A.hom f)
    (fiberObjEquivHom xi Z z).left a
  have ha :
      ((eTarget b :
          MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x) : π₁ᵉᵗ(xi ≫ f)) =
        fundamentalGroupHom f xi
          ((eSource a :
            (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
              (fundamentalGroupHom f xi).toMonoidHom) : π₁ᵉᵗ(xi)) := by
    have ha' := congrArg Subtype.val (hcomm a)
    rw [restrictPreimage_coe] at ha'
    simpa only [b] using ha'
  have hTargetCoe :
      ((eTargetU b : U) : π₁ᵉᵗ(xi ≫ f)) =
        ((eTarget b : MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x) :
          π₁ᵉᵗ(xi ≫ f)) := by
    dsimp only [eTargetU, ContinuousMulEquiv.trans_apply]
    exact subgroupContinuousMulEquivOfEq_coe hx (eTarget b)
  have hSourceCoe :
      ((eSourceU a :
        ProCGroups.OpenNormalSubgroup.comap
          (fundamentalGroupHom f xi).toMonoidHom
          (fundamentalGroupHom f xi).continuous_toFun U) : π₁ᵉᵗ(xi)) =
        ((eSource a :
          (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
            (fundamentalGroupHom f xi).toMonoidHom) : π₁ᵉᵗ(xi)) := by
    dsimp only [eSourceU, ContinuousMulEquiv.trans_apply]
    exact subgroupContinuousMulEquivOfEq_coe hSourceSub (eSource a)
  change ((eTargetU b : U) : π₁ᵉᵗ(xi ≫ f)) =
    ((ProCGroups.ContinuousMonoidHom.restrictPreimage
      (fundamentalGroupHom f xi) (U : Subgroup π₁ᵉᵗ(xi ≫ f))
      (eSourceU a) : U) : π₁ᵉᵗ(xi ≫ f))
  calc
    ((eTargetU b : U) : π₁ᵉᵗ(xi ≫ f)) =
        ((eTarget b : MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x) :
          π₁ᵉᵗ(xi ≫ f)) := hTargetCoe
    _ = fundamentalGroupHom f xi
          ((eSource a :
            (MulAction.stabilizer π₁ᵉᵗ(xi ≫ f) x).comap
              (fundamentalGroupHom f xi).toMonoidHom) : π₁ᵉᵗ(xi)) := ha
    _ = fundamentalGroupHom f xi
          ((eSourceU a : ProCGroups.OpenNormalSubgroup.comap
            (fundamentalGroupHom f xi).toMonoidHom
            (fundamentalGroupHom f xi).continuous_toFun U) : π₁ᵉᵗ(xi)) :=
      congrArg (fundamentalGroupHom f xi) hSourceCoe.symm
    _ = ((ProCGroups.ContinuousMonoidHom.restrictPreimage
          (fundamentalGroupHom f xi) (U : Subgroup π₁ᵉᵗ(xi ≫ f))
          (eSourceU a) : U) : π₁ᵉᵗ(xi ≫ f)) :=
      (restrictPreimage_coe _ _ _).symm

end AlgebraicGeometry.FiniteEtale
