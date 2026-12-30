/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullGroupCoverTransport
public import Nyll.EtaleFundamentalGroups.GaloisCategories.PointStabilizerMorphism

/-!
# Pointed target domination from full covering-group comparisons

Pulling back the actual normal stabilizer of a target cover produces a
pointed source cover. Any Galois source refinement then induces an actual
pointed target refinement whenever the original covering-group square
commutes. Native geometric points may differ from the chosen source point:
Galois point stabilizers agree, so no compatibility of those points is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

universe u v w

namespace AlgebraicGeometry.FiniteEtale

variable {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
  {ΩS ΩT : Type u} [Field ΩS] [IsSepClosed ΩS] [Field ΩT] [IsSepClosed ΩT]

/-- Pull back the specified target Galois-cover stabilizer through the full
original group isomorphism, obtaining an actual pointed source Galois cover. -/
theorem exists_pointed_galois_source_of_fullEquiv
    (s : Spec (.of ΩS) ⟶ S) (t : Spec (.of ΩT) ⟶ T)
    (e : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t)) (W : FiniteEtale T) [IsGalois W]
    (w : (fiber t).obj W) :
    ∃ (A : FiniteEtale S) (_ : IsGalois A) (a : (fiber s).obj A),
      MulAction.stabilizer π₁ᵉᵗ(s) a =
        (MulAction.stabilizer π₁ᵉᵗ(t) w).comap e.toMonoidHom := by
  let N : OpenNormalSubgroup π₁ᵉᵗ(t) :=
    { toOpenSubgroup := ⟨MulAction.stabilizer π₁ᵉᵗ(t) w, stabilizer_isOpen _ w⟩
      isNormal' := stabilizer_normal_of_isGalois (fiber t) W w }
  let H : OpenNormalSubgroup π₁ᵉᵗ(s) :=
    { toOpenSubgroup := N.toOpenSubgroup.comap e.toMonoidHom e.continuous_toFun
      isNormal' := N.isNormal'.comap e.toMonoidHom }
  exact exists_galois_object_point_stabilizer_eq_any_universe (fiber s) H

omit [IsSepClosed ΩS] in
/-- The original covering-group image, transported to any specified base
fibre functor, is exactly the stabilizer of its transported native lift. -/
theorem coverGroup_image_eq_repointed_stabilizer
    (s : Spec (.of ΩS) ⟶ S) (A : FiniteEtale S)
    {L : Type u} [Field L] [IsSepClosed L] (x : Spec (.of L) ⟶ A.left)
    (q : fiber (x ≫ A.hom) ≅ fiber s) :
    (autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom x ≪≫ q)).toMonoidHom.range =
      MulAction.stabilizer π₁ᵉᵗ(s) (q.hom.app A (liftedFiberPoint A x)) := by
  let a := liftedFiberPoint A x
  let b := q.hom.app A a
  let μ := autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom x ≪≫ q)
  let R := fundamentalGroupEquivStabilizerOfLift A x
  have hμ (g : π₁ᵉᵗ(x)) : μ g = q.conjAut (fundamentalGroupHom A.hom x g) := by
    simp only [μ, autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have haction (g : π₁ᵉᵗ(x ≫ A.hom)) : q.conjAut g • b = q.hom.app A (g • a) := by
    change q.hom.app A (g.asIso.hom.app A (q.inv.app A (q.hom.app A a))) = _
    exact congrArg (fun z => q.hom.app A (g.asIso.hom.app A z))
      (FintypeCat.hom_inv_id_apply (q.app A) a)
  apply Subgroup.ext
  intro g
  change g ∈ μ.toMonoidHom.range ↔ g • b = b
  constructor
  · rintro ⟨h, rfl⟩
    have hh := (R h).property
    change (R h).val • a = a at hh
    rw [fundamentalGroupEquivStabilizerOfLift_coe] at hh
    exact (congrArg (fun z : π₁ᵉᵗ(s) => z • b) (hμ h)).trans
      ((haction _).trans (congrArg (fun z => q.hom.app A z) hh))
  · intro hg
    let gn := q.conjAut.symm g
    have hgn : gn • a = a := by
      apply (ConcreteCategory.bijective_of_isIso (q.hom.app A)).injective
      rw [← haction]
      change q.conjAut (q.conjAut.symm g) • b = b
      rw [q.conjAut.apply_symm_apply]
      exact hg
    let h := R.symm ⟨gn, hgn⟩
    have hh : fundamentalGroupHom A.hom x h = gn :=
      (fundamentalGroupEquivStabilizerOfLift_coe A x h).symm.trans
        (congrArg Subtype.val (R.apply_symm_apply ⟨gn, hgn⟩))
    refine ⟨h, ?_⟩
    exact (hμ h).trans
      ((congrArg q.conjAut hh).trans (q.conjAut.apply_symm_apply g))

/-- A literal original full covering-group square sends every pointed
Galois source refinement to an actual pointed target refinement. No equality
between the native source point and the chosen source point is required. -/
theorem exists_pointed_target_map_of_full_cover_square
    (s : Spec (.of ΩS) ⟶ S) (t : Spec (.of ΩT) ⟶ T)
    (e : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t))
    (A : FiniteEtale S) (a : (fiber s).obj A)
    (W : FiniteEtale T) (w : (fiber t).obj W)
    (hA : MulAction.stabilizer π₁ᵉᵗ(s) a =
      (MulAction.stabilizer π₁ᵉᵗ(t) w).comap e.toMonoidHom)
    (D : FiniteEtale S) [IsGalois D] (d : D ⟶ A) (z : (fiber s).obj D)
    (hz : (fiber s).map d z = a) (B : FiniteEtale T) [IsGalois B]
    {L M : Type u} [Field L] [IsSepClosed L] [Field M] [IsSepClosed M]
    (xD : Spec (.of L) ⟶ D.left) (xB : Spec (.of M) ⟶ B.left)
    (sD : fiber (xD ≫ D.hom) ≅ fiber s) (sB : fiber (xB ≫ B.hom) ≅ fiber t)
    (r : π₁ᵉᵗ(xD) ≃ₜ* π₁ᵉᵗ(xB))
    (hr : ∀ g, autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom xB ≪≫ sB) (r g) =
      e (autHomOfCompIso (pullback D.hom) (pullbackFiberIso D.hom xD ≪≫ sD) g)) :
    ∃ h : B ⟶ W,
      (fiber t).map h (sB.hom.app B (liftedFiberPoint B xB)) = w := by
  let bD := sD.hom.app D (liftedFiberPoint D xD)
  let bB := sB.hom.app B (liftedFiberPoint B xB)
  let μD := autHomOfCompIso (pullback D.hom) (pullbackFiberIso D.hom xD ≪≫ sD)
  let μB := autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom xB ≪≫ sB)
  have hD : μD.toMonoidHom.range = MulAction.stabilizer π₁ᵉᵗ(s) bD :=
    coverGroup_image_eq_repointed_stabilizer s D xD sD
  have hB : μB.toMonoidHom.range = MulAction.stabilizer π₁ᵉᵗ(t) bB :=
    coverGroup_image_eq_repointed_stabilizer t B xB sB
  apply exists_hom_of_pointStabilizer_le (fiber t) B W bB w
  intro g hg
  have hg' : g ∈ μB.toMonoidHom.range := hB.symm ▸ hg
  obtain ⟨b, hb⟩ := hg'
  let v := r.symm b
  have hv : e (μD v) = g :=
    (hr v).symm.trans ((congrArg μB (r.apply_symm_apply b)).trans hb)
  have hbD : μD v ∈ MulAction.stabilizer π₁ᵉᵗ(s) bD := hD ▸ ⟨v, rfl⟩
  have hzD : μD v ∈ MulAction.stabilizer π₁ᵉᵗ(s) z :=
    stabilizer_eq_of_isGalois (fiber s) D bD z ▸ hbD
  have haD : μD v ∈ MulAction.stabilizer π₁ᵉᵗ(s) a := by
    change μD v • a = a
    rw [← hz, mulAction_naturality, hzD]
  have hw : e (μD v) ∈ MulAction.stabilizer π₁ᵉᵗ(t) w := by
    change μD v ∈ (MulAction.stabilizer π₁ᵉᵗ(t) w).comap e.toMonoidHom
    rw [← hA]
    exact haD
  exact hv ▸ hw

end AlgebraicGeometry.FiniteEtale
