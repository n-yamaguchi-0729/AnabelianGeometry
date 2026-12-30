/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.LocalIsomorphism

import Nyll.SchemeTheory.Affine.StalkLocalization

/-! # Spreading a function-field isomorphism to a common open

Compute the stalk of the spread morphism by cancellation on the spectrum of
the generic local ring. Both projections from that spectrum induce isomorphisms
on stalks. The Stacks local isomorphism criterion then supplies the open.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

private theorem cancel_stalk_iso {Z X Y : Scheme.{u}} (l : Z ⟶ X) (g : X ⟶ Y) (z : Z)
    (hl : IsIso (l.stalkMap z)) (h : IsIso ((l ≫ g).stalkMap z)) :
    IsIso (g.stalkMap (l z)) := by
  erw [Hom.stalkMap_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (l.stalkMap z) hl h

theorem exists_isOpenImmersion_of_functionField_iso
    {K : Type u} [Field K] {C C' : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) (c' : C' ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsIntegral C'] [LocallyOfFiniteType c] [LocallyOfFiniteType c']
    (ψ : C.functionField ≅ C'.functionField)
    (hψ : Spec.map ψ.inv ≫ C'.fromSpecStalk (genericPoint C') ≫ c' =
      C.fromSpecStalk (genericPoint C) ≫ c) :
    ∃ (U : C.Opens) (hη : genericPoint C ∈ U) (j : (U : Scheme.{u}) ⟶ C') (_ : IsOpenImmersion j),
      j ≫ c' = U.ι ≫ c ∧
      U.fromSpecStalkOfMem (genericPoint C) hη ≫ j =
        Spec.map ψ.inv ≫ C'.fromSpecStalk (genericPoint C') := by
  let k := Spec.map ψ.inv
  have hk : IsIso k := inferInstanceAs (IsIso (Spec.map ψ.inv))
  let t := k ≫ C'.fromSpecStalk (genericPoint C')
  have base : t ≫ c' = C.fromSpecStalk (genericPoint C) ≫ c := (Category.assoc _ _ _).trans hψ
  let a := PartialMap.ofFromSpecStalk c c' t base
  have over : a.hom ≫ c' = a.domain.ι ≫ c := PartialMap.ofFromSpecStalk_comp c c' t base
  have mem : genericPoint C ∈ a.domain := PartialMap.mem_domain_ofFromSpecStalk c c' t base
  let l := a.domain.fromSpecStalkOfMem (genericPoint C) mem
  have target : l ≫ a.hom = t := PartialMap.fromSpecStalkOfMem_ofFromSpecStalk c c' t base
  let z := IsLocalRing.closedPoint C.functionField
  have src : IsIso (l.stalkMap z) := by
    have h : IsIso ((l ≫ a.domain.ι).stalkMap z) := by
      rw [show l ≫ a.domain.ι = C.fromSpecStalk (genericPoint C) from
        a.domain.fromSpecStalkOfMem_ι _ _]
      exact C.isIso_fromSpecStalk_stalkMap _ z
    erw [Hom.stalkMap_comp] at h
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (a.domain.ι.stalkMap (l z)) _ inferInstance h
  have tgt : IsIso ((l ≫ a.hom).stalkMap z) := by
    rw [target]
    dsimp only [t]
    erw [Hom.stalkMap_comp]
    have := C'.isIso_fromSpecStalk_stalkMap (genericPoint C') (k z)
    exact @IsIso.comp_isIso _ _ _ _ _ _ (k.stalkMap z) this
      (((isIso_iff_isIso_stalkMap k).mp hk).2 z)
  have : LocallyOfFiniteType (a.hom ≫ c') := by rw [over]; infer_instance
  have : LocallyOfFiniteType a.hom := locallyOfFiniteType_of_comp a.hom c'
  have fin : (irreducibleComponents C').Finite := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  obtain ⟨W, hw, hj⟩ := exists_isOpenImmersion_res_of_isIso_stalkMap a.hom (l z) fin
    (cancel_stalk_iso l a.hom z src tgt)
  let U := a.domain.ι ''ᵁ W
  have hu : genericPoint C ∈ U := by
    refine ⟨l z, hw, ?_⟩
    erw [← Hom.comp_apply, show l ≫ a.domain.ι = C.fromSpecStalk (genericPoint C) from
      a.domain.fromSpecStalkOfMem_ι _ _]
    exact fromSpecStalk_closedPoint
  have sub : U ≤ a.domain := a.domain.ι_image_le W
  have fac : C.homOfLE sub = (a.domain.ι.isoImage W).inv ≫ W.ι := by
    apply (cancel_mono a.domain.ι).mp
    rw [C.homOfLE_ι, Category.assoc, Hom.isoImage_inv_ι]
  refine ⟨U, hu, C.homOfLE sub ≫ a.hom, ?_, ?_, ?_⟩
  · rw [fac, Category.assoc]
    infer_instance
  · rw [Category.assoc, over, ← Category.assoc, C.homOfLE_ι]
  · exact (a.fromSpecStalkOfMem_restrict (U.is_open'.dense ⟨_, hu⟩) sub hu).trans target

end AlgebraicGeometry.Scheme
