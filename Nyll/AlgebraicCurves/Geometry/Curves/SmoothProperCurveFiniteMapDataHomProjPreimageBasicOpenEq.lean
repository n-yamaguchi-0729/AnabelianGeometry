/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames
import Nyll.SchemeTheory.Morphisms.AppLECongr
import StacksFrontier.AlgebraicGeometry.Limits.OpenImmersionPushout

/-! The basic opens of the projective line under the finite map. -/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

/-! # The projective line map of two reciprocal sections -/

@[expose] public noncomputable section

open CategoryTheory NeronModelInfra
open Stacks.ProjectiveFromSections
open AlgebraicCurves.Geometry.Sheaves.Proofs.ProjectivePresentation
open AlgebraicGeometry.Scheme.Modules.LinSys
  (readNormalized)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry.SmoothProperCurve.FiniteMapData

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    {U V : C.Opens}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) R

private def coefficients (U : C.Opens) : R →+* Γ(U.toScheme, ⊤) :=
  (U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom

private def pairEval (a : Fin 2 → Γ(C, U)) :
    MvPolynomial (Fin 2) R →+* Γ(U.toScheme, ⊤) :=
  MvPolynomial.eval₂Hom (coefficients c U) (fun i => U.topIso.inv (a i))

private theorem on_variable (a : Fin 2 → Γ(C, U)) (i : Fin 2) :
    pairEval c a (MvPolynomial.X i) = U.topIso.inv (a i) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem generates (a : Fin 2 → Γ(C, U)) (i : Fin 2) (hi : a i = 1) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (pairEval c a) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have mem := Ideal.mem_map_of_mem (pairEval c a)
    (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos (X_mem_one R 1 i))
  rwa [on_variable, hi, show U.topIso.inv 1 = 1 from map_one U.topIso.inv.hom] at mem

private def patch (a : Fin 2 → Γ(C, U)) (i : Fin 2) (hi : a i = 1) :
    U.toScheme ⟶ Proj 𝒜 :=
  Proj.fromOfGlobalSections 𝒜 (pairEval c a) (generates c a i hi)

private theorem projection (a : Fin 2 → Γ(C, U)) (i : Fin 2) (hi : a i = 1) :
    patch c a i hi ≫ ProjSpace.π R 1 = U.ι ≫ c := by
  have eq : ((pairEval c a).comp (algebraMap (𝒜 0) (MvPolynomial (Fin 2) R))).comp
      (ProjSpace.grad0Equiv R 1).toRingHom = coefficients c U := by
    apply RingHom.ext
    intro r
    exact MvPolynomial.eval₂Hom_C _ _ _
  rw [patch, ProjSpace.π, ← Category.assoc, Proj.fromOfGlobalSections_toSpecZero,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, eq]
  change U.toScheme.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.ι ≫ c).appTop) = _
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem restrict_pair (a : Fin 2 → Γ(C, U)) (i : V ≤ U) :
    (C.homOfLE i).appTop.hom.comp (pairEval c a) =
      MvPolynomial.eval₂Hom (coefficients c V)
        (fun k => V.topIso.inv ((C.presheaf.map (homOfLE i).op).hom (a k))) := by
  have coeff : (C.homOfLE i).appTop.hom.comp (coefficients c U) = coefficients c V := by
    change ((C.homOfLE i ≫ U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) = _
    rw [Scheme.homOfLE_ι_assoc]
    rfl
  rw [pairEval, MvPolynomial.comp_eval₂Hom, coeff]
  exact congrArg (MvPolynomial.eval₂Hom _) (funext fun k => homOfLE_appTop_topIso_inv i (a k))

private theorem reciprocal (f : Γ(C, U)) (g : Γ(C, V))
    (inv : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1) :
    C.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ patch c (U := U) ![1,f] 0 rfl =
      C.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ patch c (U := V) ![g,1] 1 rfl := by
  let W := U ⊓ V
  let l := (inf_le_left : W ≤ U)
  let r := (inf_le_right : W ≤ V)
  let x := (C.presheaf.map (homOfLE l).op).hom f
  let y := (C.presheaf.map (homOfLE r).op).hom g
  have mul : x * y = 1 := inv
  let u : Γ(W.toScheme, ⊤)ˣ := Units.map W.topIso.inv.hom.toMonoidHom
    (⟨x, y, mul, (mul_comm y x).trans mul⟩ : Γ(C, W)ˣ)
  have scale : (fun k => W.topIso.inv ((C.presheaf.map (homOfLE l).op).hom (![1,f] k))) =
      fun k => (u : Γ(W.toScheme, ⊤)) *
        W.topIso.inv ((C.presheaf.map (homOfLE r).op).hom (![g,1] k)) := by
    funext k
    fin_cases k
    · change W.topIso.inv.hom ((C.presheaf.map (homOfLE l).op).hom 1) =
        W.topIso.inv.hom x * W.topIso.inv.hom y
      rw [← map_mul, mul, map_one]
    · change W.topIso.inv.hom x =
        W.topIso.inv.hom x * W.topIso.inv.hom ((C.presheaf.map (homOfLE r).op).hom 1)
      rw [map_one, map_one, mul_one]
  let hl := generates c (U := U) ![1,f] 0 rfl
  let hr := generates c (U := V) ![g,1] 1 rfl
  refine (Proj.comp_fromOfGlobalSections 𝒜 (C.homOfLE l) _ hl
    (Proj.map_irrelevant_comp_appTop_eq_top _ _ _ hl)).trans ?_
  refine Eq.trans ?_ (Proj.comp_fromOfGlobalSections 𝒜 (C.homOfLE r) _ hr
    (Proj.map_irrelevant_comp_appTop_eq_top _ _ _ hr)).symm
  symm
  refine Proj.fromOfGlobalSections_congr_unit _ _ _ u ?_ _ _
  intro d p hp
  rw [restrict_pair, restrict_pair, scale]
  exact ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).eval₂Hom_const_mul _ _ _

private theorem onPatch {π : C ⟶ Proj 𝒜} (a : Fin 2 → Γ(C, U)) (i : Fin 2)
    (hi : a i = 1) (eq : U.ι ≫ π = patch c a i hi) (j : Fin 2) :
    U ⊓ π ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) = C.basicOpen (a j) := by
  have image := Scheme.Hom.image_preimage_eq_opensRange_inf U.ι
    (π ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j))
  rw [Scheme.Opens.opensRange_ι, ← Scheme.Hom.comp_preimage, eq, patch,
    Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 _ _ one_pos (X_mem_one R 1 j),
    on_variable, Scheme.Opens.ι_image_basicOpen_topIso_inv] at image
  exact image.symm

private theorem read {π : C ⟶ Proj 𝒜} (a : Fin 2 → Γ(C, U)) (i : Fin 2)
    (hi : a i = 1) (eq : U.ι ≫ π = patch c a i hi) (j : Fin 2)
    (le : U ≤ π ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)) :
    (π.appLE _ U le).hom (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R 1 i j)) = a j := by
  have full : ⊤ ≤ patch c a i hi ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) := by
    rw [← eq, Scheme.Hom.comp_preimage]
    exact U.ι_preimage_self.ge.trans (U.ι.preimage_mono le)
  have norm : pairEval c a (MvPolynomial.X i) = 1 := by rw [on_variable, hi,
    show U.topIso.inv 1 = 1 from map_one U.topIso.inv.hom]
  have h := readNormalized (pairEval c a) (generates c a i hi) i j norm full
  rw [on_variable] at h
  have pull : π.appLE _ U le ≫ U.topIso.inv =
      (patch c a i hi).appLE _ ⊤ full := by
    have res : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [← res, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_congr_hom eq _ _ _ _
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective
  exact (ConcreteCategory.congr_hom pull _).trans h

variable {c} in
theorem exists_hom_proj_preimage_basicOpen_eq
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} (𝔉 : SmoothProperCurve.FiniteMapData c ε) :
    ∃ (π : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
      (hU : π ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) R) (MvPolynomial.X 0) =
          𝔉.U)
      (hV : π ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) R) (MvPolynomial.X 1) =
          𝔉.V),
      π ≫ ProjSpace.π R 1 = c ∧
      (π.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) R) (MvPolynomial.X 0))
          𝔉.U hU.ge).hom
          ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) R) (MvPolynomial.X
              0)).hom (ProjSpace.ratio R 1 0 1)) = 𝔉.f ∧
      (π.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) R) (MvPolynomial.X 1))
          𝔉.V hV.ge).hom
          ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) R) (MvPolynomial.X
              1)).hom (ProjSpace.ratio R 1 1 0)) = 𝔉.g := by
  let a : Fin 2 → Γ(C, 𝔉.U) := ![1,𝔉.f]
  let b : Fin 2 → Γ(C, 𝔉.V) := ![𝔉.g,1]
  obtain ⟨π, ⟨ha, hb⟩, -⟩ := existsUnique_comp_ι_eq_of_sup_eq_top 𝔉.sup_eq_top
    (reciprocal c 𝔉.f 𝔉.g 𝔉.res_f_mul_res_g)
  have parts (W : C.Opens) : W = (𝔉.U ⊓ W) ⊔ (𝔉.V ⊓ W) := by
    refine le_antisymm ?_ (sup_le inf_le_right inf_le_right)
    intro x hx
    have here : x ∈ 𝔉.U ⊔ 𝔉.V := by rw [𝔉.sup_eq_top]; trivial
    rcases TopologicalSpace.Opens.mem_sup.mp here with hu | hv
    · exact TopologicalSpace.Opens.mem_sup.mpr (.inl ⟨hu, hx⟩)
    · exact TopologicalSpace.Opens.mem_sup.mpr (.inr ⟨hv, hx⟩)
  have left : π ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0) = 𝔉.U := by
    rw [parts (π ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X _)), onPatch c a 0 rfl ha,
      onPatch c b 1 rfl hb]
    change C.basicOpen (1 : Γ(C, 𝔉.U)) ⊔ C.basicOpen 𝔉.g = _
    rw [Scheme.basicOpen_one, ← 𝔉.inf_eq_basicOpen_g, sup_eq_left.mpr inf_le_left]
  have right : π ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 1) = 𝔉.V := by
    rw [parts (π ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X _)), onPatch c a 0 rfl ha,
      onPatch c b 1 rfl hb]
    change C.basicOpen 𝔉.f ⊔ C.basicOpen (1 : Γ(C, 𝔉.V)) = _
    rw [Scheme.basicOpen_one, ← 𝔉.inf_eq_basicOpen, sup_eq_right.mpr inf_le_right]
  refine ⟨π, left, right, ?_, read c a 0 rfl ha 1 left.ge, read c b 1 rfl hb 0 right.ge⟩
  apply (isPushout_opens_ι_of_sup_eq_top 𝔉.sup_eq_top).hom_ext
  · rw [← Category.assoc, ha]
    exact projection c a 0 rfl
  · rw [← Category.assoc, hb]
    exact projection c b 1 rfl

end AlgebraicGeometry.SmoothProperCurve.FiniteMapData
