/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.RigidifiedIdentityBaseChange
public import Nyll.JacobianVarieties.Generalized.RigidifiedEulerDegree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # The actual Euler-degree kernel and the original modulus Picard-zero group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.GeneralizedJacobian

variable {K : Type u} [Field K] {C D : Scheme.{u}}
  (c : C ⟶ Spec (CommRingCat.of K)) (i : D ⟶ C) [IsClosedImmersion i]

/-- The closed modulus is its entire kernel subscheme, with its nilpotent structure. -/
theorem closedModulus_square :
    i ≫ 𝟙 C = (asIso i.toImage).hom ≫ i.ker.subschemeι :=
  (Category.comp_id i).trans i.toImage_imageι.symm

/-- Transport the actual canonical ideal rigidification to the original closed immersion. -/
def closedModulusClassesEquiv :
    RigidifiedLineBundle.Classes i.ker.subschemeι ≃* RigidifiedLineBundle.Classes i :=
  RigidifiedLineBundle.classesPullbackMulEquiv (Iso.refl C) (asIso i.toImage)
    (closedModulus_square i)

/-- Full-modulus classes on the curve are the original identity-test classes. -/
def closedModulusIdentityClassesEquiv :
    RigidifiedLineBundle.Classes i.ker.subschemeι ≃*
      RigidifiedLineBundle.Classes (modulusBaseChange c i (𝟙 (Spec (CommRingCat.of K)))) :=
  (closedModulusClassesEquiv i).trans (modulusIdentityBaseChangeClassesEquiv c i)

private theorem closedModulusIdentityClassesEquiv_geometric_iff
    (M : RigidifiedLineBundle i.ker.subschemeι) :
    closedModulusIdentityClassesEquiv c i (RigidifiedLineBundle.classOf M) ∈
        modulusPicardZeroSubgroup c i (Over.mk (𝟙 (Spec (.of K)))) ↔
      ∀ (A : Type u) [Field A] [IsAlgClosed A] (s : Spec (.of A) ⟶ Spec (.of K)),
        RelPicard.IsAlgEquivZero (pullback.snd c s)
          ((Scheme.Modules.pullback (pullback.fst c s)).obj M.L) := by
  let π := pullback.snd c (𝟙 (Spec (.of K)))
  let f := pullback.fst c (𝟙 (Spec (.of K)))
  change (∀ (A : Type u) [Field A] [IsAlgClosed A] (s : Spec (.of A) ⟶ Spec (.of K)),
    RelPicard.IsAlgEquivZero (pullback.snd π s)
      ((Scheme.Modules.pullback (pullback.fst π s)).obj
        ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (𝟙 C)).obj M.L)))) ↔ _
  refine forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine forall_congr' fun s => ?_
  have hP : IsPullback (pullback.fst π s ≫ f) (pullback.snd π s) c s := by
    have h := ((IsPullback.of_hasPullback π s).flip.paste_vert
      (IsPullback.of_hasPullback c (𝟙 (Spec (.of K)))).flip).flip
    simpa only [Category.comp_id] using h
  let e := hP.isoPullback
  let ξ := Scheme.Modules.pullback f
  let η := Scheme.Modules.pullback (pullback.fst π s)
  let ζ := Scheme.Modules.pullback (pullback.fst c s)
  have hu : η.obj (ξ.obj ((Scheme.Modules.pullback (𝟙 C)).obj M.L)) ≅ η.obj (ξ.obj M.L) :=
    η.mapIso (ξ.mapIso ((Scheme.Modules.pullbackId C).app M.L))
  have hq : η.obj (ξ.obj M.L) ≅ (Scheme.Modules.pullback e.hom).obj (ζ.obj M.L) :=
    (Scheme.Modules.pullbackComp (pullback.fst π s) f).app M.L ≪≫
      (Scheme.Modules.pullbackCongr hP.isoPullback_hom_fst.symm).app M.L ≪≫
      ((Scheme.Modules.pullbackComp e.hom (pullback.fst c s)).app M.L).symm
  exact (⟨fun h => h.of_iso (hu ≪≫ hq), fun h => h.of_iso (hu ≪≫ hq).symm⟩ :
    RelPicard.IsAlgEquivZero (pullback.snd π s)
      (η.obj (ξ.obj ((Scheme.Modules.pullback (𝟙 C)).obj M.L))) ↔
    RelPicard.IsAlgEquivZero (pullback.snd π s)
      ((Scheme.Modules.pullback e.hom).obj (ζ.obj M.L))).trans
    (isAlgEquivZero_pullback_iso_iff e hP.isoPullback_hom_snd (ζ.obj M.L))

section AlgebraicallyClosed

variable [IsAlgClosed K]

/-- Both actual square comparisons preserve the original bundle's algebraic triviality. -/
theorem closedModulusIdentityClassesEquiv_zero_iff
    (M : RigidifiedLineBundle i.ker.subschemeι) :
    closedModulusIdentityClassesEquiv c i (RigidifiedLineBundle.classOf M) ∈
        modulusPicardZeroSubgroup c i (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ↔
      RelPicard.IsAlgEquivZero c M.L :=
  (closedModulusIdentityClassesEquiv_geometric_iff c i M).trans
    (isAlgEquivZero_iff_geometricPullbacks M.L).symm

end AlgebraicallyClosed

variable [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (𝒱 : C.TwoAffineOpenCover)

/-- The original geometric-fibre condition is exactly the Euler-degree kernel. -/
theorem closedModulusIdentityClassesEquiv_mem_zero_iff
    (x : RigidifiedLineBundle.Classes i.ker.subschemeι) :
    closedModulusIdentityClassesEquiv c i x ∈
        modulusPicardZeroSubgroup c i (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ↔
      RigidifiedLineBundle.eulerDegree c 𝒱 i.ker.subschemeι (Additive.ofMul x) = 0 := by
  induction x using Quotient.ind with
  | _ M =>
    change closedModulusIdentityClassesEquiv c i (RigidifiedLineBundle.classOf M) ∈
        modulusPicardZeroSubgroup c i (Over.mk (𝟙 (Spec (.of K)))) ↔
      RigidifiedLineBundle.eulerDegree c 𝒱 i.ker.subschemeι
        (Additive.ofMul (RigidifiedLineBundle.classOf M)) = 0
    rw [RigidifiedLineBundle.eulerDegree_classOf, sub_eq_zero]
    exact (closedModulusIdentityClassesEquiv_geometric_iff c i M).trans
      (RigidifiedLineBundle.moduleEulerCharacteristic_eq_unit_iff_geometricPullbacks
        c 𝒱 M.L M.isInvertible).symm

/-- The function-field comparison's concrete degree-zero target is the existing raw group. -/
def closedModulusEulerZeroEquiv :
    (RigidifiedLineBundle.eulerDegree c 𝒱 i.ker.subschemeι).ker ≃+
      Additive (modulusPicardZeroSubgroup c i (Over.mk (𝟙 (Spec (CommRingCat.of K))))) where
  toFun x := Additive.ofMul ⟨closedModulusIdentityClassesEquiv c i x.val.toMul,
    (closedModulusIdentityClassesEquiv_mem_zero_iff c i 𝒱 x.val.toMul).mpr x.property⟩
  invFun y := ⟨Additive.ofMul ((closedModulusIdentityClassesEquiv c i).symm y.toMul.val),
    (closedModulusIdentityClassesEquiv_mem_zero_iff c i 𝒱 _).mp (by
      rw [MulEquiv.apply_symm_apply]
      exact y.toMul.property)⟩
  left_inv x := Subtype.ext (congrArg Additive.ofMul
    ((closedModulusIdentityClassesEquiv c i).symm_apply_apply x.val.toMul))
  right_inv y := by
    change (⟨closedModulusIdentityClassesEquiv c i
      ((closedModulusIdentityClassesEquiv c i).symm y.toMul.val), _⟩ :
        modulusPicardZeroSubgroup c i (Over.mk (𝟙 (Spec (CommRingCat.of K))))) = y.toMul
    exact Subtype.ext ((closedModulusIdentityClassesEquiv c i).apply_symm_apply y.toMul.val)
  map_add' x y := by
    apply Subtype.ext
    exact (closedModulusIdentityClassesEquiv c i).map_mul x.val.toMul y.val.toMul

end AlgebraicGeometry.GeneralizedJacobian
