/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle

/-! # Coordinates for the pullback of a projective twist

Use the coordinate cocycle on projective space, with the chart restrictions
of the structure sheaf. Evaluation at the support degree identifies the graded
piece with the resulting module of global sections.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)
open CategoryTheory Opposite MvPolynomial HomogeneousLocalization

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (A : Type u) [CommRing A] (N : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A
local notation "S" => MvPolynomial (Fin (N + 1)) A

theorem val_awayMap_ratio (i i' _k : Fin (N + 1)) {f g : S} (hg : g ∈ 𝒜 1) (hx : X i * X i' = f * g)
    (r : Away 𝒜 f) (a : S)
    (hr : r.val = Localization.mk a (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f)) :
    (awayMap 𝒜 hg hx r).val
      = Localization.mk (a * g) (⟨(X i * X i' : S) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X i * X i' :
        S)) := by
  let z : S := X i * X i'
  let den : Submonoid.powers z := ⟨z ^ 1, 1, rfl⟩
  have inv : algebraMap S (Localization.Away z) f * Localization.mk g den = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, ← hx]
    change Localization.mk z den = 1
    exact (congrArg (fun a => Localization.mk a den) (pow_one z).symm).trans
      (Localization.mk_self den)
  rw [val_awayMap, hr, Localization.awayLift_mk (hv := inv)]
  rw [pow_one, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]

theorem awayMap_ratio_mul (i i' j : Fin (N + 1)) :
    awayMap 𝒜 (X_mem_one A N i') rfl (ratio A N i i')
        * awayMap 𝒜 (X_mem_one A N i) (mul_comm (X i) (X i') : (X i * X i' : S) = X i' * X i)
          (ratio A N i' j)
      = awayMap 𝒜 (X_mem_one A N i') rfl (ratio A N i j) := by
  have formula (p q t : Fin (N + 1)) (e : (X i * X i' : S) = X p * X q) :=
    val_awayMap_ratio A N i i' t (X_mem_one A N q) e (ratio A N p t) (X t)
      (by rw [ratio, Away.val_mk])
  apply HomogeneousLocalization.val_injective
  rw [val_mul, formula i i' i' rfl, formula i' i j (mul_comm _ _), formula i i' j rfl,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_mul, pow_one]; ac_rfl⟩

theorem awayMap_ratio_mul_swap (i i' : Fin (N + 1)) :
    awayMap 𝒜 (X_mem_one A N i') rfl (ratio A N i i')
        * awayMap 𝒜 (X_mem_one A N i) (mul_comm (X i) (X i') : (X i * X i' : S) = X i' * X i)
          (ratio A N i' i)
      = 1 := by
  simpa only [ratio_self, map_one] using awayMap_ratio_mul A N i i' i

end AlgebraicGeometry.ProjSpace

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjSpace

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))

open Scheme.Modules.GlueOfCocycle

/-- Domain of the trivialization indexed by a coordinate. -/
def pullbackChart (i : Fin (N + 1)) : X.Opens := φ ⁻¹ᵁ standardOpen A N i

theorem pullbackChart_eq (i : Fin (N + 1)) :
    pullbackChart φ i = φ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)
      (MvPolynomial.X i) := rfl

/-- Value of the j-th coordinate in the i-th trivialization. -/
def frameUnit (i j : Fin (N + 1)) : Γ(X, pullbackChart φ i) :=
  (φ.app (standardOpen A N i)).hom
    ((Proj.awayToSection _ (MvPolynomial.X i)).hom (ratio A N i j))

theorem restrictFun_algebraMap' (π : X ⟶ Spec (.of A)) {U U' : X.Opens} (h : U ≤ U') (r : A) :
    rO h ((Scheme.TwoAffineOpenCover.algebraOfHom π U').algebraMap r)
      = (Scheme.TwoAffineOpenCover.algebraOfHom π U).algebraMap r :=
  let := Scheme.TwoAffineOpenCover.algebraOfHom π U'
  let := Scheme.TwoAffineOpenCover.algebraOfHom π U
  (Scheme.TwoAffineOpenCover.restrictAlgHom π h).commutes r

/-- Coordinates in the i-th frame are obtained by multiplying the j-th
coordinates by the m-th power of the change of frame. -/
def TwistCompat (m : ℕ) (U : X.Opens) (g : ∀ i, Γ(X, U ⊓ pullbackChart φ i)) : Prop :=
  ∀ i j, rO (inf_le_left :
      U ⊓ pullbackChart φ i ⊓ pullbackChart φ j ≤ U ⊓ pullbackChart φ i) (g i) =
    rO (inf_le_left.trans inf_le_right) (frameUnit φ i j) ^ m *
      rO (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (g j)

/-- Compatible coordinates form a subgroup of the product of chart rings. -/
def twistSections (m : ℕ) (U : X.Opens) :
    AddSubgroup (∀ i, Γ(X, U ⊓ pullbackChart φ i)) where
  carrier := {g | TwistCompat φ m U g}
  zero_mem' := by
    intro i j
    simp only [Pi.zero_apply, map_zero, mul_zero]
  neg_mem' := by
    intro x h i j
    simp only [Pi.neg_apply, map_neg, h i j, mul_neg]
  add_mem' := by
    intro x y h k i j
    simp only [Pi.add_apply, map_add, mul_add, h i j, k i j]

theorem mem_twistSections {m : ℕ} {U : X.Opens} (g : ∀ i : Fin (N + 1), Γ(X, U ⊓ pullbackChart φ
  i)) :
    g ∈ twistSections φ m U ↔ TwistCompat φ m U g := Iff.rfl

theorem smul_mem_twistSections {m : ℕ} {U : X.Opens} (a : Γ(X, U)) {g : ∀ i, Γ(X, U ⊓
  pullbackChart φ i)}
    (hg : g ∈ twistSections φ m U) :
    (fun i => rO (inf_le_left : U ⊓ pullbackChart φ i ≤ U) a * g i) ∈ twistSections φ m U
      := by
  intro i j
  simp only [map_mul, rO_rO, hg i j]
  exact mul_left_comm _ _ _

theorem res_mem_twistSections {m : ℕ} {U U' : X.Opens} (h : U ≤ U') {g : ∀ i, Γ(X, U' ⊓
  pullbackChart φ i)}
    (hg : g ∈ twistSections φ m U') :
    (fun i => rO (inf_le_inf_right (pullbackChart φ i) h) (g i)) ∈ twistSections φ m U
      := by
  intro i j
  let inc := inf_le_inf_right (pullbackChart φ j) (inf_le_inf_right (pullbackChart φ i) h)
  simpa only [rO_rO, map_pow, map_mul] using
    congrArg (rO inc) (hg i j)

section Bundled

variable (π : X ⟶ Spec (.of A))

/-- An m-twisted section over U with a specified base morphism. -/
@[ext] structure twistObj (π : X ⟶ Spec (.of A))
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (m : ℕ) (U : X.Opens) : Type u where
  /-- Coefficients in the coordinate frames. -/
  val : ∀ i, Γ(X, U ⊓ pullbackChart φ i)
  /-- Agreement on pairwise intersections. -/
  compat : TwistCompat φ m U val

/-- Forget the base morphism when computing sums in a fixed module. -/
def twistObj.equivSections (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule
  (Fin (N + 1)) A)) (m : ℕ) (U : X.Opens) :
    twistObj π φ m U ≃ twistSections φ m U where
  toFun x := ⟨x.val, x.compat⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance twistObj.addCommGroup (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (m : ℕ) (U : X.Opens) : AddCommGroup
  (twistObj π φ m U) :=
  (twistObj.equivSections π φ m U).addCommGroup

theorem twistObj.val_injective {π : X ⟶ Spec (.of A)} {φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)} {m : ℕ} {U : X.Opens} :
    Function.Injective (twistObj.val (π := π) (φ := φ) (m := m) (U := U)) :=
  fun _ _ h => twistObj.ext h

@[simp] theorem twistObj.add_val {π : X ⟶ Spec (.of A)} {φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)} {m : ℕ} {U : X.Opens}
    (g g' : twistObj π φ m U) : (g + g').val = g.val + g'.val := rfl

@[simp] theorem twistObj.zero_val {π : X ⟶ Spec (.of A)} {φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)} {m : ℕ} {U : X.Opens} :
    (0 : twistObj π φ m U).val = 0 := rfl

instance twistObj.moduleSections (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (m : ℕ) (U : X.Opens) : Module Γ(X, U)
  (twistObj π φ m U) := by
  let : ∀ i, Module Γ(X, U) (Γ(X, U ⊓ pullbackChart φ i) : Type u) :=
    fun i => Module.compHom _ (rO (inf_le_left : U ⊓ pullbackChart φ i ≤ U))
  let : SMul Γ(X, U) (twistObj π φ m U) :=
    ⟨fun a g => ⟨_, smul_mem_twistSections φ a g.compat⟩⟩
  let c : twistObj π φ m U →+ (∀ i, Γ(X, U ⊓ pullbackChart φ i)) :=
    ⟨⟨twistObj.val, rfl⟩, fun _ _ => rfl⟩
  exact Function.Injective.module Γ(X, U) c twistObj.val_injective (fun _ _ => rfl)

@[simp] theorem twistObj.smul_val {π : X ⟶ Spec (.of A)} {φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)} {m : ℕ} {U : X.Opens} (a : Γ(X, U)) (g :
  twistObj π φ m U) (i : Fin (N + 1)) :
    (a • g).val i = rO inf_le_left a * g.val i := rfl

instance twistObj.module (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule
  (Fin (N + 1)) A)) (m : ℕ) (U : X.Opens) : Module A (twistObj π φ m U) :=
  Module.compHom _ (Scheme.TwoAffineOpenCover.algebraOfHom π U).algebraMap

theorem twistObj.algebraMap_smul {π : X ⟶ Spec (.of A)} {φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)} {m : ℕ} {U : X.Opens} (r : A) (g : twistObj
  π φ m U) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    r • g = algebraMap A (Γ(X, U) : Type u) r • g := by rfl

theorem baseAction {m : ℕ} {U : X.Opens} (r : A) (x : twistObj π φ m U)
    (i : Fin (N + 1)) :
    (r • x).val i = (Scheme.TwoAffineOpenCover.algebraOfHom π _).algebraMap r * x.val i :=
  congrArg (· * x.val i) (restrictFun_algebraMap' π inf_le_left r)

/-- Restrict each coordinate along the inclusion on its chart. -/
def twistRes (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1))
  A)) (m : ℕ) {U U' : X.Opens} (h : U ≤ U') : twistObj π φ m U' →ₗ[A] twistObj π φ m U :=
  { toFun := fun x => ⟨_, res_mem_twistSections φ h x.compat⟩
    map_add' := fun x y => twistObj.ext (_root_.funext fun i =>
      map_add (rO (inf_le_inf_right (pullbackChart φ i) h)) (x.val i) (y.val i))
    map_smul' := fun r x => by
      refine twistObj.ext (_root_.funext fun i => ?_)
      change rO (inf_le_inf_right _ h) ((r • x).val i) =
        (r • (⟨_, res_mem_twistSections φ h x.compat⟩ : twistObj π φ m U)).val i
      rw [baseAction, baseAction, map_mul, restrictFun_algebraMap'] }

/-- The presheaf whose restrictions are computed in the coordinate frames. -/
def twist (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1))
  A)) (m : ℕ) : OModulePresheaf π where
  obj := twistObj π φ m
  addCommGroup _ := inferInstance
  module _ := inferInstance
  moduleSections _ := inferInstance
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    refine ⟨fun r a x => ?_⟩
    rw [Algebra.smul_def, mul_smul]
    rfl
  res := fun h => twistRes π φ m h
  res_smul h a x := by
    refine twistObj.ext (_root_.funext fun i => ?_)
    change rO (inf_le_inf_right _ h) ((a • x).val i) =
      (rO h a • twistRes π φ m h x).val i
    rw [twistObj.smul_val, twistObj.smul_val, map_mul, rO_rO,
      rO_rO]
    rfl
  res_refl _ := LinearMap.ext fun x =>
    twistObj.ext (_root_.funext fun i => rO_refl (x.val i))
  res_comp h k := LinearMap.ext fun x => twistObj.ext (_root_.funext fun i =>
    (rO_rO (inf_le_inf_right (pullbackChart φ i) k)
      (inf_le_inf_right (pullbackChart φ i) h) (x.val i)).symm)

theorem twist_obj (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N
  + 1)) A)) (m : ℕ) (U : X.Opens) : (twist π φ m).obj U = twistObj π φ m U := rfl

@[simp] theorem twist_res_val {π : X ⟶ Spec (.of A)} {φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)} {m : ℕ}
    {U U' : X.Opens} (h : U ≤ U') (g : twistObj π φ m U') (i : Fin (N + 1)) :
    ((twist π φ m).res h g).val i = rO (inf_le_inf_right (pullbackChart φ i) h) (g.val i)
      := rfl

@[simp] theorem twist_smul_val {π : X ⟶ Spec (.of A)} {φ : X ⟶ Proj
  (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)} {m : ℕ}
    {U : X.Opens} (a : Γ(X, U)) (g : (twist π φ m).obj U) (i : Fin (N + 1)) :
    (a • g : twistObj π φ m U).val i = rO inf_le_left a * (g : twistObj π φ m U).val i :=
      rfl

end Bundled

local notation "𝒫" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A
local notation "𝕏" => (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) A)

/-- Simultaneous domain for division by either of two coordinates. -/
def pullbackOverlap (i j : Fin (N + 1)) : X.Opens :=
  φ ⁻¹ᵁ Proj.basicOpen 𝒫 (𝕏 i * 𝕏 j)

theorem pullbackOverlap_eq_inf (i i' : Fin (N + 1)) : pullbackOverlap φ i i' = pullbackChart φ i ⊓
  pullbackChart φ i' := by
  simp only [pullbackOverlap, pullbackChart, standardOpen, Proj.basicOpen_mul,
    Scheme.Hom.preimage_inf]

theorem pullbackOverlap_le_left (i i' : Fin (N + 1)) : pullbackOverlap φ i i' ≤ pullbackChart φ i
  := by
  exact (pullbackOverlap_eq_inf φ i i').le.trans inf_le_left

theorem pullbackOverlap_le_right (i i' : Fin (N + 1)) : pullbackOverlap φ i i' ≤ pullbackChart φ
  i' := by
  exact (pullbackOverlap_eq_inf φ i i').le.trans inf_le_right

private theorem frameRestrict (i k : Fin (N + 1)) {V : (Proj 𝒫).Opens}
    (h : V ≤ standardOpen A N i) :
    rO (φ.preimage_mono h) (frameUnit φ i k) =
      (φ.app V).hom (rO h (coordinateRatioSection A N i k)) :=
  (congrArg (fun ψ => ψ.hom (coordinateRatioSection A N i k))
    (φ.naturality (homOfLE h).op)).symm

private theorem frameOnProduct (i j k : Fin (N + 1))
    {z : MvPolynomial (Fin (N + 1)) A} (e : z = 𝕏 i * 𝕏 j)
    (h : Proj.basicOpen 𝒫 z ≤ standardOpen A N i) :
    rO (φ.preimage_mono h) (frameUnit φ i k) =
      (φ.app (Proj.basicOpen 𝒫 z)).hom
        ((Proj.awayToSection 𝒫 z).hom
          (awayMap 𝒫 (X_mem_one A N j) e (ratio A N i k))) := by
  rw [frameRestrict φ i k h]
  refine congrArg (φ.app (Proj.basicOpen 𝒫 z)).hom ?_
  exact (congrArg (fun ψ => ψ.hom (ratio A N i k))
    (Proj.awayMap_awayToSection 𝒫 (X_mem_one A N j) e)).symm

theorem restrictFun_frameUnit_left (i i' k : Fin (N + 1)) :
    rO (pullbackOverlap_le_left φ i i') (frameUnit φ i k)
      = (φ.app (Proj.basicOpen _ (MvPolynomial.X i * MvPolynomial.X i'))).hom
          ((Proj.awayToSection _ (MvPolynomial.X i * MvPolynomial.X i')).hom
            (awayMap _ (X_mem_one A N i') rfl (ratio A N i k))) := by
  exact frameOnProduct φ i i' k (z := 𝕏 i * 𝕏 i') rfl
    (by rw [Proj.basicOpen_mul]; exact inf_le_left)

theorem restrictFun_frameUnit_right (i i' k : Fin (N + 1)) :
    rO (pullbackOverlap_le_right φ i i') (frameUnit φ i' k)
      = (φ.app (Proj.basicOpen _ (MvPolynomial.X i * MvPolynomial.X i'))).hom
          ((Proj.awayToSection _ (MvPolynomial.X i * MvPolynomial.X i')).hom
            (awayMap _ (X_mem_one A N i) (mul_comm (MvPolynomial.X i) (MvPolynomial.X i') :
              (MvPolynomial.X i * MvPolynomial.X i' : MvPolynomial (Fin (N + 1)) A) =
                MvPolynomial.X i' * MvPolynomial.X i)
              (ratio A N i' k))) := by
  exact frameOnProduct φ i' i k (mul_comm (𝕏 i) (𝕏 i'))
    (by rw [Proj.basicOpen_mul]; exact inf_le_right)

theorem frameUnit_cocycle (i i' j : Fin (N + 1)) :
    rO (pullbackOverlap_le_left φ i i') (frameUnit φ i i') * rO
      (pullbackOverlap_le_right φ i i') (frameUnit φ i' j)
      = rO (pullbackOverlap_le_left φ i i') (frameUnit φ i j) := by
  let V := Proj.basicOpen 𝒫 (𝕏 i * 𝕏 i')
  have L : V ≤ standardOpen A N i := by
    unfold V
    rw [Proj.basicOpen_mul]
    exact inf_le_left
  have R : V ≤ standardOpen A N i' := by
    unfold V
    rw [Proj.basicOpen_mul]
    exact inf_le_right
  exact (congrArg₂ (· * ·) (frameRestrict φ i i' L) (frameRestrict φ i' j R)).trans
    (((map_mul (φ.app V).hom _ _).symm.trans
      (congrArg (φ.app V).hom (coordinateRatioSection_mul A N i i' j L R))).trans
        (frameRestrict φ i j L).symm)

theorem frameUnit_self (i : Fin (N + 1)) : frameUnit φ i i = 1 := by
  exact (congrArg (φ.app (standardOpen A N i)).hom
    (coordinateRatioSection_self A N i)).trans (map_one _)

theorem isAffineOpen_pullbackChart [IsAffineHom φ] (i : Fin (N + 1)) : IsAffineOpen (pullbackChart
  φ i) :=
  (stdCoverPullback φ).isAffineOpen ⟨i⟩

theorem isAffineOpen_pullbackOverlap [IsAffineHom φ] (i i' : Fin (N + 1)) : IsAffineOpen
  (pullbackOverlap φ i i') :=
  (Proj.isAffineOpen_basicOpen 𝒫 _
    (SetLike.mul_mem_graded (X_mem_one A N i) (X_mem_one A N i')) (by decide)).preimage φ

/-- All degrees of chartwise functions, before imposing the support condition. -/
def twistFam (_π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj 𝒫) : Type u :=
  ℤ → ∀ i, Γ(X, ⊤ ⊓ pullbackChart φ i)

instance twistFam.addCommGroup (π : X ⟶ Spec (.of A)) : AddCommGroup (twistFam π φ) := by
  unfold twistFam
  infer_instance

/-- Scalars on an open via the map to the affine base. -/
@[reducible] def moduleOfHom (π : X ⟶ Spec (.of A)) (W : X.Opens) : Module A (Γ(X, W) : Type u) :=
  (Scheme.TwoAffineOpenCover.algebraOfHom π W).toModule

instance twistFam.module (π : X ⟶ Spec (.of A)) : Module A (twistFam π φ) := by
  let : ∀ i, Module A (Γ(X, ⊤ ⊓ pullbackChart φ i) : Type u) := fun _ => moduleOfHom π _
  unfold twistFam
  infer_instance

theorem twistFam.smul_apply (π : X ⟶ Spec (.of A)) (r : A) (f : twistFam π φ) (d : ℤ) (i : Fin (N
  + 1)) :
    (r • f) d i = (Scheme.TwoAffineOpenCover.algebraOfHom π ((⊤ : X.Opens) ⊓ pullbackChart φ
      i)).algebraMap r * f d i := rfl

/-- Support and descent conditions for one homogeneous piece. -/
def twistGrade (π : X ⟶ Spec (.of A)) (d : ℤ) : Submodule A (twistFam π φ) where
  carrier := {f | (∀ e, e ≠ d → f e = 0) ∧ (d < 0 → f d = 0) ∧
    (0 ≤ d → f d ∈ twistSections φ d.toNat ⊤)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => AddSubgroup.zero_mem _⟩
  add_mem' := by
    intro f g hf hg
    have vanish (e : ℤ) (h : f e = 0) (k : g e = 0) : (f + g) e = 0 :=
      (congrArg₂ (· + ·) h k).trans (add_zero _)
    exact ⟨fun e h => vanish e (hf.1 e h) (hg.1 e h),
      fun h => vanish d (hf.2.1 h) (hg.2.1 h),
      fun h => (twistSections φ _ _).add_mem (hf.2.2 h) (hg.2.2 h)⟩
  smul_mem' := by
    intro r f hf
    have vanish (e : ℤ) (h : f e = 0) : (r • f) e = 0 := by
      funext i
      simp only [twistFam.smul_apply, h, Pi.zero_apply, mul_zero]
    refine ⟨fun e h => vanish e (hf.1 e h), fun h => vanish d (hf.2.1 h), fun h => ?_⟩
    have eq : (r • f) d = fun i =>
        rO (inf_le_left : ⊤ ⊓ pullbackChart φ i ≤ ⊤)
          ((Scheme.TwoAffineOpenCover.algebraOfHom π ⊤).algebraMap r) * f d i := by
      funext i
      rw [twistFam.smul_apply, restrictFun_algebraMap']
    rw [eq]
    exact smul_mem_twistSections φ _ (hf.2.2 h)

/-- Shift by one and multiply in each chart by the selected coordinate. -/
def twistXMul (π : X ⟶ Spec (.of A)) (j : Fin (N + 1)) : twistFam π φ →ₗ[A] twistFam π φ where
  toFun f := fun d i => rO inf_le_right (frameUnit φ i j) * f (d - 1) i
  map_add' f g := _root_.funext fun d => _root_.funext fun i =>
    mul_add (rO inf_le_right (frameUnit φ i j)) (f (d - 1) i) (g (d - 1) i)
  map_smul' r f := _root_.funext fun d => _root_.funext fun i =>
    mul_left_comm (rO inf_le_right (frameUnit φ i j))
      ((Scheme.TwoAffineOpenCover.algebraOfHom π _).algebraMap r) (f (d - 1) i)

theorem twistXMul_apply (π : X ⟶ Spec (.of A)) (j : Fin (N + 1)) (f : twistFam π φ) (d : ℤ) (i :
  Fin (N + 1)) :
    twistXMul φ π j f d i = rO inf_le_right (frameUnit φ i j) * f (d - 1) i := rfl

theorem frameUnit_cocycle_top (i i' j : Fin (N + 1)) :
    rO (inf_le_left : ((⊤ : X.Opens) ⊓ pullbackChart φ i) ⊓ pullbackChart φ i' ≤ (⊤ :
      X.Opens) ⊓ pullbackChart φ i)
        (rO inf_le_right (frameUnit φ i j))
      = rO (le_trans inf_le_left inf_le_right : ((⊤ : X.Opens) ⊓ pullbackChart φ i) ⊓
        pullbackChart φ i' ≤ pullbackChart φ i) (frameUnit φ i i')
        * rO (le_inf (le_trans inf_le_left inf_le_left) inf_le_right :
            ((⊤ : X.Opens) ⊓ pullbackChart φ i) ⊓ pullbackChart φ i' ≤ (⊤ : X.Opens) ⊓
              pullbackChart φ i')
          (rO inf_le_right (frameUnit φ i' j)) := by
  have inc : (⊤ : X.Opens) ⊓ pullbackChart φ i ⊓ pullbackChart φ i' ≤
      pullbackOverlap φ i i' := (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
        (pullbackOverlap_eq_inf φ i i').ge
  simpa only [map_mul, rO_rO] using
    congrArg (rO inc) (frameUnit_cocycle φ i i' j).symm

theorem twistXMul_mem (π : X ⟶ Spec (.of A)) (j : Fin (N + 1)) (d : ℤ) (f : twistFam π φ) (hf : f
  ∈ twistGrade φ π d) :
    twistXMul φ π j f ∈ twistGrade φ π (d + 1) := by
  have vanish (e : ℤ) (he : f (e - 1) = 0) : twistXMul φ π j f e = 0 := by
    funext i
    simp only [twistXMul_apply, he, Pi.zero_apply, mul_zero]
  refine ⟨fun e he => vanish e (hf.1 _ (by omega)),
    fun h => vanish (d + 1) (by rw [add_sub_cancel_right]; exact hf.2.1 (by omega)), fun _ => ?_⟩
  by_cases h : d < 0
  · rw [vanish (d + 1) (by rw [add_sub_cancel_right]; exact hf.2.1 h)]
    exact AddSubgroup.zero_mem _
  intro i k
  have step : (d + 1).toNat = d.toNat + 1 := by omega
  simp only [twistXMul_apply, add_sub_cancel_right, step, pow_succ, map_mul]
  rw [hf.2.2 (le_of_not_gt h) i k, frameUnit_cocycle_top]
  ring

theorem twistXMul_comm (π : X ⟶ Spec (.of A)) (j k : Fin (N + 1)) : twistXMul φ π j ∘ₗ twistXMul φ
  π k = twistXMul φ π k ∘ₗ twistXMul φ π j := by
  apply LinearMap.ext
  intro f
  funext d i
  simp only [LinearMap.comp_apply, twistXMul_apply]
  exact mul_left_comm _ _ _

/-- The commuting coordinate operators act on the chartwise graded module. -/
def twistGradedModule (π : X ⟶ Spec (.of A)) : ProjSpaceCech.GradedModule A N where
  M := twistFam π φ
  grade := twistGrade φ π
  xMul := twistXMul φ π
  xMul_comm := twistXMul_comm φ π
  xMul_mem_grade := twistXMul_mem φ π

/-- Read the coordinates at a nonnegative degree. -/
def twistGradeToObj (π : X ⟶ Spec (.of A)) {d : ℤ} (hd : 0 ≤ d) (f : twistFam π φ) (hf : f ∈
  twistGrade φ π d) : twistObj π φ d.toNat ⊤ :=
  ⟨f d, hf.2.2 hd⟩

@[simp] theorem twistGradeToObj_val (π : X ⟶ Spec (.of A)) {d : ℤ} (hd : 0 ≤ d) (f : twistFam π φ)
  (hf : f ∈ twistGrade φ π d) :
    (twistGradeToObj φ π hd f hf).val = f d := rfl

/-- Extension by zero away from degree m. -/
def objToTwistFam (π : X ⟶ Spec (.of A)) (m : ℕ) (g : twistObj π φ m ⊤) : twistFam π φ := fun d =>
  if d = m then g.val else 0

theorem objToTwistFam_mem (π : X ⟶ Spec (.of A)) (m : ℕ) (g : twistObj π φ m ⊤) : objToTwistFam φ
  π m g ∈ twistGrade φ π m := by
  refine ⟨fun _ h => ite_eq_right h, fun h => False.elim (by omega), fun _ => ?_⟩
  change (if (m : ℤ) = m then g.val else 0) ∈ twistSections φ (m : ℤ).toNat ⊤
  rw [ite_eq_left rfl, Int.toNat_natCast]
  exact g.compat

/-- Evaluation on the unique possible support degree. -/
def twistGradeEquiv (π : X ⟶ Spec (.of A)) {d : ℤ} (hd : 0 ≤ d) :
    twistGrade φ π d ≃ₗ[A] twistObj π φ d.toNat ⊤ := by
  let eval : twistGrade φ π d →ₗ[A] twistObj π φ d.toNat ⊤ :=
    { toFun := fun f => twistGradeToObj φ π hd f.val f.property
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => twistObj.ext (_root_.funext fun i =>
        (twistFam.smul_apply φ π r f.val d i).trans
          (baseAction φ π r (twistGradeToObj φ π hd f.val f.property) i).symm) }
  refine LinearEquiv.ofBijective eval ⟨?_, ?_⟩
  · intro x y eq
    apply Subtype.ext
    funext e
    by_cases h : e = d
    · subst e
      exact congrArg twistObj.val eq
    exact (x.property.1 e h).trans (y.property.1 e h).symm
  · intro g
    have mem := objToTwistFam_mem φ π d.toNat g
    rw [Int.toNat_of_nonneg hd] at mem
    refine ⟨⟨_, mem⟩, twistObj.ext ?_⟩
    change (if d = (d.toNat : ℤ) then g.val else 0) = g.val
    exact ite_eq_left (Int.toNat_of_nonneg hd).symm

@[simp] theorem twistGradeEquiv_apply_val (π : X ⟶ Spec (.of A)) {d : ℤ} (hd : 0 ≤ d) (f :
  twistGrade φ π d) :
    (twistGradeEquiv φ π hd f).val = f.val d := rfl

end ProjSpace
end AlgebraicGeometry

end
