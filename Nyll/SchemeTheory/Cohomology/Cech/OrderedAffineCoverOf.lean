/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Finset.Sort
public import StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingCochainGroups
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleDegreeZero
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

/-! # Ordered charts on a specified open

Affine charts determine their inclusions by the union identity.
Use the same ordered complex as for the whole scheme and transport the
degree-zero exact sequence along the Stacks alternating comparison.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Opposite

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

/-- A finite ordered family in the affine basis with prescribed union. -/
structure Scheme.OrderedAffineCoverOf {V : Scheme.{u}} (W : V.Opens)
    extends Scheme.OrderedOpenFamily V where
  /-- Each member is affine. -/
  isAffineOpen : ∀ i, IsAffineOpen (U i)
  /-- The family covers the specified open. -/
  iSup_eq : (⨆ i, U i) = W

namespace Scheme.OrderedAffineCoverOf

variable {W : V.Opens} (K : V.OrderedAffineCoverOf W)

theorem le (i : K.ι) : K.U i ≤ W := (le_iSup K.U i).trans_eq K.iSup_eq

theorem inter_le_base {i : ℕ} (s : K.Idx i) : K.inter s ≤ W := (iInf_le _ 0).trans (K.le _)

end Scheme.OrderedAffineCoverOf

namespace Scheme.OrderedAffineCover

/-- Regard an ordered affine cover of the scheme as a cover of its top open. -/
def toCoverOf (K : V.OrderedAffineCover) : V.OrderedAffineCoverOf ⊤ where
  toOrderedOpenFamily := K.toOrderedOpenFamily
  isAffineOpen := K.isAffineOpen
  iSup_eq := K.iSup_eq_top

@[simp] theorem toCoverOf_U (K : V.OrderedAffineCover) (i : K.ι) : K.toCoverOf.U i = K.U i := rfl

/-- Restrict the family when every resulting intersection is affine. -/
def onOpen (K : V.OrderedAffineCover) (W : V.Opens)
    (ha : ∀ i, IsAffineOpen (K.U i ⊓ W)) : V.OrderedAffineCoverOf W where
  ι := K.ι
  U i := K.U i ⊓ W
  isAffineOpen := ha
  iSup_eq := by
    rw [← iSup_inf_eq, K.iSup_eq_top, top_inf_eq]

/-- On a separated scheme we may restrict to any affine open. -/
def restrict (π : V ⟶ Spec (.of R)) [IsSeparated π] (K : V.OrderedAffineCover) {W : V.Opens}
    (hW : IsAffineOpen W) : V.OrderedAffineCoverOf W :=
  K.onOpen W fun i => AlgebraicGeometry.isAffineOpen_inf_of_isSeparated π (K.isAffineOpen i) hW

@[simp] theorem restrict_U (π : V ⟶ Spec (.of R)) [IsSeparated π] (K : V.OrderedAffineCover) {W
    : V.Opens}
    (hW : IsAffineOpen W) (i : K.ι) : (K.restrict π hW).U i = K.U i ⊓ W := rfl

end Scheme.OrderedAffineCover

namespace Scheme.OrderedAffineCoverOf

variable (π : V ⟶ Spec (.of R)) {W : V.Opens} (K : V.OrderedAffineCoverOf W)

/-- The base-ring module structure on sections supplied by the structural morphism. -/
@[reducible] def moduleSections : ∀ O : V.Opens, Module R Γ(V, O) :=
  (OModulePresheaf.unit π).module

/-- Cech cochains of the structure sheaf on the selected intersections of the cover. -/
abbrev cochain (i : ℕ) : Type u := ∀ s : K.Idx i, Γ(V, K.inter s)

/-- The base-linear restriction map on structure-sheaf sections. -/
def res {O O' : V.Opens} (h : O ≤ O') :
    let := moduleSections π
    (Γ(V, O') : Type u) →ₗ[R] (Γ(V, O) : Type u) :=
  (OModulePresheaf.unit π).res h

theorem res_apply {O O' : V.Opens} (h : O ≤ O') (x : Γ(V, O')) :
    res π h x = (V.presheaf.map (homOfLE h).op).hom x := rfl

/-- Restriction along an equality of opens is a linear equivalence on sections. -/
def resEquivOfEq {O O' : V.Opens} (h : O = O') :
    let := moduleSections π
    (Γ(V, O') : Type u) ≃ₗ[R] (Γ(V, O) : Type u) :=
  let := moduleSections π
  let F := OModulePresheaf.unit π
  LinearEquiv.ofLinearMap (F.res h.le) (F.res h.ge)
    ((F.res_comp h.le h.ge).symm.trans (F.res_refl O))
    ((F.res_comp h.ge h.le).symm.trans (F.res_refl O'))

/-- The alternating sum of face restriction maps defining the Cech differential. -/
def d (i : ℕ) :
    let := moduleSections π
    K.cochain i →ₗ[R] K.cochain (i + 1) :=
  (OModulePresheaf.unit π).orderedD K.U i

theorem d_apply (i : ℕ) (f : K.cochain i) (s : K.Idx (i + 1)) :
    let := moduleSections π
    K.d π i f s = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (V.presheaf.map (homOfLE (CechCochains.inter_le_omit K.U s.val j)).op).hom (f (K.face s j)) :=
        rfl

/-- The augmentation sending a section on the covered open to its restrictions on the cover. -/
def aug :
    let := moduleSections π
    (Γ(V, W) : Type u) →ₗ[R] K.cochain 0 :=
  let := moduleSections π
  let F : V.Modules := SheafOfModules.unit V.ringCatSheaf
  let := Stacks.Cech.cochainModule π K.U F 0
  let := Stacks.Cech.ordCochainModule π K.U F 0
  (Stacks.Cech.ordLinearEquiv π K.U F 0).toLinearMap.comp
    (Stacks.Cech.sectionsToAlternatingₗ π K.U F (W := W) K.le)

theorem aug_apply (w : Γ(V, W)) (s : K.Idx 0) :
    let := moduleSections π
    K.aug π w s = (V.presheaf.map (homOfLE (K.inter_le_base s)).op).hom w := rfl

private theorem augmentation_exact_and_injective :
    let := moduleSections π
    Function.Injective (K.aug π) ∧ LinearMap.ker (K.d π 0) = LinearMap.range (K.aug π) := by
  let := moduleSections π
  let F : V.Modules := SheafOfModules.unit V.ringCatSheaf
  let := Stacks.Cech.cochainModule π K.U F 0
  let := Stacks.Cech.cochainModule π K.U F 1
  let := Stacks.Cech.ordCochainModule π K.U F 0
  let := Stacks.Cech.ordCochainModule π K.U F 1
  let := Stacks.Cech.sectionsModule π F W
  let := moduleSections π W
  let r := Stacks.Cech.sectionsToAlternatingₗ π K.U F (W := W) K.le
  let δ := Stacks.Cech.alternatingCechModuleD π K.U F 0
  let e₀ := Stacks.Cech.ordLinearEquiv π K.U F 0
  let e₁ := Stacks.Cech.ordLinearEquiv π K.U F 1
  have hAug (x : Γ(V, W)) : e₀ (r x) = K.aug π x := rfl
  have hComm (t : Stacks.Cech.alternatingSubmodule π K.U F 0) :
      K.d π 0 (e₀ t) = e₁ (δ t) := by
    funext s
    erw [K.d_apply]
  have hInj : Function.Injective r :=
    Stacks.Cech.sectionsToAlternatingₗ_injective π K.U F K.le K.iSup_eq.ge
  have hRange : LinearMap.range r = LinearMap.ker δ :=
    Stacks.Cech.range_sectionsToAlternatingₗ π K.U F K.le K.iSup_eq.ge
  have hδ : Function.Exact r δ := LinearMap.exact_iff.mpr hRange.symm
  have hExact : Function.Exact (K.aug π) (K.d π 0) :=
    Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl (Γ(V, W) : Type u))
      e₀.toAddEquiv e₁.toAddEquiv
      (f₁₂ := r.toAddMonoidHom) (f₂₃ := δ.toAddMonoidHom)
      (g₁₂ := (K.aug π).toAddMonoidHom) (g₂₃ := (K.d π 0).toAddMonoidHom)
      (AddMonoidHom.ext fun x => (hAug x).symm) (AddMonoidHom.ext hComm)
      hδ
  exact ⟨fun x y hxy => hInj (e₀.injective (by rw [hAug x, hAug y, hxy])),
    LinearMap.exact_iff.mp hExact⟩

/-- The cover determines every section of the covered open. -/
theorem aug_injective : let := moduleSections π; Function.Injective (K.aug π) :=
  (K.augmentation_exact_and_injective π).1

/-- Every degree-zero cocycle comes from a section of the covered open. -/
theorem ker_d_zero_eq_range_aug :
    let := moduleSections π
    LinearMap.ker (K.d π 0) = LinearMap.range (K.aug π) :=
  (K.augmentation_exact_and_injective π).2

/-- The degree-zero Cech cohomology, represented by the kernel of the first differential. -/
abbrev H0 : Type u :=
  let := moduleSections π
  LinearMap.ker (K.d π 0)

/-- Positive Cech cohomology as cocycles modulo the image of the preceding differential. -/
abbrev HSucc (i : ℕ) : Type u :=
  let := moduleSections π
  LinearCech.Next (K.d π) i

end Scheme.OrderedAffineCoverOf

end AlgebraicGeometry

end
