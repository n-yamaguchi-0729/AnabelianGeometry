/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverKernel

/-! # Arithmetic primary quotients of preimages of open subgroups -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) (q : P →ₜ* Q) (hq : ∀ x, ρ (q x) = π x)
  (W : OpenSubgroup Q)

local notation "C" => OpenSubgroup.toSubgroup W
local notation "B" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom q) C
local notation "πB" => ContinuousMonoidHom.comp π (ContinuousMonoidHom.subtype B)
local notation "ρC" => ContinuousMonoidHom.comp ρ (ContinuousMonoidHom.subtype C)
local notation "f" => ContinuousMonoidHom.restrictPreimage q C
local notation "H" => OpenSubgroup.comap (Subgroup.subtype ρ.toMonoidHom.ker)
  continuous_subtype_val W
local notation "h" => arithmeticPrimaryGeometricMap π ρ q hq
local notation "V" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom h)
  (OpenSubgroup.toSubgroup H)

private def originalCoverKernelCoordinate : (πB).toMonoidHom.ker ≃ₜ* V :=
  arithmeticCoverKernelEquiv π.toMonoidHom (πB).toMonoidHom B
    (ContinuousMulEquiv.refl B) (fun _ => Iff.rfl)

private def imageCoverKernelCoordinate : (ρC).toMonoidHom.ker ≃ₜ* (H).toSubgroup :=
  arithmeticCoverKernelEquiv ρ.toMonoidHom (ρC).toMonoidHom C
    (ContinuousMulEquiv.refl C) (fun _ => Iff.rfl)

variable [CompactSpace π.toMonoidHom.ker] [CompactSpace P] [CompactSpace Q] [T1Space Γ]

local instance originalCover_compact : CompactSpace B :=
  (W.isClosed.preimage q.continuous).isClosedEmbedding_subtypeVal.compactSpace

local instance imageCover_compact : CompactSpace C :=
  W.isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance geometricPreimage_compact : CompactSpace V :=
  ((H).isClosed.preimage (h).continuous).isClosedEmbedding_subtypeVal.compactSpace

local instance originalCoverKernel_compact : CompactSpace (πB).toMonoidHom.ker :=
  ContinuousMonoidHom.compactSpace_ker πB

local instance imageCoverKernel_compact : CompactSpace (ρC).toMonoidHom.ker :=
  ContinuousMonoidHom.compactSpace_ker ρC

variable (p : ℕ) [Fact p.Prime]

/-- The comparison between open arithmetic subgroups acts on the geometric
primary abelianizations by the restricted geometric map in section coordinates. -/
theorem preimageCoverPrimaryGeometricMap_injective
    (hinj : Function.Injective (AbelianProPQuotient.map p
      (ContinuousMonoidHom.restrictPreimage h (H).toSubgroup))) :
    Function.Injective (AbelianProPQuotient.map p
      (arithmeticPrimaryGeometricMap πB ρC f (fun x => hq x.val))) := by
  let g := arithmeticPrimaryGeometricMap πB ρC f (fun x => hq x.val)
  let r := ContinuousMonoidHom.restrictPreimage h (H).toSubgroup
  let e := ContinuousMonoidHom.toContinuousMonoidHom (originalCoverKernelCoordinate π ρ q hq W)
  let e' := ContinuousMonoidHom.toContinuousMonoidHom (imageCoverKernelCoordinate ρ W)
  have hcmp (x : AbelianProPQuotient p (πB).toMonoidHom.ker) :
      AbelianProPQuotient.map p r (AbelianProPQuotient.map p e x) =
        AbelianProPQuotient.map p e' (AbelianProPQuotient.map p g x) := by
    obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p _ x
    rfl
  have he : Function.Injective (AbelianProPQuotient.map p e) := by
    let E := originalCoverKernelCoordinate π ρ q hq W
    have hinv (x : AbelianProPQuotient p (πB).toMonoidHom.ker) :
        AbelianProPQuotient.map p (ContinuousMonoidHom.toContinuousMonoidHom E.symm)
          (AbelianProPQuotient.map p e x) = x := by
      obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p _ x
      exact congrArg (AbelianProPQuotient.mk p (πB).toMonoidHom.ker) (E.symm_apply_apply d)
    exact Function.LeftInverse.injective hinv
  intro x y hxy
  apply he
  apply hinj
  rw [hcmp, hcmp]
  exact congrArg (AbelianProPQuotient.map p e') hxy

variable [T2Space P] [TotallyDisconnectedSpace P] [T2Space Q]

/-- A marked quotient retaining the cover's geometric primary abelianization
retains its arithmetic primary quotient. -/
def preimageCoverArithmeticPrimaryEquiv (hq' : Function.Surjective q)
    (hinj : Function.Injective (AbelianProPQuotient.map p
      (ContinuousMonoidHom.restrictPreimage h (H).toSubgroup))) :
    ArithmeticPrimaryQuotient p (πB).toMonoidHom.ker ≃ₜ*
      ArithmeticPrimaryQuotient p (ρC).toMonoidHom.ker :=
  retainedArithmeticPrimaryEquiv p πB ρC f
    (ContinuousMonoidHom.restrictPreimage_surjective q hq' C) (fun x => hq x.val)
    (ker_le_arithmeticPrimaryKernel_of_injective_geometricMap p πB ρC f (fun x => hq x.val)
      (preimageCoverPrimaryGeometricMap_injective π ρ q hq W p hinj))

/-- The comparison uses the marked quotient itself on cover representatives. -/
theorem preimageCoverArithmeticPrimaryEquiv_apply_mk (hq' : Function.Surjective q)
    (hinj : Function.Injective (AbelianProPQuotient.map p
      (ContinuousMonoidHom.restrictPreimage h (H).toSubgroup))) (x : B) :
    preimageCoverArithmeticPrimaryEquiv π ρ q hq W p hq' hinj
        (arithmeticPrimaryMk p (πB).toMonoidHom.ker x) =
      arithmeticPrimaryMk p (ρC).toMonoidHom.ker (f x) := rfl

/-- The retained comparison identifies the arithmetic labels on the original
and mixed cover. -/
theorem preimageCoverArithmeticPrimaryEquiv_over (hq' : Function.Surjective q)
    (hinj : Function.Injective (AbelianProPQuotient.map p
      (ContinuousMonoidHom.restrictPreimage h (H).toSubgroup)))
    (x : ArithmeticPrimaryQuotient p (πB).toMonoidHom.ker) :
    arithmeticPrimaryProjection p ρC (preimageCoverArithmeticPrimaryEquiv π ρ q hq W p hq' hinj x) =
      arithmeticPrimaryProjection p πB x :=
  retainedArithmeticPrimaryEquiv_over_base p πB ρC f
    (ContinuousMonoidHom.restrictPreimage_surjective q hq' C) (fun x => hq x.val) _ x

section Inclusion

variable (U : OpenSubgroup Q) (hWU : W ≤ U)

local notation "C₂" => OpenSubgroup.toSubgroup U
local notation "B₂" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom q) C₂
local notation "πB₂" => ContinuousMonoidHom.comp π (ContinuousMonoidHom.subtype B₂)
local notation "ρC₂" => ContinuousMonoidHom.comp ρ (ContinuousMonoidHom.subtype C₂)
local notation "f₂" => ContinuousMonoidHom.restrictPreimage q C₂
local notation "H₂" => OpenSubgroup.comap (Subgroup.subtype ρ.toMonoidHom.ker)
  continuous_subtype_val U

/-- The inclusion between the two preimages of nested open subgroups. -/
def originalOpenCoverInclusion : B →ₜ* B₂ :=
  ⟨Subgroup.inclusion (Subgroup.comap_mono hWU), continuous_subtype_val.subtype_mk _⟩

/-- The inclusion of the two nested open subgroups themselves. -/
def imageOpenCoverInclusion : C →ₜ* C₂ :=
  ⟨Subgroup.inclusion hWU, continuous_subtype_val.subtype_mk _⟩

/-- The original finite covering inclusion yields the vertical comparison
on arithmetic primary quotients before taking the mixed quotient. -/
def arithmeticPrimaryOpenCoverInclusion :
    ArithmeticPrimaryQuotient p (πB).toMonoidHom.ker →ₜ*
      ArithmeticPrimaryQuotient p (πB₂).toMonoidHom.ker :=
  arithmeticPrimaryMap p πB πB₂ (originalOpenCoverInclusion q W U hWU) (fun _ => rfl)

/-- The inclusion of mixed open subgroups yields the corresponding vertical
comparison on the arithmetic primary quotients of the mixed groups. -/
def arithmeticPrimaryOpenImageInclusion :
    ArithmeticPrimaryQuotient p (ρC).toMonoidHom.ker →ₜ*
      ArithmeticPrimaryQuotient p (ρC₂).toMonoidHom.ker :=
  arithmeticPrimaryMap p ρC ρC₂ (imageOpenCoverInclusion W U hWU) (fun _ => rfl)

omit [CompactSpace π.toMonoidHom.ker] [CompactSpace Q] [T2Space P]
  [TotallyDisconnectedSpace P] [T2Space Q] in
/-- The vertical original-cover map acts on the same subgroup representative. -/
theorem arithmeticPrimaryOpenCoverInclusion_apply_mk (z : B) :
    arithmeticPrimaryOpenCoverInclusion π q W p U hWU
        (arithmeticPrimaryMk p (πB).toMonoidHom.ker z) =
      arithmeticPrimaryMk p (πB₂).toMonoidHom.ker (originalOpenCoverInclusion q W U hWU z) :=
  arithmeticPrimaryMap_apply_mk p πB πB₂ (originalOpenCoverInclusion q W U hWU) (fun _ => rfl) z

omit [T2Space Q] in
/-- The vertical mixed-cover map acts on the same subgroup representative. -/
theorem arithmeticPrimaryOpenImageInclusion_apply_mk (z : C) :
    arithmeticPrimaryOpenImageInclusion ρ W p U hWU
        (arithmeticPrimaryMk p (ρC).toMonoidHom.ker z) =
      arithmeticPrimaryMk p (ρC₂).toMonoidHom.ker (imageOpenCoverInclusion W U hWU z) :=
  arithmeticPrimaryMap_apply_mk p ρC ρC₂ (imageOpenCoverInclusion W U hWU) (fun _ => rfl) z

/-- Both arithmetic primary comparisons commute with literal inclusions of
original covering subgroups and the corresponding mixed subgroups. -/
theorem preimageCoverArithmeticPrimaryEquiv_inclusion (hq' : Function.Surjective q)
    (hinj : Function.Injective (AbelianProPQuotient.map p
      (ContinuousMonoidHom.restrictPreimage h (H).toSubgroup)))
    (hinj₂ : Function.Injective (AbelianProPQuotient.map p
      (ContinuousMonoidHom.restrictPreimage h (H₂).toSubgroup))) :
    (ContinuousMonoidHom.toContinuousMonoidHom (preimageCoverArithmeticPrimaryEquiv
      π ρ q hq U p hq' hinj₂)).comp (arithmeticPrimaryOpenCoverInclusion π q W p U hWU) =
      (arithmeticPrimaryOpenImageInclusion ρ W p U hWU).comp
        (ContinuousMonoidHom.toContinuousMonoidHom (preimageCoverArithmeticPrimaryEquiv
          π ρ q hq W p hq' hinj)) := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticPrimaryKernel p (πB).toMonoidHom.ker) x
  change preimageCoverArithmeticPrimaryEquiv π ρ q hq U p hq' hinj₂
      (arithmeticPrimaryOpenCoverInclusion π q W p U hWU
        (arithmeticPrimaryMk p (πB).toMonoidHom.ker z)) =
    arithmeticPrimaryOpenImageInclusion ρ W p U hWU
      (preimageCoverArithmeticPrimaryEquiv π ρ q hq W p hq' hinj
        (arithmeticPrimaryMk p (πB).toMonoidHom.ker z))
  rw [arithmeticPrimaryOpenCoverInclusion_apply_mk, preimageCoverArithmeticPrimaryEquiv_apply_mk,
    preimageCoverArithmeticPrimaryEquiv_apply_mk, arithmeticPrimaryOpenImageInclusion_apply_mk]
  rfl

end Inclusion

end ProCGroups.Abelian
