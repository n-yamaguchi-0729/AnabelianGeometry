/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProPQuotient

/-!
# The geometric kernel of the actual arithmetic metabelian quotient

The original maximal geometric metabelian quotient embeds with exactly the kernel of the
retained arithmetic projection as its image. This also identifies the geometric kernel after
the genuine pro-p reduction, so later center and rigidity arguments concern the original
curve quotient.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- A continuous group equivalence induces an equivalence of the actual solvable quotients. -/
def topMaxSolvQuotCongr
    {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (n : ℕ) : MaxSolvQuot G n ≃ₜ* MaxSolvQuot H n := by
  let f := topMaxSolvQuotMap (ContinuousMonoidHom.toContinuousMonoidHom e) n
  let g := topMaxSolvQuotMap (ContinuousMonoidHom.toContinuousMonoidHom e.symm) n
  apply ContinuousMulEquiv.ofHomInv f g
  · intro q
    obtain ⟨x, rfl⟩ := continuousToMaxSolvQuot_surjective G n q
    change toMaxSolvQuot G n (e.symm (e x)) = toMaxSolvQuot G n x
    rw [e.symm_apply_apply]
  · intro q
    obtain ⟨x, rfl⟩ := continuousToMaxSolvQuot_surjective H n q
    change toMaxSolvQuot H n (e (e.symm x)) = toMaxSolvQuot H n x
    rw [e.apply_symm_apply]

end ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable (D : Subgroup P) [D.Normal]

/-- The original geometric subgroup maps to the arithmetic metabelian quotient. -/
def arithmeticMetabelianGeometricInclusion : D →ₜ* ArithmeticMetabelianQuotient D :=
  (arithmeticMetabelianMk D).comp
    { toMonoidHom := D.subtype
      continuous_toFun := continuous_subtype_val }

/-- Restriction of arithmetic metabelianization kills exactly the second geometric derived group. -/
theorem arithmeticMetabelianGeometricInclusion_ker :
    (arithmeticMetabelianGeometricInclusion D).toMonoidHom.ker = topDerivedTop D 2 := by
  ext d
  change ((d : P) : P ⧸ arithmeticSecondDerived D) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨e, he, hed⟩
    exact (Subtype.ext hed : e = d) ▸ he
  · intro hd
    exact ⟨d, hd, rfl⟩

/-- The actual geometric metabelian quotient embeds in the arithmetic quotient. -/
def arithmeticMetabelianGeometricMap :
    MaxSolvQuot D 2 →ₜ* ArithmeticMetabelianQuotient D :=
  QuotientGroup.liftₜ _ (arithmeticMetabelianGeometricInclusion D)
    (arithmeticMetabelianGeometricInclusion_ker D).symm.le

/-- The map into the arithmetic quotient loses no further geometric information. -/
theorem arithmeticMetabelianGeometricMap_injective :
    Function.Injective (arithmeticMetabelianGeometricMap D) := by
  apply (QuotientGroup.injective_lift_iff _
    (arithmeticMetabelianGeometricInclusion D).toMonoidHom
    (arithmeticMetabelianGeometricInclusion_ker D).symm.le).mpr
  exact (arithmeticMetabelianGeometricInclusion_ker D).symm

/-- The geometric image is the image of the original geometric subgroup. -/
theorem arithmeticMetabelianGeometricMap_range :
    (arithmeticMetabelianGeometricMap D).toMonoidHom.range =
      D.map (arithmeticMetabelianMk D).toMonoidHom := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨d, rfl⟩ := continuousToMaxSolvQuot_surjective D 2 q
    exact ⟨d.val, d.property, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨toMaxSolvQuot D 2 ⟨d, hd⟩, rfl⟩

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- The retained marked projection has precisely the original geometric metabelian image. -/
theorem arithmeticMetabelianGeometricMap_range_eq_ker (π : P →ₜ* Γ) :
    (arithmeticMetabelianGeometricMap π.toMonoidHom.ker).toMonoidHom.range =
      (arithmeticMetabelianProjection π).toMonoidHom.ker := by
  rw [arithmeticMetabelianGeometricMap_range]
  exact (QuotientGroup.ker_lift (arithmeticSecondDerived π.toMonoidHom.ker)
    π.toMonoidHom (arithmeticSecondDerived_le π.toMonoidHom.ker)).symm

/-- The geometric kernel is topologically the actual two-step geometric quotient. -/
def arithmeticMetabelianGeometricEquiv [T2Space P]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    MaxSolvQuot π.toMonoidHom.ker 2 ≃ₜ*
      (arithmeticMetabelianProjection π).toMonoidHom.ker := by
  let f := arithmeticMetabelianGeometricMap π.toMonoidHom.ker
  let f' : MaxSolvQuot π.toMonoidHom.ker 2 →ₜ*
      (arithmeticMetabelianProjection π).toMonoidHom.ker :=
    { toFun x := ⟨f x, (arithmeticMetabelianGeometricMap_range_eq_ker π).le ⟨x, rfl⟩⟩
      map_one' := Subtype.ext f.map_one
      map_mul' x y := Subtype.ext (f.map_mul x y)
      continuous_toFun := f.continuous.subtype_mk _ }
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 f'.toMonoidHom f'.continuous
  constructor
  · intro x y h
    exact arithmeticMetabelianGeometricMap_injective π.toMonoidHom.ker
      (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := (arithmeticMetabelianGeometricMap_range_eq_ker π).ge y.property
    exact ⟨x, Subtype.ext hx⟩

end ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.ProC

open FiniteStepSolvableQuotients Abelian.MixedAbelianProSigma

universe u v

local instance compactProjectionKernel
    {A : Type u} {B : Type v} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (f : A →ₜ* B) :
    CompactSpace f.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker f).isClosedEmbedding_subtypeVal.compactSpace

/-- The actual arithmetic pro-p metabelian quotient has the original pro-p metabelian
geometric group as kernel, with no presentation or freeness assumed. -/
def arithmeticProPMetabelianGeometricEquiv
    (p : ℕ) [Fact p.Prime]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    MaxSolvQuot (π.toMonoidHom.ker ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) π.toMonoidHom.ker) 2 ≃ₜ*
      (arithmeticProPMetabelianProjection p π).toMonoidHom.ker :=
  (topMaxSolvQuotCongr (arithmeticProPGeometricEquiv p π) 2).trans
    (arithmeticMetabelianGeometricEquiv (arithmeticProPProjection p π))

end ProCGroups.ProC
