/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityNaturality
public import Nyll.EtaleCohomology.Classical.FiniteLevelKummerKernel
public import Nyll.EtaleFundamentalGroups.Cohomology.ExtensionPullbackClass
public import Nyll.EtaleFundamentalGroups.Cohomology.GenericKummerDivisorExtension
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Finite coefficients on divisor extensions

A change of kernel over the identity transports the extension class,
the power equation and the inclusion of the kernel. For a divisor,
coherent roots of unity give this change of kernel at each finite level.
-/

@[expose] public section

noncomputable section

universe w v u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits
open EtaleCohomology EtaleCohomology.Classical

namespace EtaleFundamentalGroups.Cohomology

section Pullback

variable {A : Type u} [Category.{v} A] [Abelian A]
    (S : ShortComplex A) {F Y : A} (i : F ≅ S.X₁)

/-- Changing just the kernel transports the extension class by the inverse isomorphism. -/
theorem coefficientPullbackExtension_id_extClass [HasExt.{w} A] (h : S.ShortExact) :
    (coefficientPullbackExtension_shortExact S i (𝟙 S.X₃) h).extClass =
      h.extClass.comp (Ext.mk₀ i.inv) (add_zero 1) := by
  rw [coefficientPullbackExtension_extClass, Ext.mk₀_id_comp]

/-- Transport back along the kernel isomorphism recovers the initial class. -/
theorem coefficientPullbackExtension_id_extClass_map [HasExt.{w} A] (h : S.ShortExact) :
    (coefficientPullbackExtension_shortExact S i (𝟙 S.X₃) h).extClass.comp
      (Ext.mk₀ i.hom) (add_zero 1) = h.extClass := by
  rw [coefficientPullbackExtension_id_extClass, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, i.inv_hom_id, Ext.comp_mk₀_id]

/-- The equation for a multiple of a middle-term coordinate survives a change of kernel. -/
theorem coefficientPullbackExtension_id_nsmul (r : S.X₂ ⟶ Y)
    {m : ℕ} {b : S.X₃ ⟶ Y} (h : m • r = S.g ≫ b) :
    m • (pullback.fst S.g (𝟙 S.X₃) ≫ r) =
      (coefficientPullbackExtension S i (𝟙 S.X₃)).g ≫ b := by
  change _ = pullback.snd S.g (𝟙 S.X₃) ≫ b
  rw [← Preadditive.comp_nsmul, h, ← Category.assoc, pullback.condition, Category.comp_id]

/-- Restriction of a coordinate to the new kernel is precomposition by its isomorphism. -/
theorem coefficientPullbackExtension_id_inclusion (r : S.X₂ ⟶ Y)
    {f : S.X₁ ⟶ Y} (h : S.f ≫ r = f) :
    (coefficientPullbackExtension S i (𝟙 S.X₃)).f ≫ (pullback.fst S.g (𝟙 S.X₃) ≫ r) =
      i.hom ≫ f := by
  rw [← Category.assoc, coefficientPullbackExtension_f_fst, Category.assoc, h]

end Pullback

variable {K : Type u} [Field K] [IsAlgClosed K]
  {X : Scheme.{u}} [IsIntegral X] (c : X ⟶ Spec (.of K))
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) (n : ℕ)
  (d : Sheaf.H.{u} (etaleGenericUnitQuotient X) 0)
  (b : Sheaf.H.{u} (etaleGenericUnitShortComplex X).X₂ 0)
  (hb : Sheaf.H.map (etaleGenericUnitShortComplex X).g 0 b = ℓ ^ (n + 1) • d)

local notation "N" => ℓ ^ (n + 1)
local notation "P" => genericKummerDivisorExtension X N d b hb
local notation "e" => ellPowerConstantKummerKernelIso c ℓ hℓ n

/-- The divisor extension with finite cyclic coefficients. -/
abbrev finiteGenericKummerDivisorExtension :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  coefficientPullbackExtension P e (𝟙 (P).X₃)

/-- Changing the kernel preserves exactness of the Kummer extension. -/
theorem finiteGenericKummerDivisorExtension_shortExact :
    (finiteGenericKummerDivisorExtension c ℓ hℓ n d b hb).ShortExact :=
  coefficientPullbackExtension_shortExact P e (𝟙 (P).X₃)
    (genericKummerDivisorExtension_shortExact X N d b hb
      (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
      (etaleKummerExponentUnit_of_base c
        (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1))))

/-- The divisor class at the given finite level. -/
def finiteGenericKummerDivisorClass : finiteLevelCohomology X ℓ n 1 :=
  (finiteGenericKummerDivisorExtension_shortExact c ℓ hℓ n d b hb).extClass

/-- The extension class is transported by the inverse coefficient isomorphism. -/
theorem finiteGenericKummerDivisorClass_eq_inv :
    finiteGenericKummerDivisorClass c ℓ hℓ n d b hb =
      Sheaf.H.map (e).inv 1
        (genericKummerDivisorClass X N d b hb
          (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
          (etaleKummerExponentUnit_of_base c
            (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1)))) :=
  coefficientPullbackExtension_id_extClass P e
    (genericKummerDivisorExtension_shortExact X N d b hb
      (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
      (etaleKummerExponentUnit_of_base c
        (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1))))

/-- The coefficient comparison recovers the Kummer divisor class. -/
theorem finiteGenericKummerDivisorClass_native :
    finiteLevelKummerCohomologyEquiv c ℓ hℓ n 1
        (finiteGenericKummerDivisorClass c ℓ hℓ n d b hb) =
      genericKummerDivisorClass X N d b hb
        (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
        (etaleKummerExponentUnit_of_base c
          (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1))) :=
  coefficientPullbackExtension_id_extClass_map P e
    (genericKummerDivisorExtension_shortExact X N d b hb
      (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
      (etaleKummerExponentUnit_of_base c
        (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1))))

/-- The image in H¹(Gm) is the connecting class of the divisor. -/
theorem finiteGenericKummerDivisorClass_image :
    etaleRootsOfUnityH1ToMultiplicativeGroup X N
        (finiteLevelKummerCohomologyEquiv c ℓ hℓ n 1
          (finiteGenericKummerDivisorClass c ℓ hℓ n d b hb)) =
      Sheaf.H.δ (etaleGenericUnitShortComplex_shortExact X) 0 1 rfl d := by
  rw [finiteGenericKummerDivisorClass_native]
  exact genericKummerDivisorClass_image X N d b hb
    (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
    (etaleKummerExponentUnit_of_base c
      (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1)))

/-- The generic unit coordinate of the extension. -/
def finiteGenericKummerDivisorRoot :
    (finiteGenericKummerDivisorExtension c ℓ hℓ n d b hb).X₂ ⟶
      (etaleGenericUnitShortComplex X).X₂ :=
  pullback.fst (P).g (𝟙 (P).X₃) ≫ genericKummerDivisorExtensionRoot X N d b hb

/-- The coordinate satisfies the prescribed power equation. -/
theorem finiteGenericKummerDivisorRoot_power :
    N • finiteGenericKummerDivisorRoot c ℓ hℓ n d b hb =
      (finiteGenericKummerDivisorExtension c ℓ hℓ n d b hb).g ≫ Ext.addEquiv₀ b :=
  coefficientPullbackExtension_id_nsmul P e
    (genericKummerDivisorExtensionRoot X N d b hb)
    (genericKummerDivisorExtensionRoot_power X N d b hb)

/-- On the kernel the coordinate is the inclusion of roots of unity into generic units. -/
theorem finiteGenericKummerDivisorRoot_inclusion :
    (finiteGenericKummerDivisorExtension c ℓ hℓ n d b hb).f ≫
        finiteGenericKummerDivisorRoot c ℓ hℓ n d b hb =
      (e).hom ≫ kernel.ι (etaleMultiplicativeGroupPower X N) ≫
        etaleMultiplicativeGroupToPushforward (X.fromSpecStalk (genericPoint X)) :=
  coefficientPullbackExtension_id_inclusion P e
    (genericKummerDivisorExtensionRoot X N d b hb)
    (genericKummerDivisorExtensionRoot_inclusion X N d b hb)

end EtaleFundamentalGroups.Cohomology
