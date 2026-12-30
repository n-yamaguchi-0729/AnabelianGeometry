/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameOpenCoverPrimary
public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport

/-! # Primary arithmetic quotients at the actual pointed tame covers -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X V : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  (a : V ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ V) (x : Spec (.of Ω) ⟶ X) (hy : y ≫ a = x)
  (U : OpenSubgroup π₁ᵗ(c, j, x))

local notation "d" => a ≫ (j ≫ c)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "q" => arithmeticFundamentalGroupHom k κ d y
local notation "t" => tameProjection c j x
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom q)
local notation "B" => Subgroup.comap (Subgroup.subtype
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt))) (OpenSubgroup.toSubgroup U)
local notation "s" => ContinuousMonoidHom.comp πt
  (ContinuousMonoidHom.subtype (OpenSubgroup.toSubgroup U))

variable (e : π₁ᵉᵗ(y) ≃ₜ* Subgroup.comap (tameProjection c j x).toMonoidHom U.toSubgroup)
  (he : ∀ g, (e g).val = pointedFundamentalGroupHom a y x hy g)

local instance nativeCover_krullT1 : T1Space (Gal(κ/k)) :=
  krullTopology_t2.t1Space

local instance nativeCoverArithmeticKernel_compact : CompactSpace D :=
  ContinuousMonoidHom.compactSpace_ker q

local instance nativeOpenCover_compact : CompactSpace U.toSubgroup :=
  U.isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance nativeOpenCoverKernel_compact : CompactSpace (s).toMonoidHom.ker :=
  ContinuousMonoidHom.compactSpace_ker s

/-- The actual covering homomorphism to its specified tame open subgroup. -/
def nativeTameCoverMap : π₁ᵉᵗ(y) →ₜ* U.toSubgroup :=
  (ContinuousMonoidHom.restrictPreimage t U.toSubgroup).comp
    (ContinuousMonoidHom.ofClass e)

local notation "f" => nativeTameCoverMap k c j y x U e

include he in
omit [IsSepClosed Ω] in
/-- In the original base group the cover map is the literal pointed
homomorphism followed by the tame projection. -/
theorem nativeTameCoverMap_apply (g : π₁ᵉᵗ(y)) :
    (f g).val = t (pointedFundamentalGroupHom a y x hy g) :=
  congrArg t (he g)

include he in
/-- The actual tame covering map preserves the same-field arithmetic marking. -/
theorem nativeTameCoverMap_over_base (g : π₁ᵉᵗ(y)) : s (f g) = q g := by
  change πt (t (e g).val) = q g
  rw [tameArithmeticProjection_apply_projection, he]
  exact arithmeticFundamentalGroupHom_pointed_comp k κ a (j ≫ c) y x hy g

/-- Every element of the specified tame open subgroup has a representative
in the original pointed étale group of the cover. -/
theorem nativeTameCoverMap_surjective : Function.Surjective f :=
  (ContinuousMonoidHom.restrictPreimage_surjective t (tameProjection_surjective c j x)
    U.toSubgroup).comp e.surjective

variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

include he hℓ in
/-- The actual cover map from the étale group kills only elements in the
geometric primary kernel when the retained prime is invertible in k. -/
theorem nativeTameCoverMap_ker_le_arithmeticPrimaryKernel :
    (f).toMonoidHom.ker ≤ arithmeticPrimaryKernel ℓ D := by
  let r := tameArithmeticGeometricProjection k κ c j x
  let hclosed := tameOpenCoverGeometric_isClosed k κ c j x U
  let A := tameArithmeticCoverPrimaryEquiv k κ c j x ℓ hℓ B hclosed
  have hlabel (g : π₁ᵉᵗ(y)) : q g = 1 ↔ π (e g).val = 1 := by
    rw [he]
    exact (iff_of_eq (congrArg (fun g : Gal(κ/k) => g = 1)
      (arithmeticFundamentalGroupHom_pointed_comp k κ a (j ≫ c) y x hy g))).symm
  let A' := TwoPrimeSet.arithmeticModelCoverPrimaryEquiv (π).toMonoidHom (πt).toMonoidHom
    (t).toMonoidHom U.toSubgroup (q).toMonoidHom e hlabel ℓ A
  intro g hg
  have hfg : f g = 1 := hg
  have hqg : q g = 1 := by
    rw [← nativeTameCoverMap_over_base k κ c j a y x hy U e he g, hfg, map_one]
  let z : D := ⟨g, hqg⟩
  obtain ⟨w, hw, hA⟩ := TwoPrimeSet.arithmeticModelCoverPrimaryEquiv_apply_mk
    (π).toMonoidHom (πt).toMonoidHom (t).toMonoidHom U.toSubgroup
    (q).toMonoidHom e hlabel ℓ A
    (fun w => ⟨ContinuousMonoidHom.restrictPreimage r B w, rfl,
      tameArithmeticCoverPrimaryEquiv_apply_mk k κ c j x ℓ hℓ B hclosed w⟩) z
  have hw₁ : w = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hw.trans (congrArg Subtype.val hfg)
  have hzm : AbelianProPQuotient.mk ℓ D z = 1 := by
    apply A'.injective
    exact hA.trans ((congrArg (AbelianProPQuotient.mk ℓ B) hw₁).trans
      ((map_one (AbelianProPQuotient.mk ℓ B)).trans (map_one A').symm))
  exact ⟨z, (AbelianProPQuotient.mem_kernel ℓ D).mpr hzm, rfl⟩

include he hℓ in
/-- The native cover and its actual tame open subgroup have isomorphic
arithmetic primary quotients over the original field. -/
def nativeTameCoverArithmeticPrimaryEquiv :
    ArithmeticPrimaryQuotient ℓ D ≃ₜ* ArithmeticPrimaryQuotient ℓ (s).toMonoidHom.ker :=
  retainedArithmeticPrimaryEquiv ℓ q s f
    (nativeTameCoverMap_surjective k c j y x U e)
    (nativeTameCoverMap_over_base k κ c j a y x hy U e he)
    (nativeTameCoverMap_ker_le_arithmeticPrimaryKernel k κ c j a y x hy U e he ℓ hℓ)

/-- The primary model comparison evaluates on original pointed representatives. -/
theorem nativeTameCoverArithmeticPrimaryEquiv_apply_mk (g : π₁ᵉᵗ(y)) :
    nativeTameCoverArithmeticPrimaryEquiv k κ c j a y x hy U e he ℓ hℓ
        (arithmeticPrimaryMk ℓ D g) =
      arithmeticPrimaryMk ℓ (s).toMonoidHom.ker (f g) := rfl

/-- The arithmetic primary model comparison preserves the original
same-field Galois marking. -/
theorem nativeTameCoverArithmeticPrimaryEquiv_over_base (g : ArithmeticPrimaryQuotient ℓ D) :
    arithmeticPrimaryProjection ℓ s
        (nativeTameCoverArithmeticPrimaryEquiv k κ c j a y x hy U e he ℓ hℓ g) =
      arithmeticPrimaryProjection ℓ q g :=
  retainedArithmeticPrimaryEquiv_over_base ℓ q s f
    (nativeTameCoverMap_surjective k c j y x U e)
    (nativeTameCoverMap_over_base k κ c j a y x hy U e he) _ g

section NativeCurve

local notation "D₀" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)
local notation "Dₜ" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)

local instance nativeCurveArithmeticKernel_compact : CompactSpace D₀ :=
  ContinuousMonoidHom.compactSpace_ker π

local instance nativeCurveTameKernel_compact : CompactSpace Dₜ :=
  ContinuousMonoidHom.compactSpace_ker πt

include hℓ in
/-- The original tame projection kills only elements of the embedded
geometric primary kernel at a prime invertible in the base field. -/
theorem tameProjection_ker_le_arithmeticPrimary :
    (t).toMonoidHom.ker ≤ arithmeticPrimaryKernel ℓ D₀ := by
  intro g hg
  let d₀ : D₀ := ⟨g, tameProjection_ker_le_arithmetic k κ c j x hg⟩
  let f₀ := tameArithmeticGeometricProjection k κ c j x
  let A := tameArithmeticGeometricPrimaryEquiv k κ c j x ℓ hℓ
  have hd : f₀ d₀ = 1 := Subtype.ext hg
  have hdm : AbelianProPQuotient.mk ℓ D₀ d₀ = 1 := by
    apply A.injective
    calc
      A (AbelianProPQuotient.mk ℓ D₀ d₀) = AbelianProPQuotient.mk ℓ Dₜ (f₀ d₀) :=
        tameArithmeticGeometricPrimaryEquiv_apply_mk k κ c j x ℓ hℓ d₀
      _ = A 1 := by rw [hd, map_one, map_one]
  exact ⟨d₀, (AbelianProPQuotient.mem_kernel ℓ D₀).mpr hdm, rfl⟩

/-- At a prime invertible in the base, the étale and tame groups have the
same marked arithmetic primary quotient. -/
def arithmeticPrimaryEquivOfEtaleTame :
    ArithmeticPrimaryQuotient ℓ D₀ ≃ₜ* ArithmeticPrimaryQuotient ℓ Dₜ :=
  retainedArithmeticPrimaryEquiv ℓ π πt t (tameProjection_surjective c j x)
    (tameArithmeticProjection_apply_projection k κ c j x)
    (tameProjection_ker_le_arithmeticPrimary k κ c j x ℓ hℓ)

/-- This étale-to-tame comparison is the canonical projection on
original arithmetic representatives. -/
theorem arithmeticPrimaryEquivOfEtaleTame_apply_mk (g : π₁ᵉᵗ(x)) :
    arithmeticPrimaryEquivOfEtaleTame k κ c j x ℓ hℓ (arithmeticPrimaryMk ℓ D₀ g) =
      arithmeticPrimaryMk ℓ Dₜ (t g) := rfl

end NativeCurve

end EtaleFundamentalGroups.Tame
