/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianProPKernel
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildCoverCharacters
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-!
# The actual etale-to-tame comparison on abelian pro-ell groups

For ell different from the positive characteristic, the existing native wild character
theorem kills the kernel of the original restriction to tame covers. The actual maximal
abelian pro-ell map is therefore a continuous isomorphism.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace ProCGroups.Abelian.AbelianProPQuotient

universe u

/-- A surjection killing no additional abelian pro-p information induces the
original continuous equivalence of maximal abelian pro-p quotients. -/
def equivOfSurjectiveKernelLe
    (p : ℕ) [Fact p.Prime]
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hker : f.toMonoidHom.ker ≤ kernel p G) :
    AbelianProPQuotient p G ≃ₜ* AbelianProPQuotient p H := by
  apply ContinuousMulEquiv.ofBijectiveCompactToT2
    (map p f).toMonoidHom (map p f).continuous
  constructor
  · apply (MonoidHom.ker_eq_bot_iff (map p f).toMonoidHom).mp
    rw [ker_map_of_surjective p f hf, Subgroup.map_eq_bot_iff]
    exact hker
  · intro b
    obtain ⟨h, rfl⟩ := surjective_mk p H b
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨mk p G g, rfl⟩

/-- The equivalence is the actual quotient map on the original representatives. -/
theorem equivOfSurjectiveKernelLe_apply_mk
    (p : ℕ) [Fact p.Prime]
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hker : f.toMonoidHom.ker ≤ kernel p G) (g : G) :
    equivOfSurjectiveKernelLe p f hf hker (mk p G g) = mk p H (f g) := rfl

end ProCGroups.Abelian.AbelianProPQuotient

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (r ℓ : ℕ) [Fact r.Prime] [Fact ℓ.Prime] [CharP k r] (hrℓ : r ≠ ℓ)

local notation "Ωη" => SeparableClosure U.functionField
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ωη)) ≫
  U.fromSpecStalk (genericPoint U)

include hrℓ in
/-- The actual tame restriction has no additional kernel visible to the
maximal abelian pro-ell quotient, at the original generic geometric point. -/
theorem tameProjection_generic_ker_le_abelianProP :
    (tameProjection c j η).toMonoidHom.ker ≤
      AbelianProPQuotient.kernel ℓ (π₁ᵉᵗ(η)) := by
  intro g hg
  have hN : g ∈ boundaryWildKernel k U.functionField Ωη c j
      (U.fromSpecStalk (genericPoint U)) := by
    rw [← tameProjection_ker c j]
    exact hg
  let B : Subgroup (π₁ᵉᵗ(η)) := ⊤
  let χ : B →ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(η)) :=
    (AbelianProPQuotient.mk ℓ _).comp (ContinuousMonoidHom.subtype B)
  exact boundaryWild_subgroup_character_eq_one k U.functionField Ωη c j
    (U.fromSpecStalk (genericPoint U)) r ℓ hrℓ B isClosed_univ le_top
    (AbelianProPQuotient.hasOpenNormalBasisInClass ℓ _) χ ⟨g, Subgroup.mem_top g⟩ hN

include hrℓ in
/-- The same kernel statement at any specified geometric point follows from
actual fiber comparison, retaining the original tame restriction map. -/
theorem tameProjection_ker_le_abelianProP
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    (tameProjection c j x).toMonoidHom.ker ≤
      AbelianProPQuotient.kernel ℓ (π₁ᵉᵗ(x)) := by
  obtain ⟨t⟩ := nonempty_fiber_iso η x
  let e := continuousConjAut t
  let et := tameBasepointChange c j t
  intro g hg
  let d := e.symm g
  have hd : tameProjection c j η d = 1 := by
    apply et.injective
    rw [map_one]
    have hs := tameBasepointChange_projection c j t d
    change et (tameProjection c j η d) = tameProjection c j x (e d) at hs
    rw [show e d = g from e.apply_symm_apply g] at hs
    exact hs.trans hg
  have hdker := tameProjection_generic_ker_le_abelianProP c j r ℓ hrℓ hd
  have heker := AbelianProPQuotient.map_kernel_le ℓ
    (ContinuousMonoidHom.ofClass e) ⟨d, hdker, e.apply_symm_apply g⟩
  exact heker

include hrℓ in
/-- The original etale-to-tame projection is an equivalence on actual
maximal abelian pro-ell groups, for every chosen geometric base point. -/
def tameAbelianProPEquiv
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    AbelianProPQuotient ℓ (π₁ᵉᵗ(x)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵗ(c, j, x)) :=
  AbelianProPQuotient.equivOfSurjectiveKernelLe ℓ (tameProjection c j x)
    (tameProjection_surjective c j x) (tameProjection_ker_le_abelianProP c j r ℓ hrℓ x)

include hrℓ in
/-- The comparison keeps the image of each original fundamental-group element. -/
theorem tameAbelianProPEquiv_apply_mk
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) (g : π₁ᵉᵗ(x)) :
    tameAbelianProPEquiv c j r ℓ hrℓ x (AbelianProPQuotient.mk ℓ _ g) =
      AbelianProPQuotient.mk ℓ _ (tameProjection c j x g) := rfl

end EtaleFundamentalGroups.Tame

namespace EtaleFundamentalGroups.Tame

universe u

variable {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

include hℓ in
/-- In every characteristic, invertibility of the coefficient prime is
exactly the input needed to kill the native tame kernel in abelian pro-ell. -/
theorem tameProjection_ker_le_abelianProP_of_isUnit
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    (tameProjection c j x).toMonoidHom.ker ≤
      AbelianProPQuotient.kernel ℓ (π₁ᵉᵗ(x)) := by
  rcases CharP.exists' k with hzero | ⟨r, hr, hchar⟩
  · let : CharZero k := hzero
    intro g hg
    have heq : g = 1 := (tameProjection_bijective_of_charZero c j x).injective
      (hg.trans (map_one (tameProjection c j x)).symm)
    rw [heq]
    exact (AbelianProPQuotient.kernel ℓ (π₁ᵉᵗ(x))).one_mem
  · let : Fact r.Prime := hr
    let : CharP k r := hchar
    have hrℓ : r ≠ ℓ := by
      intro heq
      apply hℓ.ne_zero
      rw [← heq]
      exact CharP.cast_eq_zero k r
    exact tameProjection_ker_le_abelianProP c j r ℓ hrℓ x

include hℓ in
/-- The original tame restriction induces the actual abelian pro-ell comparison for an
invertible coefficient prime, in every characteristic. -/
def tameAbelianProPEquivOfIsUnit
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    AbelianProPQuotient ℓ (π₁ᵉᵗ(x)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵗ(c, j, x)) :=
  AbelianProPQuotient.equivOfSurjectiveKernelLe ℓ (tameProjection c j x)
    (tameProjection_surjective c j x)
    (tameProjection_ker_le_abelianProP_of_isUnit c j ℓ hℓ x)

include hℓ in
/-- The comparison retains every original representative and its tame image. -/
theorem tameAbelianProPEquivOfIsUnit_apply_mk
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) (g : π₁ᵉᵗ(x)) :
    tameAbelianProPEquivOfIsUnit c j ℓ hℓ x (AbelianProPQuotient.mk ℓ _ g) =
      AbelianProPQuotient.mk ℓ _ (tameProjection c j x g) := rfl

end EtaleFundamentalGroups.Tame
