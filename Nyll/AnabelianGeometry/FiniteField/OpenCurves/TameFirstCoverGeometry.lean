/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SectionCoverConnected

/-!
# The actual geometry of a tame first-layer cover

An arbitrary open subgroup that maps onto the original coefficient Galois
group has a surjective full etale preimage. Its same actual finite etale
cover is geometrically connected. These are the common geometric inputs
for the original H¹ comparison and for its actual compactification.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Arithmetic

variable (x : Spec (.of Ω) ⟶ U)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x
local notation "Dt" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)

/-- The full etale inverse image of the original tame first-layer subgroup
maps onto the original coefficient Galois group. -/
theorem tameFirstCoverArithmeticProjection_surjective
    (H : OpenSubgroup (ArithmeticFirstQuotient Dt))
    (hH : Function.Surjective
      ((arithmeticFirstProjection πt).toMonoidHom.comp H.toSubgroup.subtype)) :
    let Nt := firstCoverArithmeticSubgroup Dt H
    let N := Nt.comap (t).toMonoidHom (t).continuous_toFun
    Function.Surjective ((π).toMonoidHom.comp N.toSubgroup.subtype) := by
  intro Nt N σ
  obtain ⟨a, ha⟩ := hH σ
  obtain ⟨gt, hgt⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel Dt) a.val
  change arithmeticFirstMk Dt gt = a.val at hgt
  obtain ⟨ge, hge⟩ := tameProjection_surjective c j x gt
  have hmem : ge ∈ N := by
    change arithmeticFirstMk Dt (t ge) ∈ H
    rw [hge, hgt]
    exact a.property
  refine ⟨⟨ge, hmem⟩, ?_⟩
  change π ge = σ
  calc
    π ge = πt (t ge) := (tameArithmeticProjection_apply_projection k κ c j x ge).symm
    _ = arithmeticFirstProjection πt (arithmeticFirstMk Dt gt) := by rw [hge]; rfl
    _ = arithmeticFirstProjection πt a.val := congrArg (arithmeticFirstProjection πt) hgt
    _ = σ := ha

end Arithmetic

section Geometric

variable [CompactSpace U] [QuasiSeparatedSpace U]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j ≫ c))]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x" => xi ≫ Limits.pullback.snd b (j ≫ c)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x
local notation "Dt" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)

/-- The same actual full etale cover of the tame first-layer subgroup has
connected constant extension. Neither normality of the subgroup nor
geometric connectedness of the covering scheme is an input. -/
theorem connectedSpace_tameFirstCover
    (H : OpenSubgroup (ArithmeticFirstQuotient Dt))
    (hH : Function.Surjective
      ((arithmeticFirstProjection πt).toMonoidHom.comp H.toSubgroup.subtype)) :
    let Nt := firstCoverArithmeticSubgroup Dt H
    let N := Nt.comap (t).toMonoidHom (t).continuous_toFun
    let A := openSubgroupCover (fiber x) N
    ConnectedSpace ↑(Limits.pullback b (A.hom ≫ (j ≫ c))) := by
  intro Nt N A
  let point := openSubgroupCoverPoint (fiber x) N
  have hN : Function.Surjective ((π).toMonoidHom.comp N.toSubgroup.subtype) :=
    tameFirstCoverArithmeticProjection_surjective k κ c j x H hH
  apply connectedSpace_constantFieldCover_of_surjective_stabilizer k κ U (j ≫ c) xi A point
  intro σ
  obtain ⟨a, ha⟩ := hN σ
  refine ⟨⟨a.val, ?_⟩, ha⟩
  rw [openSubgroupCoverPoint_stabilizer]
  exact a.property

end Geometric

end AnabelianGeometry.FiniteField
