module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverSections
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection

/-! # The top abelian cover in the original and tame arithmetic groups -/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

/-- The smallest intermediate geometric subgroup defines precisely the original open section. -/
theorem intermediateCoverOpenSubgroup_top
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Γ] [TopologicalSpace Γ] (p : P →ₜ* Γ) (U : OpenNormalSubgroup P) :
    intermediateCoverOpenSubgroup p U (geometricCoverOpenNormal p U : Subgroup p.toMonoidHom.ker) =
      U.toOpenSubgroup := by
  have h : (geometricCoverOpenNormal p U : Subgroup p.toMonoidHom.ker).map
      p.toMonoidHom.ker.subtype ≤ (U : Subgroup P) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  ext x
  change x ∈ (U : Subgroup P) ⊔
    (geometricCoverOpenNormal p U : Subgroup p.toMonoidHom.ker).map p.toMonoidHom.ker.subtype ↔
      x ∈ (U : Subgroup P)
  rw [sup_eq_left.mpr h]

end ProCGroups.ProC

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass
open scoped IsMulCommutative

universe u v

section OneCover

variable (sigma sigma' : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))

local notation "D" => π.toMonoidHom.ker
local notation "Q" => ArithmeticQuotient sigma sigma' π.toMonoidHom.ker
local notation "I" => geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U
local notation "q" => arithmeticMk sigma sigma' π.toMonoidHom.ker

/-- The actual original arithmetic subgroup of the top abelian cover is open normal. -/
def abelianFirstTopCoverOriginal : OpenNormalSubgroup P :=
  OpenNormalSubgroup.comap (arithmeticAbelianMk sigma sigma' π).toMonoidHom
    (arithmeticAbelianMk sigma sigma' π).continuous_toFun U

/-- The image of the top cover in the mixed arithmetic group is open normal. -/
def abelianFirstTopCoverMixed : OpenNormalSubgroup Q :=
  OpenNormalSubgroup.comap (arithmeticAbelianFirstMk sigma sigma' π).toMonoidHom
    (arithmeticAbelianFirstMk sigma sigma' π).continuous_toFun U

/-- The top original cover is the intermediate construction at the smallest geometric subgroup. -/
theorem abelianFirstTopCoverOriginal_eq_intermediate :
    (abelianFirstTopCoverOriginal sigma sigma' π U).toOpenSubgroup =
      abelianFirstIntermediateOriginal sigma sigma' π U (I : Subgroup _) :=
  congrArg (fun W : OpenSubgroup _ => W.comap (arithmeticAbelianMk sigma sigma' π).toMonoidHom
    (arithmeticAbelianMk sigma sigma' π).continuous_toFun)
    (intermediateCoverOpenSubgroup_top (arithmeticAbelianProjection sigma sigma' π) U).symm

/-- The top mixed cover is the intermediate construction at the smallest geometric subgroup. -/
theorem abelianFirstTopCoverMixed_eq_intermediate :
    (abelianFirstTopCoverMixed sigma sigma' π U).toOpenSubgroup =
      abelianFirstIntermediateMixed sigma sigma' π U (I : Subgroup _) :=
  congrArg (fun W : OpenSubgroup _ => W.comap
    (arithmeticAbelianFirstMk sigma sigma' π).toMonoidHom
    (arithmeticAbelianFirstMk sigma sigma' π).continuous_toFun)
    (intermediateCoverOpenSubgroup_top (arithmeticAbelianProjection sigma sigma' π) U).symm

/-- Membership in the original top cover is computed by the mixed quotient map. -/
theorem abelianFirstTopCoverOriginal_mem_iff (x : P) :
    x ∈ abelianFirstTopCoverOriginal sigma sigma' π U ↔
      q x ∈ abelianFirstTopCoverMixed sigma sigma' π U := Iff.rfl

/-- The original arithmetic top subgroup maps onto the actual mixed top subgroup. -/
theorem abelianFirstTopCoverOriginal_map :
    Subgroup.map (ContinuousMonoidHom.toMonoidHom q)
      (abelianFirstTopCoverOriginal sigma sigma' π U : Subgroup P) =
      (abelianFirstTopCoverMixed sigma sigma' π U : Subgroup Q) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, rfl⟩ := arithmeticMk_surjective sigma sigma' D b
    exact ⟨a, hb, rfl⟩

/-- The first arithmetic image of the original top group is exactly the chosen section. -/
theorem abelianFirstTopCoverOriginal_map_first :
    (abelianFirstTopCoverOriginal sigma sigma' π U : Subgroup P).map
      (arithmeticAbelianMk sigma sigma' π).toMonoidHom = (U : Subgroup _) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, rfl⟩ := arithmeticAbelianMk_surjective sigma sigma' π b
    exact ⟨a, hb, rfl⟩

/-- The original top group and the chosen open section have the same arithmetic labels. -/
theorem abelianFirstTopCoverOriginal_over_base :
    (abelianFirstTopCoverOriginal sigma sigma' π U : Subgroup P).map π.toMonoidHom =
      (U : Subgroup _).map (arithmeticAbelianProjection sigma sigma' π).toMonoidHom := by
  have hcomp : (arithmeticAbelianProjection sigma sigma' π).toMonoidHom.comp
      (arithmeticAbelianMk sigma sigma' π).toMonoidHom = π.toMonoidHom :=
    MonoidHom.ext (arithmeticAbelianProjection_apply_mk sigma sigma' π)
  rw [← abelianFirstTopCoverOriginal_map_first sigma sigma' π U, Subgroup.map_map, hcomp]

variable [TotallyDisconnectedSpace P]

/-- The top original cover intersects the geometric group in the actual finite deck kernel. -/
theorem abelianFirstTopCoverOriginal_geometric :
    (abelianFirstTopCoverOriginal sigma sigma' π U : Subgroup P).comap (Subgroup.subtype D) =
      (abelianFirstOpenDeckOriginalKernel sigma sigma' π U : Subgroup D) := by
  ext d
  change arithmeticAbelianMk sigma sigma' π d.val ∈ U ↔
    (abelianFirstGeometricMap sigma sigma' π d).val ∈ U
  rw [abelianFirstGeometricMap_val]

/-- Every original arithmetic element normalizes the geometric subgroup of the top cover. -/
theorem abelianFirstTopCoverOriginal_geometric_normalizes (g : P)
    (d : (abelianFirstOpenDeckOriginalKernel sigma sigma' π U : Subgroup D)) :
    Subgroup.conjNormalContinuousMulEquiv D g d.val ∈
      (abelianFirstOpenDeckOriginalKernel sigma sigma' π U : Subgroup D) := by
  let W := abelianFirstTopCoverOriginal sigma sigma' π U
  have hW := abelianFirstTopCoverOriginal_geometric sigma sigma' π U
  have hd : d.val.val ∈ W := by
    change d.val ∈ (W : Subgroup P).comap (Subgroup.subtype D)
    rw [hW]
    exact d.property
  have hc : Subgroup.conjNormalContinuousMulEquiv D g d.val ∈
      (W : Subgroup P).comap (Subgroup.subtype D) := by
    change g * d.val.val * g⁻¹ ∈ W
    exact W.isNormal'.conj_mem d.val.val hd g
  exact (congrArg (fun K : Subgroup D => Subgroup.conjNormalContinuousMulEquiv D g d.val ∈ K)
    hW).mp hc

end OneCover

section EtaleDeck

variable (sigma sigma' : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (r : G →ₜ* π.toMonoidHom.ker)

local notation "D" => π.toMonoidHom.ker
local notation "N" => abelianFirstOpenDeckOriginalKernel sigma sigma' π U

/-- The original étale geometric subgroup is the preimage under tame restriction. -/
def abelianFirstTopEtaleGeometric : OpenNormalSubgroup G :=
  OpenNormalSubgroup.comap r.toMonoidHom r.continuous_toFun N

/-- The actual étale geometric deck quotient of the top cover. -/
abbrev AbelianFirstTopEtaleDeck := G ⧸
  (abelianFirstTopEtaleGeometric sigma sigma' π U r : Subgroup G)

variable (hr : Function.Surjective r)

include hr in
/-- The étale geometric deck quotient identifies with the tame geometric deck quotient. -/
def abelianFirstTopEtaleDeckTameEquiv :
    AbelianFirstTopEtaleDeck sigma sigma' π U r ≃ₜ*
      AbelianFirstOpenDeckOriginal sigma sigma' π U := by
  let f := (OpenNormalSubgroup.quotientProj N).comp r
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective (N : Subgroup D)).comp hr
  have hk : f.toMonoidHom.ker =
      (abelianFirstTopEtaleGeometric sigma sigma' π U r : Subgroup G) := by
    ext x
    change QuotientGroup.mk' (N : Subgroup D) (r x) = 1 ↔ r x ∈ N
    exact QuotientGroup.eq_one_iff (r x)
  let e := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf)
  exact { e with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- The original étale deck group is the same intrinsic finite deck group. -/
def abelianFirstTopEtaleDeckEquiv :
    AbelianFirstTopEtaleDeck sigma sigma' π U r ≃ₜ* AbelianFirstOpenDeck sigma sigma' π U :=
  (abelianFirstTopEtaleDeckTameEquiv sigma sigma' π U r hr).trans
    (abelianFirstOpenDeckOriginalEquiv sigma sigma' π U)

/-- The deck comparison maps an original representative by the actual tame restriction. -/
@[simp] theorem abelianFirstTopEtaleDeckEquiv_apply_mk (x : G) :
    abelianFirstTopEtaleDeckEquiv sigma sigma' π U r hr
        (QuotientGroup.mk' (abelianFirstTopEtaleGeometric sigma sigma' π U r : Subgroup G) x) =
      QuotientGroup.mk' (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U :
        Subgroup _) (abelianFirstGeometricMap sigma sigma' π (r x)) := rfl

include hr in
/-- The original étale deck quotient is finite, abelian, and in the outer prime class. -/
theorem abelianFirstTopEtaleDeck_properties :
    Finite (AbelianFirstTopEtaleDeck sigma sigma' π U r) ∧
      IsMulCommutative (AbelianFirstTopEtaleDeck sigma sigma' π U r) ∧
      sigmaGroup sigma' (AbelianFirstTopEtaleDeck sigma sigma' π U r) := by
  let e := abelianFirstTopEtaleDeckEquiv sigma sigma' π U r hr
  refine ⟨Finite.of_injective e e.injective, ?_, ?_⟩
  · apply IsMulCommutative.of_comm
    intro x y
    apply e.injective
    rw [map_mul, map_mul, mul_comm (e x) (e y)]
  · exact (sigmaGroup sigma').mem_of_mulEquiv e.symm.toMulEquiv
      (abelianFirstOpenDeck_sigmaGroup sigma sigma' π U)

end EtaleDeck

section EtaleArithmetic

variable (sigma sigma' : Set ℕ)
  {P P₀ : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group P₀] [TopologicalSpace P₀]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π)) (t : P₀ →ₜ* P)

/-- The original étale arithmetic subgroup is the open normal preimage of the tame subgroup. -/
def abelianFirstTopEtaleArithmetic : OpenNormalSubgroup P₀ :=
  OpenNormalSubgroup.comap t.toMonoidHom t.continuous_toFun
    (abelianFirstTopCoverOriginal sigma sigma' π U)

/-- Tame restriction maps the actual original arithmetic subgroup onto the tame subgroup. -/
theorem abelianFirstTopEtaleArithmetic_map (ht : Function.Surjective t) :
    (abelianFirstTopEtaleArithmetic sigma sigma' π U t : Subgroup P₀).map t.toMonoidHom =
      (abelianFirstTopCoverOriginal sigma sigma' π U : Subgroup P) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, rfl⟩ := ht b
    exact ⟨a, hb, rfl⟩

/-- Étale restriction preserves the arithmetic image of the top cover. -/
theorem abelianFirstTopEtaleArithmetic_over_base (ht : Function.Surjective t) :
    (abelianFirstTopEtaleArithmetic sigma sigma' π U t : Subgroup P₀).map
        (π.comp t).toMonoidHom =
      (U : Subgroup _).map (arithmeticAbelianProjection sigma sigma' π).toMonoidHom := by
  change (abelianFirstTopEtaleArithmetic sigma sigma' π U t : Subgroup P₀).map
    (π.toMonoidHom.comp t.toMonoidHom) = _
  rw [← Subgroup.map_map, abelianFirstTopEtaleArithmetic_map sigma sigma' π U t ht,
    abelianFirstTopCoverOriginal_over_base sigma sigma' π U]

variable [TotallyDisconnectedSpace P]

/-- Intersection of the original arithmetic cover with its geometric kernel agrees with the
geometric tame-restriction preimage. -/
theorem abelianFirstTopEtaleArithmetic_geometric (π₀ : P₀ →ₜ* Γ)
    (r : π₀.toMonoidHom.ker →ₜ* π.toMonoidHom.ker) (h : ∀ d, (r d).val = t d.val) :
    (abelianFirstTopEtaleArithmetic sigma sigma' π U t : Subgroup P₀).comap
        π₀.toMonoidHom.ker.subtype =
      (abelianFirstTopEtaleGeometric sigma sigma' π U r : Subgroup π₀.toMonoidHom.ker) := by
  ext d
  change t d.val ∈ abelianFirstTopCoverOriginal sigma sigma' π U ↔
    r d ∈ abelianFirstOpenDeckOriginalKernel sigma sigma' π U
  rw [← h d]
  change r d ∈ (abelianFirstTopCoverOriginal sigma sigma' π U : Subgroup P).comap
      π.toMonoidHom.ker.subtype ↔ _
  rw [abelianFirstTopCoverOriginal_geometric sigma sigma' π U]
  rfl

end EtaleArithmetic

section MarkedTopCovers

variable (sigma sigma' : Set ℕ)
  {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))

local notation "V" => abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U
local notation "I" => geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U

/-- The marked mixed isomorphism carries the actual top arithmetic cover to its mate. -/
theorem abelianFirstTopCoverMixed_map_ofMarked :
    (abelianFirstTopCoverMixed sigma sigma' π U : Subgroup _).map e.toMonoidHom =
      (abelianFirstTopCoverMixed sigma sigma' π' V : Subgroup _) := by
  have h := abelianFirstIntermediateMixed_map sigma sigma' π π' e he U (I : Subgroup _)
  rw [abelianFirstCoverSectionOfMarked_geometric sigma sigma' π π' e he U] at h
  change ((abelianFirstTopCoverMixed sigma sigma' π U).toOpenSubgroup : Subgroup _).map
      e.toMonoidHom = ((abelianFirstTopCoverMixed sigma sigma' π' V).toOpenSubgroup : Subgroup _)
  simpa only [abelianFirstTopCoverMixed_eq_intermediate sigma sigma' π U,
    abelianFirstTopCoverMixed_eq_intermediate sigma sigma' π' V] using h

/-- The two original top covers are over the same subgroup of the common arithmetic base. -/
theorem abelianFirstTopCoverOriginal_over_base_ofMarked :
    (abelianFirstTopCoverOriginal sigma sigma' π U : Subgroup P).map π.toMonoidHom =
      (abelianFirstTopCoverOriginal sigma sigma' π' V : Subgroup P').map π'.toMonoidHom := by
  rw [abelianFirstTopCoverOriginal_over_base sigma sigma' π U,
    abelianFirstTopCoverOriginal_over_base sigma sigma' π' V]
  exact (abelianFirstCoverSectionOfMarked_over_base sigma sigma' π π' e he U).symm

variable [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
  {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (r : G →ₜ* π.toMonoidHom.ker) (r' : G' →ₜ* π'.toMonoidHom.ker)
  (hr : Function.Surjective r) (hr' : Function.Surjective r')

/-- The marked comparison identifies the original étale deck groups of the matched top covers. -/
def abelianFirstTopEtaleDeckEquivOfMarked :
    AbelianFirstTopEtaleDeck sigma sigma' π U r ≃ₜ*
      AbelianFirstTopEtaleDeck sigma sigma' π' V r' :=
  (abelianFirstTopEtaleDeckEquiv sigma sigma' π U r hr).trans
    ((abelianFirstOpenDeckEquivOfMarked sigma sigma' π π' e he U).trans
      (abelianFirstTopEtaleDeckEquiv sigma sigma' π' V r' hr').symm)

/-- Matching an original deck representative applies the induced marked geometric map. -/
theorem abelianFirstTopEtaleDeckEquivOfMarked_apply_mk (x : G) :
    abelianFirstTopEtaleDeckEquiv sigma sigma' π' V r' hr'
        (abelianFirstTopEtaleDeckEquivOfMarked sigma sigma' π π' e he U r r' hr hr'
          (QuotientGroup.mk' (abelianFirstTopEtaleGeometric sigma sigma' π U r : Subgroup G) x)) =
      QuotientGroup.mk' (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π') V :
        Subgroup _) ((abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he)
          (abelianFirstGeometricMap sigma sigma' π (r x))) := by
  let F := abelianFirstTopEtaleDeckEquiv sigma sigma' π' V r' hr'
  let E := abelianFirstOpenDeckEquivOfMarked sigma sigma' π π' e he U
  let R := abelianFirstTopEtaleDeckEquiv sigma sigma' π U r hr
  let x₀ := QuotientGroup.mk' (abelianFirstTopEtaleGeometric sigma sigma' π U r : Subgroup G) x
  change F (F.symm (E (R x₀))) = _
  exact F.apply_symm_apply _

end MarkedTopCovers

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ c))
  (sigma sigma' : Set ℕ)

local notation "z" => y ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "πg" => tameArithmeticProjection k κ c j
  (y ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c))
local notation "r" => geometricTameArithmeticProjection k κ c j y

/-- The top abelian cover pulled back to the original scheme geometric fundamental group. -/
def geometricTameTopCoverEtaleSubgroup
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' πg)) :
    OpenNormalSubgroup (π₁ᵉᵗ(y)) :=
  TwoPrimeSet.abelianFirstTopEtaleGeometric sigma sigma' πg U r

/-- The actual scheme geometric deck quotient is the intrinsic first arithmetic deck group. -/
def geometricTameTopCoverEtaleDeckEquiv
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' πg)) :
    (π₁ᵉᵗ(y) ⧸ (geometricTameTopCoverEtaleSubgroup k κ c j y sigma sigma' U :
      Subgroup (π₁ᵉᵗ(y)))) ≃ₜ* TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' πg U :=
  TwoPrimeSet.abelianFirstTopEtaleDeckEquiv sigma sigma' πg U r
    (geometricTameArithmeticProjection_surjective k κ c j y)

/-- The arithmetic étale group of the top cover before tame restriction. -/
def geometricTameTopCoverArithmeticEtaleSubgroup
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' πg)) :
    OpenNormalSubgroup (π₁ᵉᵗ(z)) :=
  TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' πg U (tameProjection c j z)

/-- The arithmetic étale preimage induces the specified original scheme geometric cover. -/
theorem geometricTameTopCoverArithmeticEtaleSubgroup_geometric
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' πg)) :
    (geometricTameTopCoverArithmeticEtaleSubgroup k κ c j y sigma sigma' U :
      Subgroup (π₁ᵉᵗ(z))).comap
      (fundamentalGroupHom (Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)) y).toMonoidHom =
      (geometricTameTopCoverEtaleSubgroup k κ c j y sigma sigma' U : Subgroup (π₁ᵉᵗ(y))) := by
  ext d
  change tameProjection c j z
    (fundamentalGroupHom (Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)) y d) ∈
      TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' πg U ↔
    r d ∈ TwoPrimeSet.abelianFirstOpenDeckOriginalKernel sigma sigma' πg U
  rw [← geometricTameArithmeticProjection_apply k κ c j y d]
  change r d ∈ (TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' πg U :
    Subgroup (π₁ᵗ(c, j, z))).comap (ContinuousMonoidHom.toMonoidHom πg).ker.subtype ↔ _
  rw [TwoPrimeSet.abelianFirstTopCoverOriginal_geometric sigma sigma' πg U]
  rfl

end EtaleFundamentalGroups.Tame
