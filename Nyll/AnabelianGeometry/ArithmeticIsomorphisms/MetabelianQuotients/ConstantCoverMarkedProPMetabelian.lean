module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ConstantCoverProPMetabelian
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology

/-!
# A marked isomorphism restricted to two actual constant covers

The two actual corrected comparisons transport the original marked
pro-p metabelian isomorphism to the native finite constant covers,
retaining its value on the original representatives.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

local instance compactMarkedConstantCoverKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E] [hSepE : IsSepClosure E κ]
  [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (p : ℕ) [Fact p.Prime]

local notation "fixGroup" => nativeConstantCoverFixingGroup k κ E
local notation "aE" => KummerTheory.fixingSubgroupContinuousEquiv E
local notation "restrictGalois" => nativeConstantCoverRestriction k κ E

variable {X₁ X₂ : Scheme.{u}} [hX₁ : ConnectedSpace X₁] [hX₂ : ConnectedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  [hGeom₁ : GeometricallyConnected f₁] [hGeom₂ : GeometricallyConnected f₂]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (xi₁ : Spec (.of Ω₁) ⟶ X₁) (xi₂ : Spec (.of Ω₂) ⟶ X₂)

local notation "q₁" => arithmeticFundamentalGroupHom k κ f₁ xi₁
local notation "q₂" => arithmeticFundamentalGroupHom k κ f₂ xi₂
local notation "qE₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁)
  (arithmeticConstantFieldLift k E κ f₁ xi₁)
local notation "qE₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂)
  (arithmeticConstantFieldLift k E κ f₂ xi₂)

/-- Restrict the specified pro-p metabelian arithmetic isomorphism to the
native finite constant covers. The formula on representatives relates the
restricted comparison to the original isomorphism through the same two
comparison corrections, including on geometric elements. -/
theorem exists_constantCover_markedProPMetabelianEquiv :
    let π₁ := q₁
    let π₂ := q₂
    let πE₁ := qE₁
    let πE₂ := qE₂
    let G := fixGroup
    let a : G ≃ₜ* Gal(κ/E) := aE
    let I₁ := constantCoverGroupEquivArithmeticPreimage k κ E f₁ xi₁ G rfl
    let I₂ := constantCoverGroupEquivArithmeticPreimage k κ E f₂ xi₂ G rfl
    let r₁ := arithmeticProPMetabelianProjection p π₁
    let r₂ := arithmeticProPMetabelianProjection p π₂
    let rE₁ := arithmeticProPMetabelianProjection p πE₁
    let rE₂ := arithmeticProPMetabelianProjection p πE₂
    let M₁ := arithmeticProPMetabelianMk p π₁
    let M₂ := arithmeticProPMetabelianMk p π₂
    let ME₁ := arithmeticProPMetabelianMk p πE₁
    let ME₂ := arithmeticProPMetabelianMk p πE₂
    ∀ (Φ : ArithmeticProPMetabelianQuotient p π₁ ≃ₜ* ArithmeticProPMetabelianQuotient p π₂),
      (∀ z, r₂ (Φ z) = r₁ z) →
      ∃ (c₁ : arithmeticPreimage π₁ G) (c₂ : arithmeticPreimage π₂ G)
        (ΦE : ArithmeticProPMetabelianQuotient p πE₁ ≃ₜ*
          ArithmeticProPMetabelianQuotient p πE₂),
        reparametrizedArithmetic π₁ G a c₁ =
          arithmeticConstantFieldComparisonOverE k E κ f₁ xi₁ ∧
        reparametrizedArithmetic π₂ G a c₂ =
          arithmeticConstantFieldComparisonOverE k E κ f₂ xi₂ ∧
        (∀ z, rE₂ (ΦE z) = rE₁ z) ∧
        ∀ x y, ΦE (ME₁ x) = ME₂ y ↔
          Φ (M₁ (c₁ * I₁ x * c₁⁻¹).val) = M₂ (c₂ * I₂ y * c₂⁻¹).val := by
  intro π₁ π₂ πE₁ πE₂ G a I₁ I₂ r₁ r₂ rE₁ rE₂ M₁ M₂ ME₁ ME₂ Φ hΦ
  let d₁ := arithmeticConstantFieldComparisonOverE k E κ f₁ xi₁
  let d₂ := arithmeticConstantFieldComparisonOverE k E κ f₂ xi₂
  let r := restrictGalois
  let D₁ : ConstantCoverProPMetabelianData p π₁ πE₁ G I₁ a d₁ r :=
    nativeConstantCoverProPMetabelianData k κ E p f₁ xi₁
      (hSepE := hSepE) (hFE := hFE) (hX := hX₁) (hGeom := hGeom₁)
  let D₂ : ConstantCoverProPMetabelianData p π₂ πE₂ G I₂ a d₂ r :=
    nativeConstantCoverProPMetabelianData k κ E p f₂ xi₂
      (hSepE := hSepE) (hFE := hFE) (hX := hX₂) (hGeom := hGeom₂)
  let b₁ : ArithmeticProPMetabelianQuotient p πE₁ ≃ₜ* G.toSubgroup.comap r₁.toMonoidHom :=
    D₁.equiv
  let b₂ : ArithmeticProPMetabelianQuotient p πE₂ ≃ₜ* G.toSubgroup.comap r₂.toMonoidHom :=
    D₂.equiv
  let e := markedArithmeticPreimageEquiv Φ r₁.toMonoidHom r₂.toMonoidHom hΦ G.toSubgroup
  let ΦE := b₁.trans (e.trans b₂.symm)
  have hcmp (z : ArithmeticProPMetabelianQuotient p πE₁) :
      (b₂ (ΦE z)).val = Φ (b₁ z).val :=
    congrArg Subtype.val (b₂.apply_symm_apply (e (b₁ z)))
  have hΦE (z : ArithmeticProPMetabelianQuotient p πE₁) : rE₂ (ΦE z) = rE₁ z := by
    apply nativeConstantCoverRestriction_injective k κ E
    calc
      r (rE₂ (ΦE z)) = r₂ (b₂ (ΦE z)).val := (D₂.strictLabel (ΦE z)).symm
      _ = r₂ (Φ (b₁ z).val) := congrArg r₂ (hcmp z)
      _ = r₁ (b₁ z).val := hΦ (b₁ z).val
      _ = r (rE₁ z) := D₁.strictLabel z
  refine ⟨D₁.full.correction, D₂.full.correction, ΦE,
    D₁.full.correctionLabel, D₂.full.correctionLabel, hΦE, ?_⟩
  intro x y
  have hx := (hcmp (ME₁ x)).trans (congrArg Φ (D₁.onRepresentatives x))
  have hy := D₂.onRepresentatives y
  constructor
  · intro h
    exact hx.symm.trans ((congrArg (fun z => (b₂ z).val) h).trans hy)
  · intro h
    exact b₂.injective (Subtype.ext (hx.trans (h.trans hy.symm)))

end AnabelianGeometry.ArithmeticIsomorphisms
