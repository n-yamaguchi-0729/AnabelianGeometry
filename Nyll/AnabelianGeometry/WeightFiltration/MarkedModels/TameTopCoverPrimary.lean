module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.TameArithmeticCoverPrimaryTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverGeometricSquare
public import Nyll.AnabelianGeometry.WeightFiltration.TameTopGeometricChart
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverLabels
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCoverPrimary
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology

/-! # Identifying the primary group of an actual top cover -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  {W : Scheme.{u}} (a : W ⟶ X) (d : W ⟶ Spec (.of E))
  (ha : a ≫ j ≫ c = d ≫ Spec.algebraMap k E)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ W) (x : Spec (.of Ω) ⟶ X) (hy : y ≫ a = x)
  (sigma sigma' : Set ℕ)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "q" => arithmeticFundamentalGroupHom E κ d y
local notation "t" => tameProjection c j x

variable (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
  (tameArithmeticProjection k κ c j x)))

local notation "H" => TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' πt U
local notation "B" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' πt U
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom q)
local notation "L" => Subgroup.comap (Subgroup.subtype (MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (arithmeticFundamentalGroupHom k κ (j ≫ c) x))))
    (Subgroup.comap (ContinuousMonoidHom.toMonoidHom (tameProjection c j x))
      (TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma'
        (tameArithmeticProjection k κ c j x) U : Subgroup (π₁ᵗ(c, j, x))))
local notation "r" => tameArithmeticGeometricProjection k κ c j x

local instance topCoverArithmeticKernelCompact : CompactSpace D := by
  let h : T2Space (Gal(κ/E)) := krullTopology_t2
  let : T1Space (Gal(κ/E)) := h.t1Space
  exact ContinuousMonoidHom.compactSpace_ker q

variable (e : π₁ᵉᵗ(y) ≃ₜ* Subgroup.comap (tameProjection c j x).toMonoidHom
    (TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma'
      (tameArithmeticProjection k κ c j x) U : Subgroup (π₁ᵗ(c, j, x))))
  (he : ∀ g, (e g).val = pointedFundamentalGroupHom a y x hy g)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

include ha he in
/-- The pointed cover comparison identifies the original arithmetic kernel labels. -/
theorem topCoverKernel_label (g : π₁ᵉᵗ(y)) : q g = 1 ↔ π (e g).val = 1 := by
  have hh := arithmeticCover_pointed_ker_iff k E κ (j ≫ c) d a ha y x hy g
  exact hh.trans (iff_of_eq (congrArg (fun g : π₁ᵉᵗ(x) => π g = 1) (he g).symm))

/-- The retained top-cover geometric subgroup is closed. -/
theorem topCoverPrimary_closed : IsClosed (B : Set ((πt).toMonoidHom.ker)) :=
  ((H).toOpenSubgroup.isClosed).preimage continuous_subtypeVal

local instance topCoverPrimary_originalCompact : CompactSpace L :=
  ((topCoverPrimary_closed k κ c j x sigma sigma' U).preimage (r).continuous
    ).isClosedEmbedding_subtypeVal.compactSpace

/-- The original geometric cover subgroup equals the corresponding tame preimage. -/
def topCoverGeometricFieldRestriction :
    L ≃ₜ* Subgroup.comap (r).toMonoidHom B :=
  { toMulEquiv :=
      { toFun := fun g => ⟨g.val, g.property⟩
        invFun := fun g => ⟨g.val, g.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    continuous_toFun := continuous_subtypeVal.subtype_mk _
    continuous_invFun := continuous_subtypeVal.subtype_mk _ }

include hℓ in
/-- The original top-cover geometric group and its tame image have the same primary
quotient. -/
def topCoverTamePrimaryEquiv : AbelianProPQuotient ℓ L ≃ₜ* AbelianProPQuotient ℓ B :=
  (TwoPrimeSet.primaryCongr ℓ (topCoverGeometricFieldRestriction k κ c j x
    sigma sigma' U)).trans (tameArithmeticCoverPrimaryEquiv k κ c j x ℓ hℓ B
      (topCoverPrimary_closed k κ c j x sigma sigma' U))

private def topCoverTameGeometricMap : L →ₜ* B :=
  (ContinuousMonoidHom.restrictPreimage (r) B).comp
    (ContinuousMonoidHom.ofClass (topCoverGeometricFieldRestriction k κ c j x
      sigma sigma' U))

include hℓ in
private theorem topCoverTamePrimaryEquiv_apply_mk (v : L) :
    topCoverTamePrimaryEquiv k κ c j x sigma sigma' U ℓ hℓ (AbelianProPQuotient.mk ℓ L v) =
      AbelianProPQuotient.mk ℓ B (topCoverTameGeometricMap k κ c j x sigma sigma' U v) := by
  let a : L ≃ₜ* Subgroup.comap (r).toMonoidHom B :=
    topCoverGeometricFieldRestriction k κ c j x sigma sigma' U
  let T : AbelianProPQuotient ℓ (Subgroup.comap (r).toMonoidHom B) ≃ₜ*
      AbelianProPQuotient ℓ B := tameArithmeticCoverPrimaryEquiv k κ c j x ℓ hℓ B
    (topCoverPrimary_closed k κ c j x sigma sigma' U)
  change T (TwoPrimeSet.primaryCongr ℓ a (AbelianProPQuotient.mk ℓ L v)) = _
  rw [TwoPrimeSet.primaryCongr_apply_mk]
  exact tameArithmeticCoverPrimaryEquiv_apply_mk k κ c j x ℓ hℓ B
    (topCoverPrimary_closed k κ c j x sigma sigma' U) (a v)

include hℓ in
private theorem topCoverPrimary_tame_mk (v : L) :
    ∃ b : B, b.val.val = t v.val.val ∧
      topCoverTamePrimaryEquiv k κ c j x sigma sigma' U ℓ hℓ (AbelianProPQuotient.mk ℓ L v) =
        AbelianProPQuotient.mk ℓ B b :=
  ⟨topCoverTameGeometricMap k κ c j x sigma sigma' U v, rfl,
    topCoverTamePrimaryEquiv_apply_mk k κ c j x sigma sigma' U ℓ hℓ v⟩

include ha he hℓ in
/-- Comparing the original arithmetic cover with its actual tame geometric
subgroup gives the primary identification used by the marked covering argument. -/
def topCoverArithmeticPrimaryEquiv : AbelianProPQuotient ℓ D ≃ₜ* AbelianProPQuotient ℓ B :=
  TwoPrimeSet.arithmeticModelCoverPrimaryEquiv (π).toMonoidHom (πt).toMonoidHom
    (t).toMonoidHom (H : Subgroup (π₁ᵗ(c, j, x))) (q).toMonoidHom e
    (topCoverKernel_label k κ E c j a d ha y x hy sigma sigma' U e he) ℓ
    (topCoverTamePrimaryEquiv k κ c j x sigma sigma' U ℓ hℓ)

/-- The original representative is the image under the pointed cover map
and the original tame projection. -/
theorem topCoverArithmeticPrimaryEquiv_apply_mk (g : D) :
    ∃ b : B, b.val.val = t (e g.val).val ∧
      topCoverArithmeticPrimaryEquiv k κ E c j a d ha y x hy sigma sigma' U e he ℓ hℓ
          (AbelianProPQuotient.mk ℓ D g) = AbelianProPQuotient.mk ℓ B b :=
  TwoPrimeSet.arithmeticModelCoverPrimaryEquiv_apply_mk (π).toMonoidHom (πt).toMonoidHom
    (t).toMonoidHom (H : Subgroup (π₁ᵗ(c, j, x))) (q).toMonoidHom e
    (topCoverKernel_label k κ E c j a d ha y x hy sigma sigma' U e he) ℓ
    (topCoverTamePrimaryEquiv k κ c j x sigma sigma' U ℓ hℓ)
    (topCoverPrimary_tame_mk k κ c j x sigma sigma' U ℓ hℓ) g

/-- Arithmetic conjugation is computed on the actual tame geometric cover
using the original pointed map. -/
theorem topCoverArithmeticPrimaryEquiv_conjugation (g : π₁ᵉᵗ(y)) (v : AbelianProPQuotient ℓ D) :
    let A := topCoverArithmeticPrimaryEquiv k κ E c j a d ha y x hy sigma sigma' U e he ℓ hℓ
    let cg := TwoPrimeSet.coverGeometricConjugation (πt).toMonoidHom.ker B (t (e g).val)
      (TwoPrimeSet.arithmeticModelCover_tame_normalizes (πt).toMonoidHom (t).toMonoidHom
        (H : Subgroup (π₁ᵗ(c, j, x))) e g)
    A (TwoPrimeSet.primaryConjugation ℓ D g v) = AbelianProPQuotient.map ℓ cg (A v) := by
  exact TwoPrimeSet.arithmeticModelCoverPrimaryEquiv_conjugation (π).toMonoidHom (πt).toMonoidHom
    (t).toMonoidHom (H : Subgroup (π₁ᵗ(c, j, x))) (q).toMonoidHom e
    (topCoverKernel_label k κ E c j a d ha y x hy sigma sigma' U e he) ℓ
    (topCoverTamePrimaryEquiv k κ c j x sigma sigma' U ℓ hℓ)
    (topCoverPrimary_tame_mk k κ c j x sigma sigma' U ℓ hℓ) g v

end EtaleFundamentalGroups.Tame
