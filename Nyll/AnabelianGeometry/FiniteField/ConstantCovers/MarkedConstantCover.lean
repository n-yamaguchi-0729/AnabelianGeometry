/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionRestrictionTransport
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Marked mixed isomorphisms on the actual common constant covers

The original marked isomorphism restricts to the same arithmetic subgroup on
both sides. The actual pointed-cover identifications then give a marked mixed
isomorphism over its finite fixed field. Its induced first-quotient map is
exactly the restriction of the original first-quotient map.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
  (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
  {ΩX ΩY : Type u} [Field ΩX] [Field ΩY] [IsSepClosed ΩX] [IsSepClosed ΩY]
  (xiX : Spec (.of ΩX) ⟶ X) (xiY : Spec (.of ΩY) ⟶ Y)
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)
  (sigma : Set ℕ)

local notation "πX" => arithmeticFundamentalGroupHom k κ fX xiX
local notation "πY" => arithmeticFundamentalGroupHom k κ fY xiY
local notation "πEX" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) fX)
  (arithmeticConstantFieldLift k E κ fX xiX)
local notation "πEY" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) fY)
  (arithmeticConstantFieldLift k E κ fY xiY)

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ fX xiX).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ fY xiY).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ fY xiY) (e x) =
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ fX xiX) x)

local notation "ΦX" => constantCoverMixedQuotientEquiv k κ E fX xiX G hfix a ha sigma
local notation "ΦY" => constantCoverMixedQuotientEquiv k κ E fY xiY G hfix a ha sigma
local notation "φX" => constantCoverFirstQuotientEquiv k κ E fX xiX G hfix a ha
local notation "φY" => constantCoverFirstQuotientEquiv k κ E fY xiY G hfix a ha
local notation "R" => arithmeticPreimageEquiv e he G
local notation "e₁" => firstEquivOfMarked sigma πX πY e he
local notation "he₁" => firstEquivOfMarked_over_base sigma πX πY e he

/-- The marked mixed isomorphism on the two actual constant-field covers. -/
def constantCoverMarkedEquiv :
    ArithmeticQuotient sigma (πEX).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πEY).toMonoidHom.ker :=
  (ΦX).trans ((R).trans (ΦY).symm)

/-- The covering isomorphism preserves the actual arithmetic map over the
same finite fixed field, with its original chosen labels. -/
theorem constantCoverMarkedEquiv_over_base
    (x : ArithmeticQuotient sigma (πEX).toMonoidHom.ker) :
    arithmeticProjection sigma πEY
        (constantCoverMarkedEquiv k κ E fX fY xiX xiY G hfix a ha sigma e he x) =
      arithmeticProjection sigma πEX x := by
  let y := constantCoverMarkedEquiv k κ E fX fY xiX xiY G hfix a ha sigma e he x
  have hxy : ΦY y = R (ΦX x) := (ΦY).apply_symm_apply (R (ΦX x))
  have hy := constantCoverMixedQuotientEquiv_arithmetic
    k κ E fY xiY G hfix a ha sigma y
  have hx := constantCoverMixedQuotientEquiv_arithmetic
    k κ E fX xiX G hfix a ha sigma x
  exact hy.symm.trans ((congrArg (reparametrizedArithmetic
    (arithmeticProjection sigma πY) G a) hxy).trans
      ((arithmeticPreimageEquiv_reparametrizedArithmetic e he G a (ΦX x)).trans hx))

/-- The induced first map retains the restriction of the original entire
first quotient, rather than replacing it with a pro-Sigma first layer. -/
theorem constantCoverMarkedEquiv_first
    (x : ArithmeticFirstQuotient (πEX).toMonoidHom.ker) :
    φY (firstEquivOfMarked sigma πEX πEY
        (constantCoverMarkedEquiv k κ E fX fY xiX xiY G hfix a ha sigma e he)
        (constantCoverMarkedEquiv_over_base k κ E fX fY xiX xiY G hfix a ha sigma e he) x) =
      arithmeticPreimageEquiv e₁ he₁ G (φX x) := by
  obtain ⟨z, hz⟩ := firstProjection_surjective (πEX).toMonoidHom.ker sigma x
  rw [← hz]
  apply Subtype.ext
  simp only [firstEquivOfMarked_firstProjection, constantCoverMixedQuotientEquiv_firstProjection]
  let y := constantCoverMarkedEquiv k κ E fX fY xiX xiY G hfix a ha sigma e he z
  have hy : ΦY y = R (ΦX z) := (ΦY).apply_symm_apply (R (ΦX z))
  change firstProjection (πY).toMonoidHom.ker sigma (ΦY y) =
    e₁ (φX (firstProjection (πEX).toMonoidHom.ker sigma z))
  rw [hy, arithmeticPreimageEquiv_coe]
  rw [constantCoverMixedQuotientEquiv_firstProjection,
    firstEquivOfMarked_firstProjection]

/-- The original section, viewed as a full section of the actual constant
cover's entire first quotient via its original pointed identification. -/
def constantCoverCanonicalSection (s : ArithmeticSection (arithmeticFirstProjection πX) G) :
    ArithmeticSection (arithmeticFirstProjection πEX) (⊤ : OpenSubgroup Gal(κ/E)) :=
  (s.reparametrizedSection a).transport (φX).symm (fun x =>
    (constantCoverFirstQuotientEquiv_arithmetic k κ E fX xiX G hfix a ha ((φX).symm x)).symm.trans
      (congrArg (reparametrizedArithmetic (arithmeticFirstProjection πX) G a)
        ((φX).apply_symm_apply x)))

/-- The canonical constant-cover section retains each original section value
and its specified finite constant label. -/
theorem constantCoverCanonicalSection_image
    (s : ArithmeticSection (arithmeticFirstProjection πX) G)
    (g : (⊤ : OpenSubgroup Gal(κ/E))) :
    φX ((constantCoverCanonicalSection k κ E fX xiX G hfix a ha s).hom g) =
      (s.reparametrizedSection a).hom g :=
  (φX).apply_symm_apply ((s.reparametrizedSection a).hom g)

/-- The induced marked isomorphism on the two actual constant covers carries
their canonical full sections to each other, with the original section fixed. -/
theorem constantCoverCanonicalSection_transport
    (s : ArithmeticSection (arithmeticFirstProjection πX) G) :
    (constantCoverCanonicalSection k κ E fX xiX G hfix a ha s).transport
        (firstEquivOfMarked sigma πEX πEY
          (constantCoverMarkedEquiv k κ E fX fY xiX xiY G hfix a ha sigma e he)
          (constantCoverMarkedEquiv_over_base k κ E fX fY xiX xiY G hfix a ha sigma e he))
        (firstEquivOfMarked_over_base sigma πEX πEY
          (constantCoverMarkedEquiv k κ E fX fY xiX xiY G hfix a ha sigma e he)
          (constantCoverMarkedEquiv_over_base k κ E fX fY xiX xiY G hfix a ha sigma e he)) =
      constantCoverCanonicalSection k κ E fY xiY G hfix a ha (s.transport e₁ he₁) := by
  apply ArithmeticSection.ext
  apply ContinuousMonoidHom.ext
  intro g
  apply (φY).injective
  change φY (firstEquivOfMarked sigma πEX πEY
      (constantCoverMarkedEquiv k κ E fX fY xiX xiY G hfix a ha sigma e he)
      (constantCoverMarkedEquiv_over_base k κ E fX fY xiX xiY G hfix a ha sigma e he)
      ((constantCoverCanonicalSection k κ E fX xiX G hfix a ha s).hom g)) = _
  rw [constantCoverMarkedEquiv_first,
    constantCoverCanonicalSection_image, constantCoverCanonicalSection_image]
  rfl

end AnabelianGeometry.FiniteField.ArithmeticSection
