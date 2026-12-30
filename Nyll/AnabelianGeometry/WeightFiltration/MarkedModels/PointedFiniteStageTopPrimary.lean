module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedFiniteStageTameCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.TameTopPointedPrimary
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.FieldTheory.KrullTopology

/-! # The primary group in the actual arithmetic and geometric top models -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
  (sigma sigma' : Set ℕ)

local notation "π" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x

variable (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
  (tameArithmeticProjection k κ c j x)))

local notation "H" => TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' π U
local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U t

variable (M : PointedFiniteStageCover k κ E (j ≫ c) x
  (TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' (tameArithmeticProjection k κ c j x) U
    (tameProjection c j x)).toOpenSubgroup)

local notation "b" => Spec.algebraMap k E
local notation "ψ" => Spec.algebraMap E κ
local notation "aE" => Limits.pullback.snd b (j ≫ c)
local notation "dE" => Limits.pullback.fst b (j ≫ c)
local notation "a" => M.cover.hom ≫ aE
local notation "d" => M.cover.hom ≫ dE
local notation "p" => finiteStageGeometricCoverMap k κ E (j ≫ c) M.cover
local notation "B" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' π U

omit [CompactSpace X] [QuasiSeparatedSpace X] in
private theorem exists_finiteStageArithmeticPrimaryCoordinates
    (y : Spec (.of Ω) ⟶ M.cover.left) (hz : y = M.point)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    let r := arithmeticFundamentalGroupHom E κ d y
    let D := r.toMonoidHom.ker
    let _ : T1Space Gal(κ/E) := @T2Space.t1Space _ (krullTopology E κ)
      (krullTopology_t2 (K := E) (L := κ))
    let _ : CompactSpace D := ProCGroups.ContinuousMonoidHom.compactSpace_ker r
    let R := finiteStageCoverTameRepresentative k κ E c j x sigma sigma' U M y hz
    ∃ A : AbelianProPQuotient ℓ D ≃ₜ* AbelianProPQuotient ℓ B,
      (∀ g v, A (TwoPrimeSet.primaryConjugation ℓ D g v) =
        TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π U ℓ (R g) (A v)) ∧
      ∀ s : D, ∃ v : B, v.val.val = R s.val ∧
        A (AbelianProPQuotient.mk ℓ D s) = AbelianProPQuotient.mk ℓ B v := by
  intro r D _t1 _compact R
  have ha : a ≫ j ≫ c = d ≫ b := by
    simp only [Category.assoc]
    exact congrArg (fun q => M.cover.hom ≫ q) Limits.pullback.condition.symm
  let e : π₁ᵉᵗ(y) ≃ₜ* (N : Subgroup π₁ᵉᵗ(x)) :=
    finiteStageCoverGroupEquivAt k κ E c j x sigma sigma' U M y hz
  have hy : y ≫ a = x := finiteStageCover_over_original k κ E c j x sigma sigma' U M y hz
  let he := finiteStageCoverGroupEquivAt_apply k κ E c j x sigma sigma' U M y hz
  let A : AbelianProPQuotient ℓ D ≃ₜ* AbelianProPQuotient ℓ B :=
    topCoverArithmeticPrimaryEquiv k κ E c j (W := M.cover.left)
    a d ha y x hy sigma sigma' U e he ℓ hℓ
  refine ⟨A, ?_, ?_⟩
  · intro g v
    exact topCoverArithmeticPrimaryEquiv_conjugation k κ E c j (W := M.cover.left)
      a d ha y x hy sigma sigma' U e he ℓ hℓ g v
  intro s
  exact topCoverArithmeticPrimaryEquiv_apply_mk k κ E c j (W := M.cover.left)
    a d ha y x hy sigma sigma' U e he ℓ hℓ s

variable [CompactSpace M.cover.left] [QuasiSeparatedSpace M.cover.left]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap E κ)
    (M.cover.hom ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c)) : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]

private theorem finiteStageTopGeometricRepresentative
    (z : Spec (.of Ω) ⟶ Limits.pullback ψ d)
    (hz : z ≫ Limits.pullback.snd ψ d = M.point)
    (hx : (z ≫ p) ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c) = x)
    (g : π₁ᵉᵗ(z)) :
    let y := z ≫ Limits.pullback.snd ψ d
    let G := geometricFundamentalGroupKernelEquiv E κ M.cover.left d z
    finiteStageCoverTameRepresentative k κ E c j x sigma sigma' U M y hz (G g).val =
      (pointedGeometricTameArithmeticProjection k κ c j (z ≫ p) x hx
        (fundamentalGroupHom p z g)).val := by
  intro y G
  let pX := Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
  let pW := Limits.pullback.snd ψ d
  have hy : y ≫ a = x := finiteStageCover_over_original k κ E c j x sigma sigma' U M y hz
  have h : p ≫ pX = pW ≫ a := finiteStageGeometricCoverMap_comp k κ E (j ≫ c) M.cover
  have hsq : pointedFundamentalGroupHom pX (z ≫ p) x hx (fundamentalGroupHom p z g) =
      pointedFundamentalGroupHom a y x hy (G g).val :=
    DFunLike.congr_fun
      (pointedFundamentalGroupHom_cover_commutes a p pW pX h z y (z ≫ p) x rfl rfl hx hy) g
  have he := finiteStageCoverGroupEquivAt_apply k κ E c j x sigma sigma' U M y hz (G g).val
  exact (congrArg t (he.trans hsq.symm)).trans
    (pointedGeometricTameArithmeticProjection_apply k κ c j (z ≫ p) x hx
      (fundamentalGroupHom p z g)).symm

/-- The actual finite-stage cover has the original arithmetic primary group
and both the actual Galois and geometric representative formulas. -/
theorem exists_finiteStageTopPrimaryCoordinates
    (z : Spec (.of Ω) ⟶ Limits.pullback ψ d)
    (hz : z ≫ Limits.pullback.snd ψ d = M.point)
    (hx : (z ≫ p) ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c) = x)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    let y := z ≫ Limits.pullback.snd ψ d
    let r := arithmeticFundamentalGroupHom E κ d y
    let D := (r).toMonoidHom.ker
    let _ : T1Space Gal(κ/E) := @T2Space.t1Space _ (krullTopology E κ)
      (krullTopology_t2 (K := E) (L := κ))
    let _ : CompactSpace D := ProCGroups.ContinuousMonoidHom.compactSpace_ker r
    let R := finiteStageCoverTameRepresentative k κ E c j x sigma sigma' U M y hz
    let f := pointedGeometricTameArithmeticProjection k κ c j (z ≫ p) x hx
    ∃ A : AbelianProPQuotient ℓ D ≃ₜ* AbelianProPQuotient ℓ B,
      (∀ g v, A (TwoPrimeSet.primaryConjugation ℓ D g v) =
        TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π U ℓ (R g) (A v)) ∧
      ∀ g : π₁ᵉᵗ(z), ∃ v : B, v.val = f (fundamentalGroupHom p z g) ∧
        A (geometricPrimaryArithmeticKernelEquiv E κ (X := M.cover.left) d z ℓ
          (AbelianProPQuotient.mk ℓ (π₁ᵉᵗ(z)) g)) =
          AbelianProPQuotient.mk ℓ B v := by
  intro y r D _t1 _compact R f
  have hcoordinates := exists_finiteStageArithmeticPrimaryCoordinates
    k κ E c j x sigma sigma' U M y hz ℓ hℓ
  obtain ⟨A, hconj, hrep⟩ := hcoordinates
  refine ⟨A, hconj, ?_⟩
  intro g
  let G : π₁ᵉᵗ(z) ≃ₜ* D := geometricFundamentalGroupKernelEquiv E κ M.cover.left d z
  let s : D := G g
  have representative : ∃ v : B, v.val.val = R s.val ∧
      A (AbelianProPQuotient.mk ℓ D s) = AbelianProPQuotient.mk ℓ B v := by
    with_reducible exact hrep s
  obtain ⟨v, hv, hclass⟩ := representative
  refine ⟨v, Subtype.ext (hv.trans ?_), ?_⟩
  · exact finiteStageTopGeometricRepresentative k κ E c j x sigma sigma' U M z hz hx g
  change A (TwoPrimeSet.primaryCongr ℓ G (AbelianProPQuotient.mk ℓ (π₁ᵉᵗ(z)) g)) = _
  exact (congrArg A (TwoPrimeSet.primaryCongr_apply_mk ℓ G g)).trans hclass

end EtaleFundamentalGroups.Tame
