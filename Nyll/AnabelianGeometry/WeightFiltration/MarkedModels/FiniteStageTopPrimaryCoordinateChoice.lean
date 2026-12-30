module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedFiniteStageTopPrimary
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.FieldTheory.KrullTopology

/-! # Primary coordinates selected at a literal finite-stage point -/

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

variable [CompactSpace M.cover.left] [QuasiSeparatedSpace M.cover.left]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap E κ)
    (M.cover.hom ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c)) : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]

/-- Select the original primary coordinates and their arithmetic and geometric formulas. -/
noncomputable opaque finiteStageTopPrimaryCoordinates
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
    {A : AbelianProPQuotient ℓ D ≃ₜ* AbelianProPQuotient ℓ B //
      (∀ g v, A (TwoPrimeSet.primaryConjugation ℓ D g v) =
        TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π U ℓ (R g) (A v)) ∧
      ∀ g : π₁ᵉᵗ(z), ∃ v : B, v.val = f (fundamentalGroupHom p z g) ∧
        A (geometricPrimaryArithmeticKernelEquiv E κ (X := M.cover.left) d z ℓ
          (AbelianProPQuotient.mk ℓ _ g)) =
          AbelianProPQuotient.mk ℓ B v} := by
  intro y r D _t1 _compact R f
  have coordinates := exists_finiteStageTopPrimaryCoordinates
    (C := C) (X := X) (Ω := Ω) k κ E c j x sigma sigma' U M z hz hx ℓ hℓ
  exact ⟨coordinates.choose, coordinates.choose_spec⟩

end EtaleFundamentalGroups.Tame
