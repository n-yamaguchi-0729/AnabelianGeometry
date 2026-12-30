/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.PrimePowerProP
public import Nyll.AbelianVarieties.Tate.PrimePowerMapContinuity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OriginalPrimaryReductionMonodromy
public import Nyll.ProCGroups.Abelian.ContinuousMapToPadicModule
public import Nyll.ProCGroups.Abelian.AbelianProPAcrossUniverses

/-! # Actual p-adic linear generic multiplication monodromy -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups ProCGroups.Abelian

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

attribute [local instance] instIsProperBaseChangeStrAlgebraMap instSmoothBaseChangeStrAlgebraMap

universe u

variable {R Ω : Type} [CommRing R] [Field Ω] [CharZero Ω] [Algebra R Ω] [IsSepClosed Ω]
  {J : Scheme} {f : J ⟶ Spec (.of R)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "η" => Spec.algebraMap R Ω
local notation "Gη" => RelativeGroupLaw.baseChange (Spec.algebraMap R Ω) G
local notation "hcη" => IsCommutative.baseChange (Spec.algebraMap R Ω) hc
local notation "xη" => Subtype.val (RelativeGroupLaw.one Gη (𝟙 (Spec (CommRingCat.of Ω))))

/-- The generic monodromy, viewed on original points, is a continuous homomorphism. -/
def originalPrimePowerTateHom :
    π₁ᵉᵗ(xη) →ₜ* Multiplicative (TateModule p (G.AlgPoints hc Ω)) := by
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  let a : Multiplicative (TateModule p (RelativeGroupLaw.AlgPoints Gη hcη Ω)) →ₜ*
      Multiplicative (TateModule p (G.AlgPoints hc Ω)) :=
    ⟨(TateModule.map p E.toAddMonoidHom).toAddMonoidHom.toMultiplicative,
      TateModule.continuous_primePowerMap p E.toAddMonoidHom⟩
  exact a.comp (toPrimePowerTateHom p Gη hcη)

/-- The continuous map has the same coordinates as the reduction computation. -/
theorem originalPrimePowerTateHom_apply (γ : π₁ᵉᵗ(xη)) :
    (originalPrimePowerTateHom G hc p γ).toAdd =
      genericPrimePowerMonodromy G hc p
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) γ :=
  (genericPrimePowerMonodromy_eq_map G hc p _ γ).symm

/-- Generic monodromy on the original points realizes every Tate sequence. -/
theorem originalPrimePowerTateHom_surjective [GeometricallyConnected f] :
    Function.Surjective (originalPrimePowerTateHom (Ω := Ω) G hc p) := by
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  have : GeometricallyConnected (baseChangeStr η f) :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd f η))
  intro y
  obtain ⟨x, hx⟩ := (TateModule.congr p E).surjective y.toAdd
  obtain ⟨γ, hγ⟩ := toPrimePowerTateHom_surjective p Gη hcη (Multiplicative.ofAdd x)
  refine ⟨γ, ?_⟩
  change Multiplicative.ofAdd (TateModule.congr p E (toPrimePowerTateHom p Gη hcη γ).toAdd) = y
  rw [hγ]
  exact congrArg Multiplicative.ofAdd hx

omit [IsSepClosed Ω] in
/-- The actual generic torsion coordinate groups are finite. -/
theorem finite_originalPrimePowerTorsion (n : ℕ) :
    Finite (torsionLevel (G.AlgPoints hc Ω) ((⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+) ^ n)) := by
  let j : ℕ+ := (⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+) ^ n
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  have : Finite (torsionLevel (RelativeGroupLaw.AlgPoints Gη hcη Ω) j) :=
    RelativeGroupLaw.finite_torsionLevel_of_isUnit Gη hcη Ω j (unitIndex_charZero j)
  let h : torsionLevel (G.AlgPoints hc Ω) j →
      torsionLevel (RelativeGroupLaw.AlgPoints Gη hcη Ω) j := fun t =>
    ⟨E.symm t.val, by
      change (j : ℕ) • E.symm t.val = 0
      have ht : (j : ℕ) • t.val = 0 := t.property
      rw [← map_nsmul, ht, map_zero]⟩
  apply Finite.of_injective h
  intro x y he
  exact Subtype.ext (E.symm.injective (congrArg Subtype.val he))

/-- A surjective generic fundamental-group map followed by the actual Tate
monodromy descends to a surjective p-adic linear map on its original quotient. -/
theorem exists_originalPrimePowerTateLinear
    [GeometricallyConnected f]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (a : H →ₜ* π₁ᵉᵗ(xη)) (ha : Function.Surjective a) :
    ∃ A : Additive (AbelianProPQuotient p H) →ₗ[ℤ_[p]] TateModule p (G.AlgPoints hc Ω),
      Function.Surjective A ∧ ∀ h,
        A (Additive.ofMul (AbelianProPQuotient.mk p H h)) =
          (originalPrimePowerTateHom G hc p (a h)).toAdd := by
  let : T2Space (TateModule p (G.AlgPoints hc Ω)) :=
    (TateModule.restrictedHomeomorph (G.AlgPoints hc Ω) p).symm.t2Space
  let : T2Space (Multiplicative (TateModule p (G.AlgPoints hc Ω))) :=
    (Homeomorph.ofAdd (X := TateModule p (G.AlgPoints hc Ω))).t2Space
  let b := (originalPrimePowerTateHom G hc p).comp a
  let hp := TateModule.hasPGroupOpenNormalBasis_of_finite_levels p (G.AlgPoints hc Ω)
    (finite_originalPrimePowerTorsion G hc p)
  let c := AbelianProPQuotient.liftAcrossUniverses p b hp
  have hRep (h : H) :
      (c (AbelianProPQuotient.mk p H h)).toAdd = (b h).toAdd :=
    congrArg Multiplicative.toAdd (AbelianProPQuotient.liftAcrossUniverses_apply_mk p b hp h)
  refine ⟨AbelianProPQuotient.continuousMapToPadicModule p c, ?_, hRep⟩
  intro x
  obtain ⟨γ, hγ⟩ := originalPrimePowerTateHom_surjective G hc p (Multiplicative.ofAdd x)
  obtain ⟨h, rfl⟩ := ha γ
  exact ⟨Additive.ofMul (AbelianProPQuotient.mk p H h),
    (hRep h).trans (congrArg Multiplicative.toAdd hγ)⟩

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
