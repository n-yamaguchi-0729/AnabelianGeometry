/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.FiniteFlatKernelSpectrum
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimarySpecializationValuationMonodromy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimePowerMultiplicationMonodromy

/-! # The original abelian scheme specialization kernel on Tate monodromy -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra WithConv
open AlgebraicGeometry.FiniteEtale GoodReductionJacobian.ConstantQuotientTateReduction
open scoped TensorProduct FiniteGroupFunctions

universe u

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

attribute [local instance] instIsProperBaseChangeStrAlgebraMap instSmoothBaseChangeStrAlgebraMap

variable {R Ω : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)]
  [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
  {J : Scheme.{u}} {f : J ⟶ Spec (.of R)} [IsProper f] [Smooth f] [GeometricallyConnected f]
  (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
  (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]

local notation "k" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R Ω
local notation "Gη" => RelativeGroupLaw.baseChange (Spec.algebraMap R Ω) G
local notation "hcη" => IsCommutative.baseChange (Spec.algebraMap R Ω) hc
local notation "xη" => Subtype.val
  (RelativeGroupLaw.one Gη (𝟙 (Spec (CommRingCat.of Ω))))

/-- The finite-level Tate reduction of generic monodromy vanishes on the
actual geometric specialization kernel. The finite étale factor used to
detect the reduction is constructed from the original multiplication map. -/
theorem valuationReduction_genericMultiplicationMonodromy_eq_zero
    (hA : AbelianSchemePropertyBundle R f) (n : ℕ+) (hn : IsUnit ((n : ℕ) : Ω))
    {L Ωs : Type u} [Field L] [IsSepClosed L] [Field Ωs]
    (s : Spec (.of L) ⟶ Spec (.of R)) (ι : k →+* L)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (xs : Spec (.of Ωs) ⟶ pullback f s)
    (path : fiber (xη ≫ pullback.fst f η) ≅ fiber (xs ≫ pullback.fst f s))
    (γ : π₁ᵉᵗ(xη))
    (hγ : properCompleteGeometricSpecializationHom R f s ι hs η xη xs path γ = 1) :
    valuationSpecialization V G hc
      (genericTorsionToOriginal G hc n (monodromy Gη hcη (primaryUnitIndex n hn) γ)).val = 0 := by
  obtain ⟨B, hRing, hHopf, hFinite, hFlat, _, EB, points, hEB, hPoint, hMul, hNat⟩ :=
    G.exists_finiteFlatHopf_originalMultiplicationKernel hc hA n
  let : CommRing B := hRing
  let : HopfAlgebra R B := hHopf
  have : Module.Finite R B := hFinite
  have : Module.Flat R B := hFlat
  let P := WithConv ((k ⊗[R] B) →ₐ[k] k)
  let : Fintype P :=
    @Fintype.ofFinite P (HopfAlgebra.finite_convolutionRationalPoints k (k ⊗[R] B))
  let : Bialgebra R (P → R) := FiniteGroupFunctions.instBialgebra R P
  obtain ⟨χ, hχ⟩ := exists_constantResidueQuotient R B
  let π := G.schemeKerConstantMap n EB hEB (χ : (P → R) →ₐ[R] B)
  have hKer := G.isFinite_and_flat_schemeKerStr_of_ne_zero hc hA n n.ne_zero
  have : IsFinite (G.schemeKerStr n) := hKer.1
  have : IsAffineHom (G.schemeKerStr n) := inferInstance
  let LP := specHopfRelativeGroupLaw (R := R) (F := P → R)
  have hπ : (G.schemeKerLaw hc n).IsHom LP π :=
    hopfCoordinateSpecMap_isHom (G.schemeKerLaw hc n) EB χ π rfl points hPoint hMul
  have hN := G.isFinite_and_flat_schemeNsmul_of_ne_zero hc hA n n.ne_zero
  have : IsFinite (G.schemeNsmul n) := hN.1
  have : Flat (G.schemeNsmul n) := hN.2
  have : IsLocallyNoetherian J := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation (G.schemeNsmul n) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : ConnectedSpace (Spec (.of R)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  have : ConnectedSpace J := GeometricallyConnected.connectedSpace f f.isOpenMap
  have : Surjective (G.schemeNsmul n) := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    exact IsClopen.eq_univ ⟨(G.schemeNsmul n).isClosedMap.isClosed_range,
      (G.schemeNsmul n).isOpenMap.isOpen_range⟩ (Set.range_nonempty _)
  obtain ⟨D⟩ := G.nonempty_constantMultiplicationFactor_of_coordinates n EB hEB
    (χ : (P → R) →ₐ[R] B) hc LP hπ (fun x : P => x.ofConv) hχ
  obtain ⟨E, hE, hPts⟩ := exists_originalTorsionCoordinateComparison G hc n
    EB points hPoint hMul hNat
  exact valuationSpecialization_unitMonodromy_eq_zero_of_properSpecialization_eq_one
    G hc n V hn EB hEB χ hχ D E hE (hPts Ω) s ι hs xs path γ hγ

variable (p : ℕ) [Fact p.Prime]

/-- Geometric specialization kills no Tate coordinate beyond actual
valuation reduction on the original abelian scheme. -/
theorem valuationTateSpecialization_genericPrimePowerMonodromy_kernel
    (hA : AbelianSchemePropertyBundle R f) (hp : IsUnit (p : Ω))
    {L Ωs : Type u} [Field L] [IsSepClosed L] [Field Ωs]
    (s : Spec (.of L) ⟶ Spec (.of R)) (ι : k →+* L)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (xs : Spec (.of Ωs) ⟶ pullback f s)
    (path : fiber (xη ≫ pullback.fst f η) ≅ fiber (xs ≫ pullback.fst f s))
    (γ : π₁ᵉᵗ(xη))
    (hγ : properCompleteGeometricSpecializationHom R f s ι hs η xη xs path γ = 1) :
    valuationTateSpecialization V G hc p (genericPrimePowerMonodromy G hc p hp γ) = 0 := by
  apply valuationTateSpecialization_genericPrimePowerMonodromy_eq_zero G hc p hp V γ
  intro m
  let n := primePowerUnitIndex p hp m
  exact valuationReduction_genericMultiplicationMonodromy_eq_zero
    G hc V hA n.val n.property s ι hs xs path γ hγ

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

attribute [local instance] instIsProperBaseChangeStrAlgebraMap instSmoothBaseChangeStrAlgebraMap

variable {R Ω : Type u} [CommRing R] [Field Ω] [CharZero Ω] [Algebra R Ω] [IsSepClosed Ω]
  {J : Scheme.{u}} {f : J ⟶ Spec (.of R)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "η" => Spec.algebraMap R Ω
local notation "Gη" => RelativeGroupLaw.baseChange (Spec.algebraMap R Ω) G
local notation "hcη" => IsCommutative.baseChange (Spec.algebraMap R Ω) hc
local notation "xη" => Subtype.val
  (RelativeGroupLaw.one Gη (𝟙 (Spec (CommRingCat.of Ω))))

/-- Monodromy written on the original group scheme agrees with the native
continuous prime-power monodromy by the actual coefficient projection. -/
theorem genericPrimePowerMonodromy_eq_map (hp : IsUnit (p : Ω)) (γ : π₁ᵉᵗ(xη)) :
    genericPrimePowerMonodromy G hc p hp γ = TateModule.map p
      (G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)).toAddMonoidHom
      (toPrimePowerTateHom p Gη hcη γ).toAdd := by
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  apply Subtype.ext
  funext n
  change TateModule.proj p (G.AlgPoints hc Ω) n (genericPrimePowerMonodromy G hc p hp γ) =
    E (TateModule.proj p (RelativeGroupLaw.AlgPoints Gη hcη Ω) n
      (toPrimePowerTateHom p Gη hcη γ).toAdd)
  rw [genericPrimePowerMonodromy_coordinate, toPrimePowerTateHom_proj]
  rfl

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
