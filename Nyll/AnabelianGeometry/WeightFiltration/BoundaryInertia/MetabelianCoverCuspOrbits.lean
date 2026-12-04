/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspMarking
public import Nyll.AnabelianGeometry.CuspidalInertia.RetainedCoverCuspBoundaryOrbits
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitGaloisAction

/-! # The actual geometric boundary of a retained arithmetic cover -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open IsDedekindDomain
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
    [Algebra (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsSepClosure (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsScalarTower κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    (M : CurveModel κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField)
    (Miso : M.C ≅ pullback c (specMap k κ))
    (hMiso : Miso.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : (pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hfield : algebraMap (pullback (specMap k κ) (i ≫ c) : Scheme).functionField
      (pullback (specMap k κ) (i ≫ c) : Scheme).functionField =
       (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hproj : j ≫ Miso.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    (p : ℕ) [Fact p.Prime]

local notation "Y" => (pullback (specMap k κ) (i ≫ c) : Scheme)
local notation "ξY" => Scheme.genericExtensionMorphism Y Ω
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)
local notation "Δ" => π₁ᵉᵗ(ξY)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Gₘ" => MaxSolvQuot P 2
local notation "q" => arithmeticFundamentalGroupHom k κ (i ≫ c) (ξY ≫ u)
local notation "r" => arithmeticProPMetabelianProjection p q
local notation "e" => geometricProPMetabelianKernelEquiv k κ X (i ≫ c) ξY p
local notation "π" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ))
local notation "D" => retainedCuspInertia k κ c i M j hj hfield Q π
local notation "I" => criterionCuspKernel k κ c i M j hj hfield Q p

include hj hfield hproj hbase hMiso in
/-- The geometric subgroup of the original arithmetic cover cuts out its
actual geometric boundary from the intrinsic metabelian cusp lifts.
The finite normalization and its projection use the same pointed cover. -/
theorem metabelian_marked_exists_coverCuspOrbitEquiv
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (H : Subgroup (ArithmeticProPMetabelianQuotient p q))
    (W : FiniteEtale Y) [IsConnected W]
    (w : (fiber ξY).obj W) :
    let K₀ := (r).toMonoidHom.ker
    let H₀ := H.subgroupOf K₀
    let m := (e).toMonoidHom.comp (proPMetabelianMk p Δ).toMonoidHom
    let J := fun s => (I s).toSubgroup
    let L := arithmeticCuspLifts K₀ (fun s => (J s).map K₀.subtype)
    let hR := metabelian_marked_cuspLifts_conj k κ c i M Miso hMiso j hj hfield
      hproj hbase Q p hthree hconst hactual halign
    let : MulAction (ArithmeticProPMetabelianQuotient p q) L :=
      arithmeticCuspLiftAction K₀ _ hR
    let t := arithmeticCuspMark K₀ J
    ∀ (_hW : MulAction.stabilizer Δ w = H₀.comap m),
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := (Y).functionField
    let V := W.left.functionField
    let : Algebra F V := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F V := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable F V := isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom ξY W w
    let f := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra V Ω := f.toRingHom.toAlgebra
    let : IsScalarTower F V Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (f.commutes a).symm)
    let : Algebra κ V := ((algebraMap F V).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F V := IsScalarTower.of_algebraMap_eq' rfl
    let qF := absoluteGenericGaloisToFundamentalGroup Y Ω
    ∃ (N : CurveModel κ V) (d : N.C ⟶ M.C) (jW : W.left ⟶ N.C)
      (hopen : IsOpenImmersion jW),
      let : IsOpenImmersion jW := hopen
      d ≫ M.toBase = N.toBase ∧ IsFinite d ∧ jW ≫ d = W.hom ≫ j ∧
      (∀ v : Place κ V, (M.pointEquivPlace.symm (v.restrict F)).val =
        (N.pointEquivPlace.symm v).val ≫ d) ∧
      ∃ τ : MulAction.orbitRel.Quotient H₀ L ≃ N.openBoundaryPlaces jW,
        (∀ (s : M.openBoundaryPlaces j) (x : Δ),
          (τ (Quotient.mk (MulAction.orbitRel H₀ L) (m x • t s))).val.restrict F = s.val) ∧
        ∀ (s : M.openBoundaryPlaces j) (σ : Gal(Ω/F)),
          ∃ Z : HeightOneSpectrum (Place.integralClosureAt V s.val),
            (τ (Quotient.mk (MulAction.orbitRel H₀ L) (m (qF σ) • t s))).val =
              Place.placeOfPrime Z ∧
            Z.asIdeal = absoluteNormalizationPrimeContraction
              (A := s.val.toValuationSubring) (L := V) (Omega := Ω)
              (σ • (show Ideal (integralClosure s.val.toValuationSubring Ω) from Q s)) := by
  intro K₀ H₀ m J L hR action t hW
  have hsep : Function.Injective fun s => (J s).map (TopologicalAbelianization.mk K₀) :=
    criterion_cuspKernel_abelianization_injective k κ c i M j hj hfield Q p hthree
  have hnorm (s : M.openBoundaryPlaces j) : Subgroup.normalizer (J s : Set K₀) = J s :=
    (criterion_cusp_conditions k κ c i M Miso hMiso j hj hfield hproj hbase Q p
      hthree hconst hactual halign s).2
  have ht := arithmeticCuspMark_geometricOrbits_bijective K₀ J hR hsep hnorm
  have hm : Function.Surjective m := (e).surjective.comp
    ((continuousToMaxSolvQuot_surjective P 2).comp (QuotientGroup.mk'_surjective _))
  have hI (s : M.openBoundaryPlaces j) :
      Subgroup.map m (genericPlaceInertia Y s.val (Q s)) = MulAction.stabilizer K₀ (t s) := by
    have h1 : Subgroup.map m (genericPlaceInertia Y s.val (Q s)) = J s :=
      (Subgroup.map_map (genericPlaceInertia Y s.val (Q s))
        (e).toMonoidHom (proPMetabelianMk p Δ).toMonoidHom).symm
    exact h1.trans (arithmeticCuspMark_geometric_stabilizer K₀ J hR hsep hnorm s).symm
  exact exists_retainedCoverCuspBoundaryOrbitEquiv M j hj hfield Q m hm H₀ t ht hI W w hW

end AnabelianGeometry.WeightFiltration
