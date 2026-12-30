/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenAbelJacobiSquare
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedTateInertiaThroughTower

/-! # Tate inertia representatives on the original descended open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.WeightFiltration
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

variable {R E K Ω : Type} [CommRing R] [Field E] [Field K] [CharZero E] [CharZero K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [IsSepClosure E K] [IsSepClosed K] [Field Ω] [IsSepClosed Ω]
  [Algebra E Ω] [Algebra K Ω] [IsScalarTower E K Ω]
  {C J U : Scheme} (c : C ⟶ Spec (.of R)) (j : J ⟶ Spec (.of R))
  [IsProper j] [Smooth j] [GeometricallyConnected j]
  (a : C ⟶ J) (ha : a ≫ j = c)
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (p : ℕ) [Fact p.Prime]
  [CompactSpace U] [QuasiSeparatedSpace U]
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R E))

local notation "bRE" => Spec.algebraMap R E
local notation "bRK" => Spec.algebraMap R K
local notation "bEK" => Spec.algebraMap E K
local notation "cE" => pullback.snd c bRE
local notation "jE" => pullback.snd j bRE
local notation "s" => i ≫ cE
local notation "aE" => properFamilyFiberMap c j a ha bRE
local notation "aK" => properFamilyFiberMap c j a ha bRK
local notation "UnitK" => relativeGroupBaseChangeTowerDirectUnit (K := K) G
local notation "UnitZ" => relativeGroupBaseChangeTowerIteratedUnit (F := E) (K := K) G ≫
  Iso.hom (pullbackSymmetry jE bEK)

variable [IsIntegral (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))]
variable (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))
variable (V : ValuationSubring K)

/-- On the original geometric open the relative morphism intertwines
valuation inertia in its actual prime-power Tate coordinates. -/
theorem exists_descendedOpen_tate_inertia_representatives
    (h : bRK = bEK ≫ bRE)
    (hcoef : x ≫ pullback.fst bEK s = ξ K Ω)
    (hbase : (x ≫ pullback.snd bEK s) ≫ s = ξ E Ω) :
    let jη := descendedOpenEtaInclusion c bRE bRK h i
    let δ := coefficientProjectionConjugator E K Ω s (x ≫ pullback.snd bEK s) hbase
    ∃ β : fiber (x ≫ (jη ≫ aK)) ≅ fiber UnitK,
      ∀ (d : ValuationSubring.inertiaSubgroup E V) (g : π₁ᵉᵗ(x)),
        ∃ g' : π₁ᵉᵗ(x),
          geometricPrimaryGaloisAut E K s x p (δ * d.val.val * δ⁻¹)
            (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g) = AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g' ∧
          (originalPrimePowerTateHom G hc p
            (β.conjAut (fundamentalGroupHom (jη ≫ aK) x g'))).toAdd =
          valuationInertiaTateRepresentation V G hc E p d
            (originalPrimePowerTateHom G hc p
              (β.conjAut (fundamentalGroupHom (jη ≫ aK) x g))).toAdd := by
  intro jη δ
  have hE : (i ≫ aE) ≫ jE = s := (Category.assoc _ _ _).trans
    (congrArg (i ≫ ·) (properFamilyFiberMap_snd c j a ha bRE))
  let q := coefficientModelMapOver (K := K) s (i ≫ aE) hE
  have : ConnectedSpace (pullback bEK jE : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.fst bEK jE)
  let t : fiber (x ≫ q) ≅ fiber UnitZ := (nonempty_fiber_iso _ _).some
  have haK := coefficientModelMapOver_comp_descendedOpenAbelJacobi c j a ha i h
  exact exists_originalPrimePowerTateHom_direct_inertia_of_tower_conjugateLabel
    G hc p s (i ≫ aE) hE x V hcoef hbase t (jη ≫ aK) haK

end AnabelianGeometry.WeightFiltration
