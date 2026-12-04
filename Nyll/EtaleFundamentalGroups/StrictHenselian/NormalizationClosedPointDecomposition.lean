/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationOrdinaryBaseSquare
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationOrdinaryResidueSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-!
# The actual closed-point map lies in the original decomposition image

For a normal local domain, the original decomposition group surjects onto
the actual ordinary-henselization fundamental group. The closed-point map
is transported through that same henselization and its actual map to the
original base. This constructs a fiber comparison for which every original
residue Galois element is the image of an original decomposition element.

After a homomorphism to a commutative group, the result holds for every
specified comparison. No decomposition membership or comparison equation
is assumed. The residue field, normalization prime, fraction field and
ambient separably closed field remain the original ones.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.StrictHenselian

open EtaleFundamentalGroups.Inertia SchemeTheory

universe u v

private theorem ordinaryResiduePoint_comp_base
    (A : Type u) [CommRing A] [IsLocalRing A] :
    henselianClosedPoint (ordinaryHenselization A) (IsLocalRing.ResidueField A)
        (ordinaryHenselizationResidueEquiv A) ≫
      Spec.map (CommRingCat.ofHom (ordinaryHenselizationMap A)) =
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) := by
  let H := ordinaryHenselization A
  have hcoeff : (ordinaryHenselizationResidueEquiv A).toRingHom.comp
      ((IsLocalRing.residue H).comp (ordinaryHenselizationMap A)) =
        IsLocalRing.residue A := by
    apply RingHom.ext
    intro a
    exact ordinaryHenselizationResidueEquiv_map_residue A a
  change (Spec.map (CommRingCat.ofHom (ordinaryHenselizationResidueEquiv A).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue H))) ≫
    Spec.map (CommRingCat.ofHom (ordinaryHenselizationMap A)) = _
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : A →+* IsLocalRing.ResidueField A =>
    Spec.map (CommRingCat.ofHom f)) hcoeff

attribute [local instance] normalizationInertiaImageAction

variable (A : Type u) (K : Type v) (L κ : Type u)
  [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
  [Field K] [Field L] [Field κ]
  [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsGalois K L] [IsSepClosed L]
  [Algebra (IsLocalRing.ResidueField A) κ]
  [IsSepClosure (IsLocalRing.ResidueField A) κ] [IsSepClosed κ]
  (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
  (hQ : Q.under A = IsLocalRing.maximalIdeal A)

include hQ

/-- This boundary isolates the already proved generic surjectivity and
base square with their identical original scalar dictionaries. -/
private theorem exists_normalizationOrdinaryBase_image
    : let : FaithfulSMul A L :=
        (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
          (Module.IsTorsionFree.trans_faithfulSMul A K L)
      let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
      let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
      let : IsSepClosure (FractionRing A) L := originalFractionField_isSepClosure A K L
      let : Algebra (ordinaryHenselization A) L :=
        (ordinaryHenselizationToNormalizationField A K L Q hQ).toAlgebra
      ∀ a : π₁ᵉᵗ(Spec.algebraMap (ordinaryHenselization A) L),
        ∃ d : (normalizationDecompositionGroup A K L Q).carrier,
          normalizationOrdinaryBaseFundamentalGroupHom A K L Q hQ a =
            originalFractionAbsoluteGaloisHom A K L d.val := by
  intro actualFaithful actualBaseAlgebra actualFractionAlgebra actualSepClosure
    actualOrdinaryAlgebra a
  obtain ⟨d, hd⟩ := (normalizationOrdinaryGenericGaloisMap_exact A K L Q hQ).1 a
  refine ⟨d, ?_⟩
  exact (congrArg (normalizationOrdinaryBaseFundamentalGroupHom A K L Q hQ) hd.symm).trans
    (DFunLike.congr_fun
      (normalizationOrdinaryBaseFundamentalGroupHom_comp_generic A K L Q hQ) d)

/-- The actual residue-field point admits a comparison to the original
generic point under which all its Galois values come from the same specified
normalization decomposition group. -/
theorem exists_residuePoint_fiberIso_normalizationDecomposition :
    let : FaithfulSMul A L :=
      (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
        (Module.IsTorsionFree.trans_faithfulSMul A K L)
    let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
    let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
    let : IsSepClosure (FractionRing A) L := originalFractionField_isSepClosure A K L
    let x := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    let y := ξ (FractionRing A) L ≫ Spec.algebraMap A (FractionRing A)
    ∃ t : fiber (ξ (IsLocalRing.ResidueField A) κ ≫ x) ≅ fiber y,
      ∀ σ : Gal(κ/IsLocalRing.ResidueField A),
        ∃ d : (normalizationDecompositionGroup A K L Q).carrier,
          repointedFieldPointGaloisHom (IsLocalRing.ResidueField A) κ x y t σ =
            originalFractionAbsoluteGaloisHom A K L d.val := by
  intro actualFaithful actualBaseAlgebra actualFractionAlgebra actualSepClosure x y
  let H := ordinaryHenselization A
  let E := IsLocalRing.ResidueField A
  have : IsDomain H := geometricStalk_isDomain_of_normal (IsLocalRing.residue A)
  let : Algebra H L := (ordinaryHenselizationToNormalizationField A K L Q hQ).toAlgebra
  let r : Spec (.of H) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (ordinaryHenselizationMap A))
  let xH : Spec (.of E) ⟶ Spec (.of H) :=
    henselianClosedPoint H E (ordinaryHenselizationResidueEquiv A)
  let z := Spec.algebraMap H L
  have hxH : xH ≫ r = x := ordinaryResiduePoint_comp_base A
  have hz : z ≫ r = y := normalizationOrdinaryGenericBasePoint A K L Q hQ
  let s : fiber (ξ E κ ≫ xH) ≅ fiber z :=
    (nonempty_fiber_iso (ξ E κ ≫ xH) z).some
  obtain ⟨t, ht⟩ := exists_repointedFieldPointGaloisHom_pushforward E κ L
    r xH x hxH z y hz s
  refine ⟨t, ?_⟩
  intro σ
  obtain ⟨d, hd⟩ := exists_normalizationOrdinaryBase_image A K L Q hQ
    (s.conjAut (fieldSourceAbsoluteGaloisHom E κ xH σ))
  exact ⟨d, (ht σ).trans hd⟩

/-- An arbitrary specified comparison of the same original residue point
has its abelian image in the same specified normalization decomposition
image. The comparison dependence disappears by actual inner conjugation. -/
theorem repointedResiduePointGaloisHom_mem_abelian_decomposition :
    let : FaithfulSMul A L :=
      (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
        (Module.IsTorsionFree.trans_faithfulSMul A K L)
    let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
    let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
    let : IsSepClosure (FractionRing A) L := originalFractionField_isSepClosure A K L
    let x := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    let y := ξ (FractionRing A) L ≫ Spec.algebraMap A (FractionRing A)
    ∀ (t₀ : fiber (ξ (IsLocalRing.ResidueField A) κ ≫ x) ≅ fiber y)
      {B : Type*} [CommGroup B] (q : π₁ᵉᵗ(y) →* B)
      (σ : Gal(κ/IsLocalRing.ResidueField A)),
      q (repointedFieldPointGaloisHom (IsLocalRing.ResidueField A) κ x y t₀ σ) ∈
        ((q.comp (originalFractionAbsoluteGaloisHom A K L).toMonoidHom).comp
          (normalizationDecompositionInclusion A K L Q)).range := by
  intro actualFaithful actualBaseAlgebra actualFractionAlgebra actualSepClosure x y t₀ B _ q σ
  obtain ⟨t, ht⟩ := exists_residuePoint_fiberIso_normalizationDecomposition A K L κ Q hQ
  obtain ⟨d, hd⟩ := ht σ
  let c : π₁ᵉᵗ(y) := Aut.of (t.symm ≪≫ t₀)
  have hconj : repointedFieldPointGaloisHom (IsLocalRing.ResidueField A) κ x y t₀ σ =
      c * repointedFieldPointGaloisHom (IsLocalRing.ResidueField A) κ x y t σ * c⁻¹ :=
    continuousConjAut_eq_conj t t₀
      (fieldSourceAbsoluteGaloisHom (IsLocalRing.ResidueField A) κ x σ)
  refine ⟨d, ?_⟩
  change q (originalFractionAbsoluteGaloisHom A K L d.val) =
    q (repointedFieldPointGaloisHom (IsLocalRing.ResidueField A) κ x y t₀ σ)
  rw [hconj, map_mul, map_mul, map_inv, mul_inv_cancel_comm, hd]

end EtaleFundamentalGroups.StrictHenselian
