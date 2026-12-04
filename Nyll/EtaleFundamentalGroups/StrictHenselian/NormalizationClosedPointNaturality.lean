/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationClosedPointDecomposition
public import Nyll.EtaleFundamentalGroups.StrictHenselian.OriginalFractionFieldGalois
public import Nyll.EtaleFundamentalGroups.StrictHenselian.OriginalUnramifiedSubfield
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ExtendedFiberGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HenselianSpecializationConjugacy

/-!
# The actual local residue point on an original scheme

The residue section constructed from a normal local domain is pushed through
an actual morphism from its spectrum. The generic target uses the displayed
original fraction field, and the same original decomposition element acts on
every finite etale point by its literal ambient field automorphism. Thus the
local comparison is retained after mapping to the original scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.StrictHenselian

open EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationInertiaImageAction

variable (A K L : Type u)
  [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsSepClosure K L] [IsSepClosed L]

/-- Pushing the original local generic map through the actual scheme
morphism retains the literal automorphism of the displayed fraction field.
The equality of the two geometric points is supplied by the scalar tower. -/
theorem originalFractionAbsoluteGaloisHom_pushforward
    {X : Scheme.{u}} [IsIntegral X] (r : Spec (.of A) ⟶ X) :
    let : FaithfulSMul A L :=
      (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
        (Module.IsTorsionFree.trans_faithfulSMul A K L)
    let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
    let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
    let : IsSepClosure (FractionRing A) L := originalFractionField_isSepClosure A K L
    let p := ξ (FractionRing A) L ≫ Spec.algebraMap A (FractionRing A)
    let j := Spec.algebraMap A K ≫ r
    ∀ (hpoint : p ≫ r = ξ K L ≫ j) (σ : Gal(L/K)),
      continuousConjAut (eqToIso (congrArg fiber hpoint))
        (fundamentalGroupHom r p (originalFractionAbsoluteGaloisHom A K L σ)) =
          fieldSourceAbsoluteGaloisHom K L j σ := by
  intro actualFaithful actualBaseAlgebra actualFractionAlgebra actualSepClosure p j hpoint σ
  let τ := (originalFractionFieldGaloisEquiv A K L).symm σ
  have hτ : τ.toRingHom = σ.toRingHom :=
    (originalFractionFieldGaloisEquiv_toRingHom A K L τ).symm.trans
      (congrArg (fun δ : Gal(L/K) => δ.toRingHom)
        ((originalFractionFieldGaloisEquiv A K L).apply_symm_apply σ))
  have hlocal := fundamentalGroupHom_point_of_point_action
    (Spec.algebraMap A (FractionRing A)) (ξ (FractionRing A) L)
    (suppliedGaloisEquivFundamentalGroup (FractionRing A) L τ)
    τ.toRingHom (suppliedGaloisEquivFundamentalGroup_point (FractionRing A) L τ)
  have ha : ∀ (Z : FiniteEtale (Spec (.of A))) (z : (fiber p).obj Z),
      (fiberObjEquivHom p Z
        ((originalFractionAbsoluteGaloisHom A K L σ).asIso.hom.app Z z)).left =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (fiberObjEquivHom p Z z).left := by
    intro Z z
    exact (hlocal Z z).trans
      (congrArg (fun ρ : L →+* L => Spec.map (CommRingCat.ofHom ρ) ≫
        (fiberObjEquivHom p Z z).left) hτ)
  have hpush := fundamentalGroupHom_point_of_point_action r p
    (originalFractionAbsoluteGaloisHom A K L σ) σ.toRingHom ha
  have htarget := fundamentalGroupHom_point_of_point_action j (ξ K L)
    (suppliedGaloisEquivFundamentalGroup K L σ) σ.toRingHom
    (suppliedGaloisEquivFundamentalGroup_point K L σ)
  apply Aut.ext
  ext Z z
  apply (fiberObjEquivHom (ξ K L ≫ j) Z).injective
  apply Over.OverMorphism.ext
  exact (point_action_of_eqToIso hpoint _ σ.toRingHom hpush Z z).trans
    (htarget Z z).symm

variable [IsIntegrallyClosed A] [IsLocalRing A]
  (κ : Type u) [Field κ]
  [Algebra (IsLocalRing.ResidueField A) κ]
  [IsSepClosure (IsLocalRing.ResidueField A) κ] [IsSepClosed κ]
  (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
  (hQ : Q.under A = IsLocalRing.maximalIdeal A)

include hQ

/-- The actual residue-field point mapped to the original scheme has a
fiber comparison for which every value is supplied by the same specified
normalization decomposition group in the displayed original fraction field. -/
theorem exists_residuePoint_fiberIso_normalizationDecomposition_on_scheme
    {X : Scheme.{u}} [IsIntegral X] (r : Spec (.of A) ⟶ X) :
    let x := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ r
    let j := Spec.algebraMap A K ≫ r
    let y := ξ K L ≫ j
    ∃ t : fiber (ξ (IsLocalRing.ResidueField A) κ ≫ x) ≅ fiber y,
      ∀ σ : Gal(κ/IsLocalRing.ResidueField A),
        ∃ d : (normalizationDecompositionGroup A K L Q).carrier,
          repointedFieldPointGaloisHom (IsLocalRing.ResidueField A) κ x y t σ =
            fieldSourceAbsoluteGaloisHom K L j d.val := by
  intro x j y
  let : FaithfulSMul A L :=
    (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
      (Module.IsTorsionFree.trans_faithfulSMul A K L)
  let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  let : IsSepClosure (FractionRing A) L := originalFractionField_isSepClosure A K L
  let E := IsLocalRing.ResidueField A
  let xA := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let z := ξ (FractionRing A) L ≫ Spec.algebraMap A (FractionRing A)
  have hz : z ≫ r = y := by
    have hcoeff : (algebraMap (FractionRing A) L).comp (algebraMap A (FractionRing A)) =
        (algebraMap K L).comp (algebraMap A K) :=
      (IsScalarTower.algebraMap_eq A (FractionRing A) L).symm.trans
        (IsScalarTower.algebraMap_eq A K L)
    have hspec : z = ξ K L ≫ Spec.algebraMap A K := by
      change Spec.algebraMap (FractionRing A) L ≫ Spec.algebraMap A (FractionRing A) = _
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun f : A →+* L => Spec.map (CommRingCat.ofHom f)) hcoeff
    exact (congrArg (fun f => f ≫ r) hspec).trans (Category.assoc _ _ _)
  obtain ⟨s, hs⟩ := exists_residuePoint_fiberIso_normalizationDecomposition A K L κ Q hQ
  obtain ⟨t, ht⟩ := exists_repointedFieldPointGaloisHom_pushforward E κ L
    r xA x rfl z y hz s
  refine ⟨t, ?_⟩
  intro σ
  obtain ⟨d, hd⟩ := hs σ
  have hlocal : s.conjAut (fieldSourceAbsoluteGaloisHom E κ xA σ) =
      originalFractionAbsoluteGaloisHom A K L d.val := hd
  refine ⟨d, (ht σ).trans ?_⟩
  rw [hlocal]
  exact originalFractionAbsoluteGaloisHom_pushforward A K L r hz d.val

end EtaleFundamentalGroups.StrictHenselian
