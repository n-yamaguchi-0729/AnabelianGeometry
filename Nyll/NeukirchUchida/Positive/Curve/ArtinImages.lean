/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Normalization
public import Nyll.NeukirchUchida.Positive.Curve.SeparableValuations
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayInertia
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Artin images of absolute decomposition and inertia groups -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve LocalClassFieldTheory FunctionField FunctionField.RayClass
open ProCGroups.Abelian EtaleFundamentalGroups.Inertia

section Abelianization

variable (K A : Type*) [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]

/-- Project the chosen absolute group onto the abelianization used
in the function field Artin map. -/
def curveAbelianMap : Gal(A/K) →* localAbsoluteAbelianProfinite K :=
  (localAbsoluteAbelianizationQuotientMap K).comp (standardSepGalois K A).toMulEquiv.toMonoidHom

variable {K A} {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- The topological isomorphism induced on the absolute abelianizations. -/
def curveAbelianEquiv : localAbsoluteAbelianProfinite K ≃ₜ* localAbsoluteAbelianProfinite L :=
  TopologicalAbelianization.congr
    ((standardSepGalois K A).symm.trans (φ.trans (standardSepGalois L B)))

/-- Compatibility with the projections from the chosen absolute groups. -/
theorem curveAbelianEquiv_apply (g : Gal(A/K)) :
    curveAbelianEquiv φ (curveAbelianMap K A g) = curveAbelianMap L B (φ g) := by
  let e := (standardSepGalois K A).symm.trans (φ.trans (standardSepGalois L B))
  have he : e (standardSepGalois K A g) = standardSepGalois L B (φ g) := by
    change standardSepGalois L B (φ ((standardSepGalois K A).symm
      (standardSepGalois K A g))) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  exact (TopologicalAbelianization.congr_apply_mk e (standardSepGalois K A g)).trans
    (congrArg (localAbsoluteAbelianizationQuotientMap L) he)

end Abelianization

private theorem map_of_equiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (e : G ≃ₜ* H)
    {D : Subgroup G} {E : Subgroup H} (he : ∀ g, e g ∈ E ↔ g ∈ D) :
    D.map e.toMulEquiv.toMonoidHom = E := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (he g).mpr hg
  · obtain ⟨g, rfl⟩ := e.surjective x
    exact fun h ↦ ⟨g, (he g).mp h, rfl⟩

attribute [local instance] placeAmbientAlgebra placeAmbientTower normalizationInertiaImageAction

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FunctionField k K] [HasPrincipalDivisors k K]

/-- The inertia image is exactly the local unit image. At every modulus
the decomposition image is exactly the closure of the local Artin image.
This comparison applies to every prolongation to an algebraic closure. -/
theorem curveArtinImages (v : Place k K) (U : ValuationSubring A)
    (hu : U.comap (algebraMap K A) = v.toValuationSubring) :
    (U.inertiaSubgroupIn K).map (curveAbelianMap K A) = placeArtinUnitImage v 0 ∧
    ∀ m : AlgebraicCurve.Modulus k K, ((U.decompositionSubgroup K).map (curveAbelianMap K A)).map
      (QuotientGroup.mk' (artinRaySubgroup m)) =
      (localRayAbsoluteArtin m v).range.topologicalClosure := by
  let W := U.comap (standardSepMap K A).toRingHom
  have hw : W.comap (algebraMap K (SeparableClosure K)) = v.toValuationSubring := by
    have hc : (standardSepMap K A).toRingHom.comp (algebraMap K (SeparableClosure K)) =
        algebraMap K A := RingHom.ext (standardSepMap K A).commutes
    rw [ValuationSubring.comap_comap, hc, hu]
  obtain ⟨Q, hq, hl, hd, hi⟩ := Horizontal.normalization_prime v.toValuationSubring W hw
  constructor
  · have h : (U.inertiaSubgroupIn K).map (standardSepGalois K A).toMulEquiv.toMonoidHom =
        W.inertiaSubgroupIn K :=
      map_of_equiv _ (standardSepGalois_inertia U)
    rw [← placeAbsoluteInertia_eq_placeArtinUnitImage v Q, placeAbsoluteInertia, hi, ← h,
      Subgroup.map_map]
    rfl
  · intro m
    have h : (U.decompositionSubgroup K).map (standardSepGalois K A).toMulEquiv.toMonoidHom =
        W.decompositionSubgroup K :=
      map_of_equiv _ (standardSepGalois_decomposition U)
    rw [localRayAbsoluteArtin_closure_eq_decomposition m v Q, curveAbelianMap,
      ← Subgroup.map_map, h, ← hd]
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨a, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g.val, g.property, rfl⟩, rfl⟩

end Nyll.NeukirchUchida.Positive
