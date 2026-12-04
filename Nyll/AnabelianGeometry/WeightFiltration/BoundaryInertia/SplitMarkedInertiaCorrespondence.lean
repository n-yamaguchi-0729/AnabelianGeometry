module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedMetabelianInertiaConjugacy
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence

/-!
# Metabelian inertia transport by a split marked arithmetic isomorphism

The boundary correspondence in abelianization lifts to geometric conjugacy
of the original metabelian inertia images.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Inertia SchemeTheory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AlgebraicGeometry.ProjSpace

/-- The actual geometric pro-p metabelian inertia image of the chosen place. -/
def rationalConfigurationMetabelianInertia
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    Subgroup (MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω ell) 2) :=
  (rationalConfigurationChosenInertia k κ s Ω v).map
    (proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom

/-- Abelianizing the metabelian inertia gives the original primary inertia image. -/
theorem rationalConfigurationMetabelianInertia_map_abelian
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    (rationalConfigurationMetabelianInertia k κ s Ω ell v).map
        (metabelianAbelianProjection (rationalConfigurationProPGroup k κ s Ω ell)).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ s Ω ell v := by
  rw [rationalConfigurationMetabelianInertia, rationalConfigurationPrimaryInertia,
    Subgroup.map_map]
  apply congrArg (fun f => (rationalConfigurationChosenInertia k κ s Ω v).map f)
  apply MonoidHom.ext
  intro g
  exact metabelianAbelianProjection_apply_mk _
    (rationalConfigurationProPProjection k κ s Ω ell g)

end AlgebraicGeometry.ProjSpace

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace
  compactMarkedCuspKernel

local instance splitInertiaMetabelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (MaxSolvQuot G 2) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := G) (m := 2))

/-- A closed commutative subgroup containing a generator of a self-normalizing
closed cyclic subgroup is equal to that subgroup. -/
private theorem eq_closedCyclic_of_mem_of_self_normalizing
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Subgroup G) (hclosed : IsClosed (S : Set G))
    (hcomm : ∀ a ∈ S, ∀ b ∈ S, Commute a b)
    (x : G) (hx : x ∈ S)
    (hN : Subgroup.normalizer
      ((Subgroup.zpowers x).topologicalClosure : Set G) =
        (Subgroup.zpowers x).topologicalClosure) :
    S = (Subgroup.zpowers x).topologicalClosure := by
  have hle : (Subgroup.zpowers x).topologicalClosure ≤ S :=
    (Subgroup.zpowers x).topologicalClosure_minimal (Subgroup.zpowers_le.mpr hx) hclosed
  apply le_antisymm ?_ hle
  intro a ha
  have hn : a ∈ Subgroup.normalizer ((Subgroup.zpowers x).topologicalClosure : Set G) := by
    apply Subgroup.centralizer_le_normalizer
    exact Subgroup.mem_centralizer_iff.mpr (fun b hb => (hcomm b (hle hb) a ha).eq)
  rwa [hN] at hn

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)

include hs ht in
/-- The original marked arithmetic map carries matching primary cusps to
geometrically conjugate metabelian inertia subgroups. -/
theorem rationalConfiguration_marked_metabelian_inertia_conjugacy
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t))
    (hmatch : (rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω₂ ell w) :
    let e := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    ∃ d : MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω₂ ell) 2,
      ((rationalConfigurationMetabelianInertia k κ s Ω₁ ell v).map e.toMonoidHom).map
          (MulAut.conj d).toMonoidHom =
        rationalConfigurationMetabelianInertia k κ t Ω₂ ell w := by
  intro e
  let P₁ := rationalConfigurationProPGroup k κ s Ω₁ ell
  let P₂ := rationalConfigurationProPGroup k κ t Ω₂ ell
  let J₁ := rationalConfigurationMetabelianInertia k κ s Ω₁ ell v
  let J₂ := rationalConfigurationMetabelianInertia k κ t Ω₂ ell w
  let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
  let ab₁ := metabelianAbelianProjection P₁
  let ab₂ := metabelianAbelianProjection P₂
  have hmaps : (J₁.map e.toMonoidHom).map ab₂.toMonoidHom = J₂.map ab₂.toMonoidHom := by
    calc
      (J₁.map e.toMonoidHom).map ab₂.toMonoidHom =
          (J₁.map ab₁.toMonoidHom).map α.toMonoidHom := by
        rw [Subgroup.map_map, Subgroup.map_map]
        apply congrArg (fun f => J₁.map f)
        apply MonoidHom.ext
        intro y
        exact (metabelianInducedAbelianEquiv_projection e y).symm
      _ = J₂.map ab₂.toMonoidHom :=
        (congrArg (fun S => S.map α.toMonoidHom)
          (rationalConfigurationMetabelianInertia_map_abelian k κ s Ω₁ ell v)).trans
          (hmatch.trans
            (rationalConfigurationMetabelianInertia_map_abelian k κ t Ω₂ ell w).symm)
  obtain ⟨hclosed₁, hcomm₁, _, hsource, _⟩ :=
    rationalConfiguration_metabelian_cusp_data k κ s hs Ω₁ v ell
  obtain ⟨_, _, hnorm₂, _, x, hxgen, σ, γ, hγ, hcrit⟩ :=
    rationalConfiguration_metabelian_cusp_data k κ t ht Ω₂ w ell
  have hx : x ∈ J₂ := hxgen.le
    ((Subgroup.zpowers x).le_topologicalClosure (Subgroup.mem_zpowers x))
  have hmem : ab₂ x ∈ (J₁.map e.toMonoidHom).map ab₂.toMonoidHom :=
    hmaps.ge ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyab⟩ := hmem
  obtain ⟨γ₁, hγ₁, hpower⟩ := hsource σ
  let X₁ : Scheme := rationalConfigurationOpen s
  let X₂ : Scheme := rationalConfigurationOpen t
  let f₁ := (rationalConfigurationOpen s).ι ≫ π k 1
  let f₂ := (rationalConfigurationOpen t).ι ≫ π k 1
  let xi₁ := (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω₁
  let xi₂ := (originalFieldGeometricScheme k κ t).genericExtensionMorphism Ω₂
  let E₁ := geometricProPMetabelianKernelEquiv k κ X₁ f₁ xi₁ ell
  let E₂ := geometricProPMetabelianKernelEquiv k κ X₂ f₂ xi₂ ell
  let A₁ := rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell
  let A₂ := rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell
  have heval (z : MaxSolvQuot P₁ 2) :
      ((E₂ (e z)).val : A₂) = Φ ((E₁ z).val : A₁) :=
    congrArg Subtype.val (E₂.apply_symm_apply ((kernelContinuousMulEquiv Φ
      (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
      (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom hΦ) (E₁ z)))
  let g₁ : A₁ := γ₁
  let g₂ : A₂ := Φ γ₁
  let z₁ : A₁ := (E₁ y).val
  let z₂ : A₂ := (E₂ (e y)).val
  have hg : Φ g₁ = g₂ := rfl
  have hz : Φ z₁ = z₂ := (heval y).symm
  have hconj : geometricProPMetabelianConjugation k κ X₂ f₂ xi₂ ell (Φ γ₁) (e y) =
      e (geometricProPMetabelianConjugation k κ X₁ f₁ xi₁ ell γ₁ y) := by
    apply E₂.injective
    apply Subtype.ext
    let C₁ := geometricProPMetabelianConjugation k κ X₁ f₁ xi₁ ell γ₁ y
    let C₂ := geometricProPMetabelianConjugation k κ X₂ f₂ xi₂ ell (Φ γ₁) (e y)
    have hleft : @Eq A₂ (E₂ C₂).val (g₂ * z₂ * g₂⁻¹) :=
      geometricProPMetabelianConjugation_apply k κ X₂ f₂ xi₂ ell (Φ γ₁) (e y)
    have hright : @Eq A₁ (E₁ C₁).val (g₁ * z₁ * g₁⁻¹) :=
      geometricProPMetabelianConjugation_apply k κ X₁ f₁ xi₁ ell γ₁ y
    have hmul : g₂ * z₂ * g₂⁻¹ = Φ (g₁ * z₁ * g₁⁻¹) := by
      rw [map_mul, map_mul, map_inv, hg, hz]
    have hend : @Eq A₂ (E₂ (e C₁)).val (Φ (g₁ * z₁ * g₁⁻¹)) :=
      (heval C₁).trans (congrArg (fun x : A₁ => Φ x) hright)
    exact hleft.trans (hmul.trans hend.symm)
  have hlabel : rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ₁) =
      rationalConfigurationRetainedProjection k κ t Ω₂ ell γ :=
    (hΦ γ₁).trans (hγ₁.trans hγ.symm)
  obtain ⟨a, ha⟩ := geometricProPMetabelianConjugation_same_label
    k κ X₂ f₂ xi₂ ell γ (Φ γ₁) hlabel
  let hM₁ := proPMetabelian_hasPGroupOpenNormalBasis ell
    (rationalConfigurationGeometricGroup k κ s Ω₁)
  let hM₂ := proPMetabelian_hasPGroupOpenNormalBasis ell
    (rationalConfigurationGeometricGroup k κ t Ω₂)
  let b := (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell])
  have hpow : geometricProPMetabelianConjugation k κ X₂ f₂ xi₂ ell (Φ γ₁) (e y) =
      padicPowerHom ell hM₂ (e y) (Multiplicative.ofAdd b) :=
    hconj.trans ((congrArg e (hpower y hy)).trans
      (map_padicPowerHom ell hM₁ hM₂ (ContinuousMonoidHom.toContinuousMonoidHom e) y b))
  obtain ⟨d, hd⟩ := hcrit (e y) hyab ⟨a, (ha (e y)).trans hpow⟩
  let cd : MaxSolvQuot P₂ 2 →ₜ* MaxSolvQuot P₂ 2 :=
    { toMonoidHom := (MulAut.conj d).toMonoidHom
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
  let F := cd.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
  let S := J₁.map F.toMonoidHom
  have hclosed : IsClosed (S : Set (MaxSolvQuot P₂ 2)) :=
    (hclosed₁.isCompact.image F.continuous).isClosed
  have hcomm : ∀ a ∈ S, ∀ b ∈ S, Commute a b := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v', hv', rfl⟩
    exact (hcomm₁ u hu v' hv').map F
  have hxS : x ∈ S := ⟨y, hy, hd⟩
  have hnorm : Subgroup.normalizer ((Subgroup.zpowers x).topologicalClosure : Set _) =
      (Subgroup.zpowers x).topologicalClosure := by
    rw [hxgen]
    exact hnorm₂
  refine ⟨d, ?_⟩
  rw [Subgroup.map_map]
  exact (eq_closedCyclic_of_mem_of_self_normalizing S hclosed hcomm x hxS hnorm).trans hxgen

include hs ht in
/-- The split boundary bijection preserves the whole metabelian inertia
conjugacy classes under the original marked arithmetic isomorphism. -/
theorem bare_rationalConfiguration_markedMetabelianBoundary_equiv :
    ∃ τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t),
      ∀ v, ((rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map
            (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
          rationalConfigurationPrimaryInertia k κ t Ω₂ ell (τ v)) ∧
        ∃ d : MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω₂ ell) 2,
          ((rationalConfigurationMetabelianInertia k κ s Ω₁ ell v).map
              (rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom).map
              (MulAut.conj d).toMonoidHom =
            rationalConfigurationMetabelianInertia k κ t Ω₂ ell (τ v) := by
  obtain ⟨τ, hτ, _⟩ := bare_rationalConfiguration_markedPrimaryBoundary_equiv
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ
  exact ⟨τ, fun v => ⟨hτ v, rationalConfiguration_marked_metabelian_inertia_conjugacy
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ v (τ v) (hτ v)⟩⟩

end AnabelianGeometry.WeightFiltration
