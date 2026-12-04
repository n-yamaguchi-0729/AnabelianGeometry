/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.DecompositionSectionGeneration
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionTransport
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationDecompositionClosed

/-!
# Full inertia from the actual arithmetic sections of a decomposition group

At a rational point, every lift of the same finite-field Frobenius lies on
an actual continuous arithmetic section. Consequently the full inertia image
is exactly the set of differences of two such section values. No closure,
prime-to-characteristic quotient, or identification of distinct sections as
one quasi-section is used. The construction is natural for the given marked
isomorphism. Identifying the family of sections intrinsically remains a
separate question.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory

namespace AnabelianGeometry.FiniteField

universe u v w

namespace ArithmeticSection

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  {P : Type v} [Group P] [TopologicalSpace P]
  (π : P →ₜ* Gal(κ/k)) (D : Subgroup P)

/-- Ratios of values at the same arithmetic Frobenius of two original
sections whose entire images lie in the specified subgroup. -/
def splittingFrobeniusDifferences : Set P :=
  {x | ∃ s t : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)),
    s.hom.toMonoidHom.range ≤ D ∧ t.hom.toMonoidHom.range ≤ D ∧
    x = s.hom ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩ *
      (t.hom ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩)⁻¹}

private theorem exists_section_in_subgroup_through_frobenius
    [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P]
    [CompactSpace D] (d : D)
    (hd : π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    ∃ s : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)),
      s.hom.toMonoidHom.range ≤ D ∧
      s.hom ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩ = d.val := by
  let πD : D →ₜ* Gal(κ/k) := π.comp
    { toMonoidHom := D.subtype
      continuous_toFun := continuous_subtype_val }
  obtain ⟨t, ht, htF⟩ :=
    exists_finiteField_section_through_frobenius k κ πD d hd
  let s : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)) :=
    { hom :=
        { toFun := fun γ => (t γ.val).val
          map_one' := congrArg Subtype.val t.map_one
          map_mul' := fun γ δ => congrArg Subtype.val (t.map_mul γ.val δ.val)
          continuous_toFun := continuous_subtype_val.comp
            (t.continuous_toFun.comp continuous_subtype_val) }
      over := fun γ => ht γ.val }
  refine ⟨s, ?_, congrArg Subtype.val htF⟩
  rintro x ⟨γ, rfl⟩
  exact (t γ.val).property

/-- The whole arithmetic kernel inside a compact decomposition subgroup is
recovered by differences of its actual Frobenius section values. In
particular this operation retains wild inertia. -/
theorem splittingFrobeniusDifferences_eq_inertia
    [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P]
    [CompactSpace D]
    (hsurj : ∀ γ : Gal(κ/k), ∃ d : D, π d.val = γ) :
    splittingFrobeniusDifferences k κ π D =
      ((D ⊓ π.toMonoidHom.ker : Subgroup P) : Set P) := by
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨D.mul_mem (hs ⟨_, rfl⟩) (D.inv_mem (ht ⟨_, rfl⟩)), ?_⟩
    change π (s.hom ⟨_, by trivial⟩ * (t.hom ⟨_, by trivial⟩)⁻¹) = 1
    rw [map_mul, map_inv, s.over, t.over, mul_inv_cancel]
  · rintro ⟨hxD, hxπ⟩
    let F := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
    obtain ⟨d, hd⟩ := hsurj F
    obtain ⟨t, ht, htF⟩ :=
      exists_section_in_subgroup_through_frobenius k κ π D d hd
    let d' : D := ⟨x * d.val, D.mul_mem hxD d.property⟩
    have hd' : π d'.val = F := by
      change π (x * d.val) = F
      rw [map_mul, show π x = 1 from hxπ, one_mul]
      exact hd
    obtain ⟨s, hs, hsF⟩ :=
      exists_section_in_subgroup_through_frobenius k κ π D d' hd'
    refine ⟨s, t, hs, ht, ?_⟩
    rw [hsF, htF]
    change x = (x * d.val) * d.val⁻¹
    rw [mul_assoc, mul_inv_cancel, mul_one]

variable {Q : Type w} [Group Q] [TopologicalSpace Q]
  {π' : Q →ₜ* Gal(κ/k)}

omit [IsAlgClosed κ] in
/-- The same marked isomorphism transports the operation extracting inertia
from section values, before any geometric classification of the family. -/
theorem image_splittingFrobeniusDifferences
    (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) :
    e '' splittingFrobeniusDifferences k κ π D =
      splittingFrobeniusDifferences k κ π' (D.map e.toMonoidHom) := by
  ext y
  constructor
  · rintro ⟨x, ⟨s, t, hs, ht, rfl⟩, rfl⟩
    refine ⟨s.transport e he, t.transport e he, ?_, ?_, ?_⟩
    · rintro z ⟨γ, rfl⟩
      exact ⟨s.hom γ, hs ⟨γ, rfl⟩, rfl⟩
    · rintro z ⟨γ, rfl⟩
      exact ⟨t.hom γ, ht ⟨γ, rfl⟩, rfl⟩
    · exact (map_mul e _ _).trans (congrArg (fun z => e (s.hom _) * z) (map_inv e _))
  · rintro ⟨s, t, hs, ht, rfl⟩
    let es := transportEquiv e he (G := (⊤ : OpenSubgroup Gal(κ/k)))
    let s₀ := es.symm s
    let t₀ := es.symm t
    have hs₀ : s₀.hom.toMonoidHom.range ≤ D := by
      rintro z ⟨γ, rfl⟩
      obtain ⟨x, hx, hxe⟩ := hs ⟨γ, rfl⟩
      change e.symm (s.hom γ) ∈ D
      change e x = s.hom γ at hxe
      rw [← hxe, e.symm_apply_apply]
      exact hx
    have ht₀ : t₀.hom.toMonoidHom.range ≤ D := by
      rintro z ⟨γ, rfl⟩
      obtain ⟨x, hx, hxe⟩ := ht ⟨γ, rfl⟩
      change e.symm (t.hom γ) ∈ D
      change e x = t.hom γ at hxe
      rw [← hxe, e.symm_apply_apply]
      exact hx
    let F : (⊤ : OpenSubgroup Gal(κ/k)) :=
      ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩
    refine ⟨s₀.hom F * (t₀.hom F)⁻¹, ⟨s₀, t₀, hs₀, ht₀, rfl⟩, ?_⟩
    change e (e.symm (s.hom F) * (e.symm (t.hom F))⁻¹) =
      s.hom F * (t.hom F)⁻¹
    rw [map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]

end ArithmeticSection

section NativeInertia

open EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  (A F Ω : Type u)
  [CommRing A] [IsLocalRing A] [IsIntegrallyClosed A] [Field F] [Field Ω]
  [Algebra k A] [Algebra k F] [Algebra k Ω]
  [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  (r : A →ₐ[k] k) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A)
  {U : Scheme.{u}} [IsIntegral U]
  (f : U ⟶ Spec (.of k)) (p : Spec (.of F) ⟶ U)
  (hbase : (ξ F Ω ≫ p) ≫ f = ξ k Ω)
  {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [TotallyDisconnectedSpace P]
  (ρ : π₁ᵉᵗ(ξ F Ω ≫ p) →ₜ* P) (π : P →ₜ* Gal(κ/k))
  (hπ : ∀ g, π (ρ g) = arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ p) g)

include hr hbase hπ in
/-- The full inertia of the original normalization prime is extracted from
the actual sections contained in its original decomposition image. Both
arithmetic surjectivity and the equality with native inertia are supplied
from the same rational residue map and original field-source morphism. -/
theorem normalizationInertiaImage_eq_splittingFrobeniusDifferences :
    let q := ρ.comp (fieldSourceAbsoluteGaloisHom F Ω p)
    let D := (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q)).range
    (((Q.inertia Gal(Ω/F)).map q.toMonoidHom : Subgroup P) : Set P) =
      ArithmeticSection.splittingFrobeniusDifferences k κ π D := by
  intro q D
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (normalizationDecompositionImage_isCompact A F Ω Q q)
  have hsurj : ∀ γ : Gal(κ/k), ∃ d : D, π d.val = γ := by
    intro τ
    obtain ⟨g, hg, hlabel⟩ :=
      (normalLocal_arithmetic_decomposition_image_data k A F κ Ω Q r hr f p hbase).2.2 τ
    obtain ⟨d, hd⟩ := hg
    refine ⟨⟨ρ g, ⟨d, congrArg ρ hd⟩⟩, (hπ g).trans hlabel⟩
  have hπ' : π.toMonoidHom.comp ρ.toMonoidHom =
      (arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ p)).toMonoidHom := by
    exact MonoidHom.ext hπ
  have hI : D ⊓ π.toMonoidHom.ker =
      (Q.inertia Gal(Ω/F)).map q.toMonoidHom :=
    normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
      k A F κ Ω Q r hr f p hbase ρ.toMonoidHom π.toMonoidHom hπ'
  rw [ArithmeticSection.splittingFrobeniusDifferences_eq_inertia k κ π D hsurj, hI]

end NativeInertia

end AnabelianGeometry.FiniteField
