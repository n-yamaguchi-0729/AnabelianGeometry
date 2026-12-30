/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.DecompositionSectionGeneration
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionTransport
public import Nyll.AnabelianGeometry.FiniteField.CuspCosetGeometry
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Actual Frobenius evaluations and their abelianized cosets

At fixed finite constants, the Frobenius evaluations of actual sections in
a compact decomposition subgroup are exactly its elements with the original
Frobenius label. Their image in any commutative quotient is one coset of the
image of the full arithmetic kernel intersection. For a native rational
normalization prime, this intersection is its full inertia image.

The source consists of literal continuous sections. Abelianization is applied
explicitly to their values; raw section germs are not identified with a
cohomology group. The final transport identity uses the same marked group
isomorphism on the original sections and on the actual abelianizations.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian SchemeTheory

namespace AnabelianGeometry.FiniteField

universe u v w

namespace ArithmeticSection

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  {P : Type v} [Group P] [TopologicalSpace P]
  (π : P →ₜ* Gal(κ/k)) (D : Subgroup P)

/-- The original Frobenius values of all literal sections whose entire
ranges lie in the specified subgroup. -/
def frobeniusValues : Set P :=
  {x | ∃ s : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)),
    s.hom.toMonoidHom.range ≤ D ∧
      s.hom ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩ = x}

/-- Every element of a compact subgroup with the actual Frobenius label
lies on an actual continuous section inside that subgroup. -/
theorem mem_frobeniusValues_iff
    [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P]
    [CompactSpace D] (x : P) :
    x ∈ frobeniusValues k κ π D ↔
      x ∈ D ∧ π x = FiniteField.frobeniusAlgEquivOfAlgebraic k κ := by
  constructor
  · rintro ⟨s, hs, hF⟩
    refine ⟨hs ⟨⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩, hF⟩, ?_⟩
    exact (congrArg π hF).symm.trans
      (s.over ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩)
  · rintro ⟨hx, hπx⟩
    let πD : D →ₜ* Gal(κ/k) := π.comp
      { toMonoidHom := D.subtype
        continuous_toFun := continuous_subtypeVal }
    obtain ⟨s, hs, hsF⟩ := exists_finiteField_section_through_frobenius
      k κ πD ⟨x, hx⟩ hπx
    let t : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)) :=
      { hom :=
          { toFun := fun γ => (s γ.val).val
            map_one' := congrArg Subtype.val s.map_one
            map_mul' := fun γ δ => congrArg Subtype.val (s.map_mul γ.val δ.val)
            continuous_toFun := continuous_subtypeVal.comp
              (s.continuous_toFun.comp continuous_subtypeVal) }
        over := fun γ => hs γ.val }
    refine ⟨t, ?_, congrArg Subtype.val hsF⟩
    rintro y ⟨γ, rfl⟩
    exact (s γ.val).property

/-- A commutative quotient of all actual section evaluations is the full
coset of the original arithmetic kernel intersection, not only a selected
tame character or a chosen set of section representatives. -/
theorem image_frobeniusValues_eq_coset
    [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P]
    [CompactSpace D]
    {B : Type w} [CommGroup B] (χ : P →* B)
    (d : P) (hd : d ∈ D)
    (hdπ : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    χ '' frobeniusValues k κ π D =
      CuspCosetGeometry.coset (χ d) ((D ⊓ π.toMonoidHom.ker).map χ) := by
  apply Set.ext
  intro b
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxD, hxπ⟩ := (mem_frobeniusValues_iff k κ π D x).mp hx
    refine ⟨d⁻¹ * x, ⟨D.mul_mem (D.inv_mem hd) hxD, ?_⟩, ?_⟩
    · change π (d⁻¹ * x) = 1
      rw [map_mul, map_inv, hdπ, hxπ, inv_mul_cancel]
    · rw [map_mul, map_inv]
  · rintro ⟨i, hi, hib⟩
    refine ⟨d * i, (mem_frobeniusValues_iff k κ π D (d * i)).mpr ?_, ?_⟩
    · refine ⟨D.mul_mem hd hi.1, ?_⟩
      have hiπ : π i = 1 := hi.2
      rw [map_mul, hiπ, mul_one]
      exact hdπ
    · rw [map_mul, hib, mul_inv_cancel_left]

/-- The actual abelianized Frobenius evaluations at the fixed finite
constant field. This is a set in the original topological abelianization. -/
def abelianizedFrobeniusValues [IsTopologicalGroup P] :
    Set (TopologicalAbelianization P) :=
  (TopologicalAbelianization.mk P) '' frobeniusValues k κ π D

/-- The explicit abelianization of the actual section evaluations is a
coset of the full inertia intersection image. -/
theorem abelianizedFrobeniusValues_eq_coset
    [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P]
    [CompactSpace D] (d : P) (hd : d ∈ D)
    (hdπ : π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    abelianizedFrobeniusValues k κ π D =
      CuspCosetGeometry.coset (TopologicalAbelianization.mk P d)
        ((D ⊓ π.toMonoidHom.ker).map (TopologicalAbelianization.mk P)) :=
  image_frobeniusValues_eq_coset k κ π D (TopologicalAbelianization.mk P) d hd hdπ

section Transport

variable {Q : Type w} [Group Q] [TopologicalSpace Q]
  {π' : Q →ₜ* Gal(κ/k)}

omit [IsAlgClosed κ] in
/-- Transport of literal sections gives transport of their Frobenius
values under the same marked isomorphism. -/
theorem image_frobeniusValues_transport
    (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) :
    e '' frobeniusValues k κ π D =
      frobeniusValues k κ π' (D.map e.toMonoidHom) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, ⟨s, hs, hsF⟩, rfl⟩
    refine ⟨transport e he s, ?_, congrArg e hsF⟩
    rintro z ⟨γ, rfl⟩
    exact ⟨s.hom γ, hs ⟨γ, rfl⟩, rfl⟩
  · rintro ⟨t, ht, htF⟩
    let s := (transportEquiv e he).symm t
    have hst : transport e he s = t := (transportEquiv e he).apply_symm_apply t
    have hvalue (γ : (⊤ : OpenSubgroup Gal(κ/k))) : e (s.hom γ) = t.hom γ :=
      congrArg (fun r : ArithmeticSection π' ⊤ => r.hom γ) hst
    have hs : s.hom.toMonoidHom.range ≤ D := by
      rintro x ⟨γ, rfl⟩
      obtain ⟨d, hd, hdt⟩ := ht ⟨γ, rfl⟩
      exact e.injective (hdt.trans (hvalue γ).symm) ▸ hd
    refine ⟨s.hom ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩,
      ⟨s, hs, rfl⟩, ?_⟩
    exact (hvalue _).trans htF

omit [IsAlgClosed κ] in
/-- The map on actual abelianized evaluation sets is the abelianization
of the same original marked isomorphism. No matching of point families is
an input to this transport calculation. -/
theorem image_abelianizedFrobeniusValues_transport
    [IsTopologicalGroup P] [IsTopologicalGroup Q]
    (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) :
    TopologicalAbelianization.congr e '' abelianizedFrobeniusValues k κ π D =
      abelianizedFrobeniusValues k κ π' (D.map e.toMonoidHom) := by
  let V := frobeniusValues k κ π D
  have hmap : TopologicalAbelianization.congr e ∘ TopologicalAbelianization.mk P =
      TopologicalAbelianization.mk Q ∘ e := by
    funext x
    exact TopologicalAbelianization.congr_apply_mk e x
  change TopologicalAbelianization.congr e '' (TopologicalAbelianization.mk P '' V) =
    TopologicalAbelianization.mk Q '' frobeniusValues k κ π' (D.map e.toMonoidHom)
  calc
    _ = (TopologicalAbelianization.congr e ∘ TopologicalAbelianization.mk P) '' V :=
      Set.image_image (TopologicalAbelianization.congr e) (TopologicalAbelianization.mk P) V
    _ = (TopologicalAbelianization.mk Q ∘ e) '' V :=
      congrArg (fun f : P → TopologicalAbelianization Q => f '' V) hmap
    _ = TopologicalAbelianization.mk Q '' (e '' V) :=
      (Set.image_image (TopologicalAbelianization.mk Q) e V).symm
    _ = _ := congrArg (fun S : Set Q => TopologicalAbelianization.mk Q '' S)
      (image_frobeniusValues_transport k κ π D e he)

end Transport

end ArithmeticSection

section NativeFirstQuotient

attribute [local instance] normalizationCommAlgGaloisAction

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  (A F Ω : Type u)
  [CommRing A] [IsLocalRing A] [IsIntegrallyClosed A] [Field F] [Field Ω]
  [Algebra k A] [Algebra k F] [Algebra k Ω]
  [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsSepClosure F Ω] [IsSepClosed Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  (r : A →ₐ[k] k) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A)
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
  (hbase : (ξ F Ω ≫ j) ≫ c = ξ k Ω)

include hr hbase in
/-- At an original rational normalization prime, the actual first-quotient
section evaluations give one full-inertia coset in its actual topological
abelianization. The Frobenius lift, compact decomposition group and equality
with the full native inertia intersection are all constructed internally. -/
theorem normalizationFirstDecomposition_abelianizedFrobeniusValues_eq_coset :
    let π₀ := arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)
    let P := ArithmeticFirstQuotient π₀.toMonoidHom.ker
    let π := arithmeticFirstProjection π₀
    let q := (arithmeticFirstMk π₀.toMonoidHom.ker).comp
      (fieldSourceAbsoluteGaloisHom F Ω j)
    let D := (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q)).range
    let I := (Q.inertia Gal(Ω/F)).map q.toMonoidHom
    ∃ d : P, d ∈ D ∧ π d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
      ArithmeticSection.abelianizedFrobeniusValues k κ π D =
        CuspCosetGeometry.coset (TopologicalAbelianization.mk P d)
          (I.map (TopologicalAbelianization.mk P)) := by
  intro π₀ P π q D I
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have : CompactSpace π₀.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker π₀
  have : TotallyDisconnectedSpace P :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel π₀.toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed π₀.toMonoidHom.ker)
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (normalizationDecompositionImage_isCompact A F Ω Q q)
  obtain ⟨δ, hδ, hδπ⟩ :=
    (normalLocal_arithmetic_decomposition_image_data k A F κ Ω Q r hr c j hbase).2.2
      (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  let d : P := arithmeticFirstMk π₀.toMonoidHom.ker δ
  have hd : d ∈ D := by
    obtain ⟨d₀, hd₀⟩ := hδ
    exact ⟨d₀, congrArg (arithmeticFirstMk π₀.toMonoidHom.ker) hd₀⟩
  have hcap : D ⊓ π.toMonoidHom.ker = I :=
    normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
      k A F κ Ω Q r hr c j hbase (arithmeticFirstMk π₀.toMonoidHom.ker).toMonoidHom
      π.toMonoidHom rfl
  refine ⟨d, hd, hδπ, ?_⟩
  rw [ArithmeticSection.abelianizedFrobeniusValues_eq_coset k κ π D d hd hδπ, hcap]

end NativeFirstQuotient

end AnabelianGeometry.FiniteField
