module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseContraction
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspAmbientContraction
public import Nyll.EtaleFundamentalGroups.Inertia.PlaceCoefficientRingMap

/-! # Contracting the same point on a covering field after a coefficient extension -/

@[expose] public section

noncomputable section

open AlgebraicCurve SchemeTheory

namespace EtaleFundamentalGroups.Inertia

attribute [local instance 0] Place.valuationSubringAlgebra

/-- The two coefficient paths in the actual cover field square agree
because they give the same embedding of the original field in Ω. -/
theorem coverFieldCoefficientSquare_of_ambient
    (F E L M Ω : Type) [Field F] [Field E] [Field L] [Field M] [Field Ω]
    [Algebra F E] [Algebra F L] [Algebra E M] [Algebra L M]
    [Algebra F Ω] [Algebra E Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower F E Ω] [IsScalarTower F L Ω]
    [IsScalarTower E M Ω] [IsScalarTower L M Ω] :
    (algebraMap E M).comp (algebraMap F E) = (algebraMap L M).comp (algebraMap F L) := by
  apply RingHom.ext
  intro x
  apply (algebraMap M Ω).injective
  exact (IsScalarTower.algebraMap_apply E M Ω (algebraMap F E x)).symm.trans
    ((IsScalarTower.algebraMap_apply F E Ω x).symm.trans
      ((IsScalarTower.algebraMap_apply F L Ω x).trans
        (IsScalarTower.algebraMap_apply L M Ω (algebraMap F L x))))

/-- The finite normalization map induced by the same extension on the
original coefficient and covering fields. -/
def normalizationCoverCoefficientMap
    (A B L M : Type) [CommRing A] [CommRing B] [Field L] [Field M]
    [Algebra A B] [Algebra A L] [Algebra A M] [Algebra L M] [Algebra B M]
    [IsScalarTower A L M] [IsScalarTower A B M] :
    integralClosure A L →+* integralClosure B M :=
  let f := IsScalarTower.toAlgHom A L M
  { toFun := fun x => ⟨f x.val, (x.property.map f).tower_top (A := B)⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun x y => Subtype.ext (map_mul f x.val y.val)
    map_zero' := Subtype.ext (map_zero f)
    map_add' := fun x y => Subtype.ext (map_add f x.val y.val) }

/-- Contraction to the original finite covering field commutes with
contraction between the two absolute normalization rings. -/
theorem absoluteNormalizationPrimeContraction_comap_coefficientMap
    (A B L M Ω : Type) [CommRing A] [CommRing B] [Field L] [Field M] [Field Ω]
    [Algebra A B] [Algebra A L] [Algebra A M] [Algebra L M] [Algebra B M]
    [IsScalarTower A L M] [IsScalarTower A B M]
    [Algebra A Ω] [Algebra B Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower A B Ω] [IsScalarTower A L Ω] [IsScalarTower B M Ω] [IsScalarTower L M Ω]
    (Q : Ideal (integralClosure B Ω)) :
    let c := normalizationCoverCoefficientMap A B Ω Ω
    absoluteNormalizationPrimeContraction (A := A) (L := L) (Omega := Ω) (Q.comap c) =
      (absoluteNormalizationPrimeContraction (A := B) (L := M) (Omega := Ω) Q).comap
        (normalizationCoverCoefficientMap A B L M) := by
  intro c
  let i₀ := finiteNormalizationToAbsoluteNormalization (A := A) (L := L) (Omega := Ω)
  let i := finiteNormalizationToAbsoluteNormalization (A := B) (L := M) (Omega := Ω)
  let j := normalizationCoverCoefficientMap A B L M
  have h (x : integralClosure A L) : c (i₀ x) = i (j x) := by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply L M Ω (x : L)
  ext x
  change c (i₀ x) ∈ Q ↔ i (j x) ∈ Q
  rw [h]

/-- An arithmetic prime characterized by its actual ambient values has the
same finite contraction, independently of how its chart was supplied. -/
theorem absoluteNormalizationPrimeContraction_of_ambient
    (A B L M Ω : Type) [CommRing A] [CommRing B] [Field L] [Field M] [Field Ω]
    [Algebra A B] [Algebra A L] [Algebra A M] [Algebra L M] [Algebra B M]
    [IsScalarTower A L M] [IsScalarTower A B M]
    [Algebra A Ω] [Algebra B Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower A L Ω] [IsScalarTower B M Ω] [IsScalarTower L M Ω]
    (P : Ideal (normalizationCommAlgCat A Ω)) (Q : Ideal (normalizationCommAlgCat B Ω))
    (hP : NormalizationPrimeContractsAlongAmbient P Q) :
    absoluteNormalizationPrimeContraction (A := A) (L := L) (Omega := Ω) P =
      (absoluteNormalizationPrimeContraction (A := B) (L := M) (Omega := Ω) Q).comap
        (normalizationCoverCoefficientMap A B L M) := by
  let i₀ := finiteNormalizationToAbsoluteNormalization (A := A) (L := L) (Omega := Ω)
  let i := finiteNormalizationToAbsoluteNormalization (A := B) (L := M) (Omega := Ω)
  let j := normalizationCoverCoefficientMap A B L M
  ext x
  let a : normalizationCommAlgCat A Ω := i₀ x
  let b : normalizationCommAlgCat B Ω := i (j x)
  change a ∈ P ↔ b ∈ Q
  have he : normalizationCommAlgInclusion B Ω b = normalizationCommAlgInclusion A Ω a :=
    (IsScalarTower.algebraMap_apply L M Ω (x : L)).symm
  constructor
  · intro ha
    obtain ⟨z, hz, haz⟩ := (hP a).mp ha
    have hz' : z = b := Subtype.ext (haz.trans he.symm)
    exact hz' ▸ hz
  · intro h
    exact (hP a).mpr ⟨b, h, he⟩

/-- The actual arithmetic normalization prime contracted to the arithmetic
covering field equals the contraction of the same geometric finite prime.
The two maps are through the original common ambient field. -/
theorem absoluteNormalizationPrimeContraction_coefficient_extension
    (A B L M Ω : Type) [CommRing A] [CommRing B] [Field L] [Field M] [Field Ω]
    [Algebra A B] [Algebra A L] [Algebra A M] [Algebra L M] [Algebra B M]
    [IsScalarTower A L M] [IsScalarTower A B M] [Algebra.IsIntegral A B]
    [Algebra A Ω] [Algebra B Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower A B Ω] [IsScalarTower A L Ω] [IsScalarTower B M Ω] [IsScalarTower L M Ω]
    (Q : Ideal (integralClosure B Ω)) :
    let e := normalizationIntegralBaseRingEquiv A B Ω
    let Q₀ := Q.comap e.symm.toRingHom
    absoluteNormalizationPrimeContraction (A := A) (L := L) (Omega := Ω) Q₀ =
      (absoluteNormalizationPrimeContraction (A := B) (L := M) (Omega := Ω) Q).comap
        (normalizationCoverCoefficientMap A B L M) := by
  intro e Q₀
  let i₀ := finiteNormalizationToAbsoluteNormalization (A := A) (L := L) (Omega := Ω)
  let i := finiteNormalizationToAbsoluteNormalization (A := B) (L := M) (Omega := Ω)
  let j := normalizationCoverCoefficientMap A B L M
  have h (x : integralClosure A L) : e.symm (i₀ x) = i (j x) := by
    apply Subtype.ext
    have hco := normalizationIntegralBaseRingEquiv_toAmbient A B Ω (e.symm (i₀ x))
    change (e (e.symm (i₀ x))).val = (e.symm (i₀ x)).val at hco
    rw [e.apply_symm_apply] at hco
    change (e.symm (i₀ x)).val = algebraMap M Ω (algebraMap L M (x : L))
    exact hco.symm.trans (IsScalarTower.algebraMap_apply L M Ω (x : L))
  ext x
  change e.symm (i₀ x) ∈ Q ↔ i (j x) ∈ Q
  rw [h]

/-- The two actual finite normalization centers agree by contraction when
the place orders agree under the same covering-field coefficient map. -/
theorem fiberCenter_coefficient_extension
    {k κ F E L M : Type} [Field k] [Field κ] [Field F] [Field E] [Field L] [Field M]
    [Algebra k F] [Algebra κ E] [Algebra k L] [Algebra κ M] [Algebra F L] [Algebra E M]
    [Algebra L M] [IsScalarTower k F L] [IsScalarTower κ E M]
    [FiniteDimensional F L] [FiniteDimensional E M]
    [Algebra.IsSeparable F L] [Algebra.IsSeparable E M]
    (p : Place k F) (q : Place κ E)
    [Algebra p.toValuationSubring q.toValuationSubring] [Algebra p.toValuationSubring M]
    [IsScalarTower p.toValuationSubring L M]
    [IsScalarTower p.toValuationSubring q.toValuationSubring M]
    (v : Place k L) (w : Place κ M) (hv : v.restrict F = p) (hw : w.restrict E = q)
    (hord : ∀ x : L, w.ord (algebraMap L M x) = v.ord x) :
    (Place.fiberCenter L p hv).asIdeal = (Place.fiberCenter M q hw).asIdeal.comap
      (normalizationCoverCoefficientMap p.toValuationSubring q.toValuationSubring L M) := by
  let j := normalizationCoverCoefficientMap p.toValuationSubring q.toValuationSubring L M
  ext x
  change x ∈ (Place.fiberCenter L p hv).asIdeal ↔ j x ∈ (Place.fiberCenter M q hw).asIdeal
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact iff_of_true (Ideal.zero_mem _) (Ideal.zero_mem _)
  have hxL : algebraMap (Place.integralClosureAt L p) L x ≠ 0 := fun h => hx (Subtype.ext h)
  have hj : j x ≠ 0 := by
    intro h
    exact ((map_ne_zero (algebraMap L M)).mpr hxL)
      (congrArg (fun z : Place.integralClosureAt M q => (z : M)) h)
  rw [Place.mem_fiberCenter_iff_ord_pos hv hx, Place.mem_fiberCenter_iff_ord_pos hw hj]
  exact (congrArg (fun a : ℤ => 0 < a) (hord (x : L))).symm.to_iff

/-- The finite arithmetic cover place is selected by the contraction of the
same geometric absolute prime. This only needs the local coefficient map. -/
theorem arithmeticCoverPlace_contraction_of_geometric
    {k κ F E L M Ω : Type} [Field k] [Field κ] [Field F] [Field E] [Field L] [Field M] [Field Ω]
    [Algebra k F] [Algebra κ E] [Algebra k L] [Algebra κ M] [Algebra F L] [Algebra E M]
    [Algebra L M] [IsScalarTower k F L] [IsScalarTower κ E M]
    [FiniteDimensional F L] [FiniteDimensional E M]
    [Algebra.IsSeparable F L] [Algebra.IsSeparable E M]
    (p : Place k F) (q : Place κ E)
    [Algebra p.toValuationSubring q.toValuationSubring] [Algebra p.toValuationSubring M]
    [IsScalarTower p.toValuationSubring L M]
    [IsScalarTower p.toValuationSubring q.toValuationSubring M]
    [Algebra p.toValuationSubring Ω] [Algebra q.toValuationSubring Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower p.toValuationSubring q.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring L Ω] [IsScalarTower q.toValuationSubring M Ω]
    [IsScalarTower L M Ω]
    (Q : Ideal (integralClosure q.toValuationSubring Ω))
    (v : Place k L) (w : Place κ M) (hv : v.restrict F = p) (hw : w.restrict E = q)
    (hord : ∀ x : L, w.ord (algebraMap L M x) = v.ord x)
    (hG : (Place.fiberCenter M q hw).asIdeal = absoluteNormalizationPrimeContraction
      (A := q.toValuationSubring) (L := M) (Omega := Ω) Q) :
    let c := normalizationCoverCoefficientMap p.toValuationSubring q.toValuationSubring Ω Ω
    (Place.fiberCenter L p hv).asIdeal = absoluteNormalizationPrimeContraction
        (A := p.toValuationSubring) (L := L) (Omega := Ω) (Q.comap c) := by
  intro c
  let j := normalizationCoverCoefficientMap p.toValuationSubring q.toValuationSubring L M
  have hP := fiberCenter_coefficient_extension p q v w hv hw hord
  have hC := absoluteNormalizationPrimeContraction_comap_coefficientMap
    p.toValuationSubring q.toValuationSubring L M Ω Q
  exact hP.trans ((congrArg (fun H : Ideal (Place.integralClosureAt M q) =>
    H.comap j) hG).trans hC.symm)

/-- The literal arithmetic cover place contracts the arithmetic prime
specified by the ambient values of the selected geometric prime. -/
theorem arithmeticCoverPlace_contraction_of_ambient
    {k κ F E L M Ω : Type} [Field k] [Field κ] [Field F] [Field E] [Field L] [Field M] [Field Ω]
    [Algebra k F] [Algebra κ E] [Algebra k L] [Algebra κ M] [Algebra F L] [Algebra E M]
    [Algebra L M] [IsScalarTower k F L] [IsScalarTower κ E M]
    [FiniteDimensional F L] [FiniteDimensional E M]
    [Algebra.IsSeparable F L] [Algebra.IsSeparable E M]
    (p : Place k F) (q : Place κ E)
    [Algebra p.toValuationSubring q.toValuationSubring] [Algebra p.toValuationSubring M]
    [IsScalarTower p.toValuationSubring L M]
    [IsScalarTower p.toValuationSubring q.toValuationSubring M]
    [Algebra p.toValuationSubring Ω] [Algebra q.toValuationSubring Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower p.toValuationSubring L Ω] [IsScalarTower q.toValuationSubring M Ω]
    [IsScalarTower L M Ω]
    (P : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    (Q : Ideal (normalizationCommAlgCat q.toValuationSubring Ω))
    (hP : NormalizationPrimeContractsAlongAmbient P Q)
    (v : Place k L) (w : Place κ M) (hv : v.restrict F = p) (hw : w.restrict E = q)
    (hord : ∀ x : L, w.ord (algebraMap L M x) = v.ord x)
    (hG : (Place.fiberCenter M q hw).asIdeal = absoluteNormalizationPrimeContraction
      (A := q.toValuationSubring) (L := M) (Omega := Ω) Q) :
    (Place.fiberCenter L p hv).asIdeal = absoluteNormalizationPrimeContraction
        (A := p.toValuationSubring) (L := L) (Omega := Ω) P := by
  let j := normalizationCoverCoefficientMap p.toValuationSubring q.toValuationSubring L M
  have hco := fiberCenter_coefficient_extension p q v w hv hw hord
  have hC := absoluteNormalizationPrimeContraction_of_ambient
    p.toValuationSubring q.toValuationSubring L M Ω P Q hP
  exact hco.trans ((congrArg (fun H : Ideal (Place.integralClosureAt M q) =>
    H.comap j) hG).trans hC.symm)

/-- The original covering-field square supplies the local coefficient
algebras for the arithmetic finite center selected by the same ambient prime. -/
theorem arithmeticCoverPlace_contraction_of_fieldSquare
    {k κ F E L M Ω : Type} [Field k] [Field κ] [Field F] [Field E] [Field L] [Field M] [Field Ω]
    [Algebra k F] [Algebra κ E] [Algebra k L] [Algebra κ M] [Algebra F L] [Algebra E M]
    [Algebra F E] [Algebra L M] [IsScalarTower k F L] [IsScalarTower κ E M]
    [Algebra F Ω] [Algebra E Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower F L Ω] [IsScalarTower E M Ω] [IsScalarTower L M Ω]
    [FiniteDimensional F L] [FiniteDimensional E M]
    [Algebra.IsSeparable F L] [Algebra.IsSeparable E M]
    (hSquare : (algebraMap E M).comp (algebraMap F E) =
      (algebraMap L M).comp (algebraMap F L))
    (p : Place k F) (q : Place κ E)
    [Algebra p.toValuationSubring Ω] [Algebra q.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring F Ω] [IsScalarTower q.toValuationSubring E Ω]
    (P : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    (Q : Ideal (normalizationCommAlgCat q.toValuationSubring Ω))
    (hP : NormalizationPrimeContractsAlongAmbient P Q)
    (v : Place k L) (w : Place κ M) (hv : v.restrict F = p) (hw : w.restrict E = q)
    (hp : ∀ x : F, q.ord (algebraMap F E x) = p.ord x)
    (hwOrd : ∀ x : L, w.ord (algebraMap L M x) = v.ord x) :
    let : IsScalarTower p.toValuationSubring L Ω :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (IsScalarTower.algebraMap_apply p.toValuationSubring F Ω a).trans
          (IsScalarTower.algebraMap_apply F L Ω a.val))
    let : IsScalarTower q.toValuationSubring M Ω :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (IsScalarTower.algebraMap_apply q.toValuationSubring E Ω a).trans
          (IsScalarTower.algebraMap_apply E M Ω a.val))
    (Place.fiberCenter M q hw).asIdeal = absoluteNormalizationPrimeContraction
      (A := q.toValuationSubring) (L := M) (Omega := Ω) Q →
    (Place.fiberCenter L p hv).asIdeal = absoluteNormalizationPrimeContraction
        (A := p.toValuationSubring) (L := L) (Omega := Ω) P := by
  intro pAmbient qAmbient hG
  let A := p.toValuationSubring
  let B := q.toValuationSubring
  let : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  let : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq' hSquare
  let : IsScalarTower A F M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower B E M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A L M := IsScalarTower.to₁₃₄ A F L M
  let : Algebra A B := (placeCoefficientRingMap p q (algebraMap F E) hp).toAlgebra
  let : IsScalarTower A B M := placeCoefficientRingMap_ambientTower p q hp
  exact arithmeticCoverPlace_contraction_of_ambient p q P Q hP v w hv hw hwOrd hG

/-- The arithmetic absolute prime and its finite contraction use the same
geometric prime. The finite contraction gives the specified actual arithmetic
cover place, so its local decomposition can be computed in the original cover. -/
theorem arithmeticCoverPrime_of_geometric
    {k κ F E L M Ω : Type} [Field k] [Field κ] [Field F] [Field E] [Field L] [Field M] [Field Ω]
    [Algebra k F] [Algebra κ E] [Algebra k L] [Algebra κ M] [Algebra F L] [Algebra E M]
    [Algebra L M] [IsScalarTower k F L] [IsScalarTower κ E M]
    [FiniteDimensional F L] [FiniteDimensional E M]
    [Algebra.IsSeparable F L] [Algebra.IsSeparable E M]
    (p : Place k F) (q : Place κ E)
    [Algebra p.toValuationSubring q.toValuationSubring]
    [Algebra.IsIntegral p.toValuationSubring q.toValuationSubring]
    [Algebra p.toValuationSubring M]
    [IsScalarTower p.toValuationSubring L M]
    [IsScalarTower p.toValuationSubring q.toValuationSubring M]
    [Algebra p.toValuationSubring Ω] [Algebra q.toValuationSubring Ω] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower p.toValuationSubring q.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring L Ω] [IsScalarTower q.toValuationSubring M Ω]
    [IsScalarTower L M Ω]
    (Q : Ideal (integralClosure q.toValuationSubring Ω)) [hQ : Q.IsMaximal]
    (v : Place k L) (w : Place κ M) (hv : v.restrict F = p) (hw : w.restrict E = q)
    (hord : ∀ x : L, w.ord (algebraMap L M x) = v.ord x)
    (hG : (Place.fiberCenter M q hw).asIdeal = absoluteNormalizationPrimeContraction
      (A := q.toValuationSubring) (L := M) (Omega := Ω) Q) :
    let e := normalizationIntegralBaseRingEquiv p.toValuationSubring q.toValuationSubring Ω
    let Q₀ := Q.comap e.symm.toRingHom
    Q₀.IsMaximal ∧ (Place.fiberCenter L p hv).asIdeal = absoluteNormalizationPrimeContraction
        (A := p.toValuationSubring) (L := L) (Omega := Ω) Q₀ := by
  intro e Q₀
  have hmax : Q₀.IsMaximal := Ideal.comap_isMaximal_of_surjective
    e.symm.toRingHom e.symm.surjective (K := Q) (H := hQ)
  let j := normalizationCoverCoefficientMap p.toValuationSubring q.toValuationSubring L M
  have hP := fiberCenter_coefficient_extension p q v w hv hw hord
  have hC := absoluteNormalizationPrimeContraction_coefficient_extension
    p.toValuationSubring q.toValuationSubring L M Ω Q
  exact ⟨hmax, hP.trans ((congrArg (fun H : Ideal (Place.integralClosureAt M q) =>
    H.comap j) hG).trans hC.symm)⟩

end EtaleFundamentalGroups.Inertia
