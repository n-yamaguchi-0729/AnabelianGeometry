/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspResidueConstants
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationLocalizedBaseDecomposition

/-!
# The same closed-cusp residue map after localization over the constants

A chosen geometric normalization prime contracts to the original prime.
Its rational residue map agrees on the original local coefficients with the
residue embedding constructed from that contraction.
-/

public section

noncomputable section

open SchemeTheory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

universe u

/-- Contraction along the actual normalization coefficient map retains the
residue of the original local coefficients in the common constant field. -/
theorem closedCuspResidueMap_eq_localized_geometric_residue
    (k A B R κ Ω : Type u)
    [Field k] [CommRing A] [CommRing B] [CommRing R] [IsLocalRing R] [Field κ] [Field Ω]
    [Algebra k A] [Algebra k κ] [Algebra k Ω] [Algebra κ Ω]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra B R]
    [Algebra A Ω] [Algebra B Ω] [Algebra R Ω]
    [IsScalarTower k A Ω] [IsScalarTower k κ Ω]
    [IsScalarTower A B Ω] [IsScalarTower B R Ω]
    [Algebra κ R] [IsScalarTower κ R Ω] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
    (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
    [Algebra.IsAlgebraic k (A ⧸ Q.under A)]
    (q : Ideal (normalizationCommAlgCat R Ω)) [q.IsMaximal]
    (hQ : q.comap (normalizationIntegralLocalizedBaseRingMap A B R Ω) = Q)
    (r : R →ₐ[κ] κ) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal R)
    (a : A) :
    closedCuspResidueMap k A κ Ω Q a = r (algebraMap B R (algebraMap A B a)) := by
  let φ := normalizationIntegralLocalizedBaseRingMap A B R Ω
  let qmap := Ideal.quotientMap q φ (le_of_eq hQ.symm)
  let r₀ := arithmeticConstantResidueMap k A κ Ω Q
  let r₁ := arithmeticConstantResidueMap κ R κ Ω q
  have hconst (x : κ) : φ (arithmeticConstantNormalizationMap k A κ Ω x) =
      arithmeticConstantNormalizationMap κ R κ Ω x := by
    apply Subtype.ext
    exact normalizationIntegralLocalizedBaseRingMap_toAmbient A B R Ω _
  let b := algebraMap B R (algebraMap A B a)
  have hcoef : φ (algebraMap A (normalizationCommAlgCat A Ω) a) =
      algebraMap R (normalizationCommAlgCat R Ω) b := by
    apply Subtype.ext
    exact (normalizationIntegralLocalizedBaseRingMap_toAmbient A B R Ω _).trans
      ((IsScalarTower.algebraMap_apply A B Ω a).trans
        (IsScalarTower.algebraMap_apply B R Ω (algebraMap A B a)))
  have hqmap (x : κ) : qmap (r₀ x) = r₁ x :=
    congrArg (Ideal.Quotient.mk q) (hconst x)
  let y := closedCuspResidueMap k A κ Ω Q a
  apply (arithmeticConstantResidueMap_bijective κ R κ Ω q r hr).injective
  change r₁ y = r₁ (r b)
  calc
    r₁ y = qmap (r₀ y) := (hqmap y).symm
    _ = qmap (Ideal.Quotient.mk Q (algebraMap A (normalizationCommAlgCat A Ω) a)) :=
      congrArg qmap (closedCuspResidueMap_coefficient k A κ Ω Q a)
    _ = Ideal.Quotient.mk q (algebraMap R (normalizationCommAlgCat R Ω) b) :=
      congrArg (Ideal.Quotient.mk q) hcoef
    _ = r₁ (r b) := by
      have h := arithmeticConstantResidueMap_coefficient κ R κ Ω q r hr b
      exact h.trans (congrArg r₁ (Algebra.algebraMap_self_apply (r b)))

end AnabelianGeometry.CuspidalInertia
