/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffineScheme
public import Nyll.AlgebraicCurves.Models.FunctionFields.WeierstrassCoordinateRingIsomorphism

/-! # The j-invariant of an affine Weierstrass scheme -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeierstrassCurve

universe u

/-- A coefficient-preserving isomorphism of affine Weierstrass schemes
with `a₁ = a₃ = 0` identifies their j-invariants. -/
theorem j_eq_of_affineSchemeIso {K : Type u} [Field K] [CharZero K]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₁' : W'.a₁ = 0) (h₃' : W'.a₃ = 0)
    (I : W.affineScheme ≅ W'.affineScheme)
    (hI : I.hom ≫ W'.affineSchemeToBase = W.affineSchemeToBase) : W.j = W'.j := by
  let J := (Scheme.Spec.preimageIso I).unop
  let E : W'.toAffine.CoordinateRing ≃+* W.toAffine.CoordinateRing := J.commRingCatIsoToRingEquiv
  have hE (z : K) : E (algebraMap K W'.toAffine.CoordinateRing z) =
      algebraMap K W.toAffine.CoordinateRing z := by
    have heq := congrArg (fun f : W.affineScheme ⟶ Spec (.of K) => (Spec.preimage f).hom z) hI
    change (Spec.preimage (I.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K W'.toAffine.CoordinateRing)))).hom z =
        (Spec.preimage (Spec.map
          (CommRingCat.ofHom (algebraMap K W.toAffine.CoordinateRing)))).hom z
      at heq
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at heq
    exact heq
  exact (Affine.j_eq_of_coordinateRingEquiv (AlgEquiv.ofCommutes E hE) h₁' h₃' h₁ h₃).symm

/-- Different j-invariants obstruct every coefficient-preserving isomorphism
of the affine Weierstrass curves with `a₁ = a₃ = 0`. -/
theorem affineScheme_not_iso_of_j_ne {K : Type u} [Field K] [CharZero K]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₁' : W'.a₁ = 0) (h₃' : W'.a₃ = 0)
    (hj : W.j ≠ W'.j) (I : W.affineScheme ≅ W'.affineScheme) :
    I.hom ≫ W'.affineSchemeToBase ≠ W.affineSchemeToBase :=
  fun hI => hj (j_eq_of_affineSchemeIso W W' h₁ h₃ h₁' h₃' I hI)

/-- Distinct j-invariants remain an obstruction to isomorphism of affine Weierstrass
curves with `a₁ = a₃ = 0` after any extension of the coefficient field. -/
theorem affineScheme_baseChange_not_iso_of_j_ne {K L : Type u}
    [Field K] [Field L] [CharZero L] [Algebra K L]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₁' : W'.a₁ = 0) (h₃' : W'.a₃ = 0)
    (hj : W.j ≠ W'.j) :
    let V := W.baseChange L
    let V' := W'.baseChange L
    ∀ I : V.affineScheme ≅ V'.affineScheme,
      I.hom ≫ V'.affineSchemeToBase ≠ V.affineSchemeToBase := by
  intro V V' I
  let : V.IsElliptic := inferInstanceAs ((W.map (algebraMap K L)).IsElliptic)
  let : V'.IsElliptic := inferInstanceAs ((W'.map (algebraMap K L)).IsElliptic)
  have hV₁ : V.a₁ = 0 := by simp only [V, baseChange, map_a₁, h₁, map_zero]
  have hV₃ : V.a₃ = 0 := by simp only [V, baseChange, map_a₃, h₃, map_zero]
  have hV₁' : V'.a₁ = 0 := by simp only [V', baseChange, map_a₁, h₁', map_zero]
  have hV₃' : V'.a₃ = 0 := by simp only [V', baseChange, map_a₃, h₃', map_zero]
  have hjV : V.j ≠ V'.j := by
    intro he
    apply hj
    apply (algebraMap K L).injective
    simpa only [V, V', baseChange, map_j] using he
  exact affineScheme_not_iso_of_j_ne V V' hV₁ hV₃ hV₁' hV₃' hjV I

end WeierstrassCurve
