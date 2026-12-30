/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.AlignedClosedCuspNormalizer
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceSemilinearNaturality

/-! # Arithmetic compatibility of a cover at aligned generic points -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

/-- A comparison of generic sources over the same algebraic coefficients
identifies the covering arithmetic map with ordinary scalar restriction. -/
theorem arithmeticFundamentalGroupHom_alignedCoverInclusion
    (k E K F L Ω Λ : Type u) [Field k] [Field E] [Field K] [Field F] [Field L]
    [Field Ω] [Field Λ] [Algebra k K] [Algebra k E] [Algebra E K] [IsScalarTower k E K]
    [Algebra k F] [Algebra E L] [Algebra F L] [Algebra F Ω] [Algebra L Λ]
    [Algebra k Ω] [Algebra E Λ] [Algebra K Ω] [Algebra K Λ]
    [IsScalarTower k F Ω] [IsScalarTower E L Λ] [IsScalarTower k K Ω] [IsScalarTower E K Λ]
    [IsSepClosed K] [IsSepClosed Ω] [IsSepClosed Λ]
    [IsSepClosure k K] [IsSepClosure E K] [IsSepClosure F Ω] [IsSepClosure L Λ]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of E)) (v : Y ⟶ X)
    (j : Spec (.of F) ⟶ X) (i : Spec (.of L) ⟶ Y) (a : Ω ≃+* Λ)
    (hF : ∀ z : F, a (algebraMap F Ω z) = algebraMap L Λ (algebraMap F L z))
    (hK : ∀ z : K, a (algebraMap K Ω z) = algebraMap K Λ z) :
    let x := ξ F Ω ≫ j
    let y := ξ L Λ ≫ i
    ∀ (hx : x ≫ p = ξ k Ω) (hy : y ≫ q = ξ E Λ)
      (_hAlignX : fieldFiberExtensionIso k K Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
        ((nonempty_fiber_iso (x ≫ p) (ξ k K)).some).symm)
      (_hAlignY : fieldFiberExtensionIso E K Λ ≪≫ (eqToIso (congrArg fiber hy)).symm =
        ((nonempty_fiber_iso (y ≫ q) (ξ E K)).some).symm)
      (hPoint : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x = y ≫ v),
    let t := eqToIso (congrArg fiber hPoint.symm) ≪≫
      (fiberSourceIso x (Scheme.Spec.mapIso a.toCommRingCatIso.op)).symm
    Function.Surjective (fieldSourceAbsoluteGaloisHom L Λ i) →
    ∀ z : π₁ᵉᵗ(y),
      arithmeticFundamentalGroupHom k K p x (t.conjAut (fundamentalGroupHom v y z)) =
        (arithmeticFundamentalGroupHom E K q y z).restrictScalars k := by
  intro x y hx hy hAlignX hAlignY hPoint t hSurj z
  obtain ⟨σ, rfl⟩ := hSurj z
  let τ : Gal(Ω/F) :=
    AlgEquiv.ofCommutes (e := a.trans (σ.toRingEquiv.trans a.symm)) (fun r => by
      change a.symm (σ (a (algebraMap F Ω r))) = algebraMap F Ω r
      apply a.injective
      rw [a.apply_symm_apply, hF, σ.commutes])
  have hτσ (w : Ω) : a (τ w) = σ (a w) := a.apply_symm_apply _
  have hTransport := fieldSourceAbsoluteGaloisHom_semilinear_naturality
    L F Λ Ω v i j a hPoint σ τ hτσ
  change arithmeticFundamentalGroupHom k K p x
      (t.conjAut (fundamentalGroupHom v y (fieldSourceAbsoluteGaloisHom L Λ i σ))) = _
  rw [show t.conjAut (fundamentalGroupHom v y (fieldSourceAbsoluteGaloisHom L Λ i σ)) =
    fieldSourceAbsoluteGaloisHom F Ω j τ from hTransport]
  rw [fieldSource_arithmetic_restriction_label_of_alignedComparison k F K Ω p j hx hAlignX,
    fieldSource_arithmetic_restriction_label_of_alignedComparison E L K Λ q i hy hAlignY]
  ext c
  apply (algebraMap K Λ).injective
  change algebraMap K Λ (((τ.restrictScalars k).restrictNormal K) c) =
    algebraMap K Λ (((σ.restrictScalars E).restrictNormal K) c)
  calc
    _ = a (algebraMap K Ω (((τ.restrictScalars k).restrictNormal K) c)) := (hK _).symm
    _ = a (τ (algebraMap K Ω c)) :=
      congrArg a ((τ.restrictScalars k).restrictNormal_commutes K c)
    _ = σ (a (algebraMap K Ω c)) := hτσ _
    _ = σ (algebraMap K Λ c) := congrArg σ (hK c)
    _ = _ := ((σ.restrictScalars E).restrictNormal_commutes K c).symm

end AnabelianGeometry.ArithmeticIsomorphisms
