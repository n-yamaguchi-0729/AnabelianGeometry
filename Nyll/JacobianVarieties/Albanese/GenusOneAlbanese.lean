/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Albanese.GenusOneAbelJacobiIsomorphism
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Cohomology.FiniteH0H1StructureSheafAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelIsoFunctionFieldGermEq
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawCompMulEqMulComp

/-!
# The Albanese variety of a genus-one curve

The actual structure-sheaf cohomology comparison constructs a genus-one curve
model. Its actual Abel--Jacobi isomorphism supplies a proper smooth connected
commutative group. Inverting this same isomorphism constructs every pointed
Albanese factorization; the proved rigidity theorem gives its group law.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open GoodReductionJacobian AlgebraicGeometry.RelPicard

namespace JacobianVarieties.Albanese

/-- A pointed smooth proper integral genus-one curve, with genus measured by
actual coherent cohomology, has an actual Albanese isomorphism, and every pointed
morphism to an abelian variety factors uniquely as a homomorphism. -/
theorem exists_albanese_isIso_of_finrank_H1_eq_one
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] (c : X ⟶ Spec (.of K))
    [IsProper c] [SmoothOfRelativeDimension 1 c] (V : X.TwoAffineOpenCover)
    (hg : Module.finrank K (V.structureSheafSections c).H1 = 1)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) c) :
    ∃ (A : Scheme) (f : A ⟶ Spec (.of K)) (G : RelativeGroupLaw K f),
      G.IsCommutative ∧ ∃ aj : SchemeHomOver c f,
      Smooth f ∧ IsProper f ∧ GeometricallyConnected f ∧ IsIso aj.val ∧
      ε.val ≫ aj.val = (G.one (𝟙 (Spec (.of K)))).val ∧
      ∀ (B : Scheme) (b : B ⟶ Spec (.of K)) (H : RelativeGroupLaw K b),
        AbelianSchemePropertyBundle K b →
        ∀ (q : SchemeHomOver c b),
          NeronModelInfra.schemeHomOverComp ε q = H.one (𝟙 (Spec (.of K))) →
          ∃! φ : SchemeHomOver f b,
            aj.val ≫ φ.val = q.val ∧
            ∀ {T : Scheme} (t : T ⟶ Spec (.of K)) (x y : SchemeHomOver t f),
              NeronModelInfra.schemeHomOverComp (G.mul t x y) φ =
                H.mul t (NeronModelInfra.schemeHomOverComp x φ)
                  (NeronModelInfra.schemeHomOverComp y φ) := by
  let fieldAlgebra : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
  have comparison : Module.finrank K (V.structureSheafSections c).H1 =
      genusFF K X.functionField := (finite_H0_H1_structureSheaf_of_isAlgClosed V c).2.2.2
  have genusOne : genusFF K X.functionField = 1 := comparison.symm.trans hg
  obtain ⟨fieldCurve, fieldFiniteType, M, i, hi, _⟩ :=
    SmoothProperCurve.exists_curveModel_iso_germToFunctionField_eq_of_isAlgClosed K X c
  let s : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase :=
    ⟨ε.val ≫ i.inv, by rw [Category.assoc, ← hi, i.inv_hom_id_assoc]; exact ε.property⟩
  obtain ⟨D, hD, a, hsm, hpr, hgc, ha, hiso⟩ :=
    M.exists_abelJacobi_isIso_of_genus_one genusOne s
  let hG : RepresentsRelSubPic M.toBase s
      (algEquivZeroGroupCut M.toBase s).toSubPicCondition D := hD
  let G : RelativeGroupLaw K D.toBase := hG.relativeGroupLaw
  have hc : G.IsCommutative := hG.relativeGroupLaw_isCommutative
  have : Smooth D.toBase := hsm
  have : IsProper D.toBase := hpr
  have : GeometricallyConnected D.toBase := hgc
  have : IsIso a.val := hiso
  have : ConnectedSpace D.P := GeometricallyConnected.connectedSpace D.toBase D.toBase.isOpenMap
  let aj : SchemeHomOver c D.toBase :=
    ⟨i.inv ≫ a.val, by rw [Category.assoc, a.property, ← hi, i.inv_hom_id_assoc]⟩
  have hajiso : IsIso aj.val := inferInstanceAs (IsIso (i.inv ≫ a.val))
  have hajε : ε.val ≫ aj.val = (G.one (𝟙 (Spec (.of K)))).val := by
    change ε.val ≫ (i.inv ≫ a.val) = _
    rw [← Category.assoc]
    exact ha.trans hG.relativeGroupLaw_one.symm
  refine ⟨D.P, D.toBase, G, hc, aj, hsm, hpr, hgc, hajiso, hajε, ?_⟩
  intro B b H hB q hq
  let φ : SchemeHomOver D.toBase b :=
    ⟨inv aj.val ≫ q.val, by
      rw [Category.assoc, q.property]
      exact (congrArg (fun r : X ⟶ Spec (.of K) => inv aj.val ≫ r) aj.property.symm).trans
        (IsIso.inv_hom_id_assoc aj.val D.toBase)⟩
  have hφ : NeronModelInfra.schemeHomOverComp (G.one (𝟙 (Spec (.of K)))) φ =
      H.one (𝟙 (Spec (.of K))) := by
    apply Subtype.ext
    change (G.one (𝟙 (Spec (.of K)))).val ≫ (inv aj.val ≫ q.val) = _
    rw [← hajε, Category.assoc, IsIso.hom_inv_id_assoc]
    exact congrArg Subtype.val hq
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · change aj.val ≫ (inv aj.val ≫ q.val) = q.val
    exact IsIso.hom_inv_id_assoc aj.val q.val
  · exact G.comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle
      K H hB φ hφ
  · intro ψ hψ
    apply Subtype.ext
    apply (cancel_epi aj.val).mp
    exact hψ.1.trans (IsIso.hom_inv_id_assoc aj.val q.val).symm

end JacobianVarieties.Albanese
