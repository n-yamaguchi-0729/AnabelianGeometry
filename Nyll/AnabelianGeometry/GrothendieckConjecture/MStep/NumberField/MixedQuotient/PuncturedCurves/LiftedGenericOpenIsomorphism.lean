/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GeometricGaloisDescent
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-! # The literal scalar extension of a lifted generic open isomorphism -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

section OneCurve

variable (k F K : Type) [Field k] [Field F] [Field K]
  [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
  {X XF : Scheme}
  (f : X ⟶ Spec (.of k)) (gF : XF ⟶ Spec (.of F))
  (J : pullback (Spec.algebraMap k F) f ≅ XF)
  (hJ : J.hom ≫ gF = pullback.fst (Spec.algebraMap k F) f)

local notation "a" => Spec.algebraMap k K
local notation "b" => Spec.algebraMap k F
local notation "d" => Spec.algebraMap F K
local notation "JK" => scalarExtensionModelIso k F K f gF J hJ

/-- Compare the native projection with the selected original projection
using the two defining maps of their actual pullback squares. -/
theorem comp_scalarExtensionModelIso_eq_of_projections
    {W : Scheme} (P : W ⟶ pullback d gF) (P₀ : W ⟶ pullback a f)
    (hP₁ : P ≫ pullback.fst d gF = P₀ ≫ pullback.fst a f)
    (hP₂ : P ≫ pullback.snd d gF ≫ J.inv ≫ pullback.snd b f =
      P₀ ≫ pullback.snd a f) :
    P₀ ≫ (JK).hom = P := by
  have hF : P ≫ pullback.snd d gF ≫ J.inv = P₀ ≫ constantCoverRestriction k F K f := by
    apply pullback.hom_ext
    · simp only [constantCoverRestriction, Category.assoc, pullback.lift_fst]
      have hinv : J.inv ≫ pullback.fst b f = gF := by
        rw [← hJ, Iso.inv_hom_id_assoc]
      rw [hinv, ← pullback.condition, ← Category.assoc, hP₁, Category.assoc]
    · simp only [constantCoverRestriction, Category.assoc, pullback.lift_snd]
      exact hP₂
  apply pullback.hom_ext
  · rw [Category.assoc, scalarExtensionModelIso_hom_comp_base, hP₁]
  · rw [Category.assoc, scalarExtensionModelIso_hom_comp_model, ← Category.assoc,
      ← hF, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end OneCurve

section TwoCurves

variable (k F K : Type) [Field k] [Field F] [Field K]
  [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
  {X Y XF YF : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  (fF : XF ⟶ Spec (.of F)) (gF : YF ⟶ Spec (.of F))

local notation "fromK" => Spec.algebraMap k K
local notation "fromF" => Spec.algebraMap k F
local notation "toF" => Spec.algebraMap F K

variable (J₁ : pullback (Spec.algebraMap k F) f ≅ XF)
  (J₂ : pullback (Spec.algebraMap k F) g ≅ YF)
  (hJ₁ : J₁.hom ≫ fF = pullback.fst (Spec.algebraMap k F) f)
  (hJ₂ : J₂.hom ≫ gF = pullback.fst (Spec.algebraMap k F) g)
  (I : XF ≅ YF) (hI : I.hom ≫ gF = fF)

include hJ₁ hJ₂ hI in
/-- The lifted isomorphism, expressed on the literal finite scalar changes,
preserves the same finite coefficient field. -/
theorem literalLiftedGenericIso_hom_base :
    (J₁ ≪≫ I ≪≫ J₂.symm).hom ≫ pullback.fst fromF g = pullback.fst fromF f := by
  have hJ₂' : J₂.inv ≫ pullback.fst fromF g = gF := by
    rw [← hJ₂, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hJ₂', hI, hJ₁]

/-- Scalar extension of the literal finite lift gives the same map as base
changing the native generic isomorphism along the selected embedding. -/
theorem literalLiftedGenericIso_scalarExtension_square :
    let IF := J₁ ≪≫ I ≪≫ J₂.symm
    let hIF := literalLiftedGenericIso_hom_base k F f g fF gF J₁ J₂ hJ₁ hJ₂ I hI
    let IK := constantCoverIsoScalarExtension k F K f g IF hIF
    let W₁ := scalarExtensionModelIso k F K f fF J₁ hJ₁
    let W₂ := scalarExtensionModelIso k F K g gF J₂ hJ₂
    let B := coefficientBaseChangeSchemeIso toF fF gF I hI
    W₁.hom ≫ B.hom = IK.hom ≫ W₂.hom := by
  intro IF hIF IK W₁ W₂ B
  apply pullback.hom_ext
  · have h₁ := scalarExtensionModelIso_hom_comp_base k F K f fF J₁ hJ₁
    have h₂ := scalarExtensionModelIso_hom_comp_base k F K g gF J₂ hJ₂
    have h₃ := constantCoverIsoScalarExtension_hom_base k F K f g IF hIF
    rw [Category.assoc, Category.assoc, coefficientBaseChangeSchemeIso_fst, h₁, h₂, h₃]
  · have h₁ := scalarExtensionModelIso_hom_comp_model k F K f fF J₁ hJ₁
    have h₂ := scalarExtensionModelIso_hom_comp_model k F K g gF J₂ hJ₂
    have h₃ := constantCoverIsoScalarExtension_hom_restriction k F K f g IF hIF
    calc
      (W₁.hom ≫ B.hom) ≫ pullback.snd toF gF =
          (constantCoverRestriction k F K f ≫ J₁.hom) ≫ I.hom := by
        rw [Category.assoc, coefficientBaseChangeSchemeIso_snd, ← Category.assoc, h₁]
      _ = (constantCoverRestriction k F K f ≫ IF.hom) ≫ J₂.hom := by
        simp only [IF, Iso.trans_hom, Iso.symm_hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      _ = (IK.hom ≫ W₂.hom) ≫ pullback.snd toF gF := by
        rw [Category.assoc IK.hom W₂.hom, h₂, ← Category.assoc IK.hom, h₃]

/-- The actual local generic lift commutes with the projections to the
original geometric curves via the scalar extension of the same finite lift. -/
theorem literalLiftedGenericIso_originalProjectionSquare
    {W₁ W₂ : Scheme} (Iη : W₁ ≅ W₂)
    (P : W₁ ⟶ pullback toF fF) (Q : W₂ ⟶ pullback toF gF)
    (P₀ : W₁ ⟶ pullback fromK f) (Q₀ : W₂ ⟶ pullback fromK g)
    (hP₁ : P ≫ pullback.fst toF fF = P₀ ≫ pullback.fst fromK f)
    (hP₂ : P ≫ pullback.snd toF fF ≫ J₁.inv ≫ pullback.snd fromF f =
      P₀ ≫ pullback.snd fromK f)
    (hQ₁ : Q ≫ pullback.fst toF gF = Q₀ ≫ pullback.fst fromK g)
    (hQ₂ : Q ≫ pullback.snd toF gF ≫ J₂.inv ≫ pullback.snd fromF g =
      Q₀ ≫ pullback.snd fromK g)
    (hη : P ≫ (coefficientBaseChangeSchemeIso toF fF gF I hI).hom = Iη.hom ≫ Q) :
    let IF := J₁ ≪≫ I ≪≫ J₂.symm
    let hIF := literalLiftedGenericIso_hom_base k F f g fF gF J₁ J₂ hJ₁ hJ₂ I hI
    let IK := constantCoverIsoScalarExtension k F K f g IF hIF
    P₀ ≫ IK.hom = Iη.hom ≫ Q₀ := by
  intro IF hIF IK
  let T₁ := scalarExtensionModelIso k F K f fF J₁ hJ₁
  let T₂ := scalarExtensionModelIso k F K g gF J₂ hJ₂
  let B := coefficientBaseChangeSchemeIso toF fF gF I hI
  have hP : P₀ ≫ T₁.hom = P :=
    comp_scalarExtensionModelIso_eq_of_projections k F K f fF J₁ hJ₁ P P₀ hP₁ hP₂
  have hQ : Q₀ ≫ T₂.hom = Q :=
    comp_scalarExtensionModelIso_eq_of_projections k F K g gF J₂ hJ₂ Q Q₀ hQ₁ hQ₂
  have hIK : T₁.hom ≫ B.hom = IK.hom ≫ T₂.hom :=
    literalLiftedGenericIso_scalarExtension_square k F K f g fF gF J₁ J₂ hJ₁ hJ₂ I hI
  apply (cancel_mono T₂.hom).mp
  rw [Category.assoc, ← hIK, ← Category.assoc, hP, hη, Category.assoc, hQ]

end TwoCurves

end AnabelianGeometry.ArithmeticIsomorphisms
