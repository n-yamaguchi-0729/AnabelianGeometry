module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GenusZeroFiniteModelRadicalExtension
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply

/-!
# The exact original-point comparisons over the radical field

The field containing all needed roots supplies the aligned generic points
and retained comparisons for the same two canonically enlarged models.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

/-- Both radical-enlarged models carry the aligned input of the specified
original geometric points, over the same finite Galois field as their roots. -/
theorem exists_alignedRadicalGenusZeroRationalModelInputs
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [Algebra k κ]
    [IsGalois k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    (E : FiniteGaloisIntermediateField k κ) (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity κ m]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens) (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty)
    (M : GenusZeroFiniteRationalModel k E c U) (N : GenusZeroFiniteRationalModel k E d V)
    {Λ₁ Λ₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    (x₁ : Spec (.of Λ₁) ⟶ (U : Scheme)) (x₂ : Spec (.of Λ₂) ⟶ (V : Scheme))
    (p : ℕ) [Fact p.Prime] :
    ∃ (L : FiniteGaloisIntermediateField k κ) (hEL : E ≤ L),
      let i := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp hEL)
      let _A : Algebra E L := i.toRingHom.toAlgebra
      let _T : IsScalarTower k E L :=
        IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
      let _Tκ : IsScalarTower E L κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      let _hChar : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
      let _hFG : Field.FG L :=
        FieldTheory.fg_of_finiteDimensional k L (inferInstance : Field.FG k)
      let _hLκ : IsAlgClosure L κ :=
        ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) (L := L) (A := κ)⟩
      let _hSepL : IsSepClosure L κ := inferInstance
      let _hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
        constantField_specMap_isFiniteEtale k L
      let ML := GenusZeroFiniteRationalModel.scalarExtension k E L c U M
      let NL := GenusZeroFiniteRationalModel.scalarExtension k E L d V N
      HasEnoughRootsOfUnity L m ∧
      (∀ z : κ, z ^ m = 1 → z ∈ L.toIntermediateField) ∧
      (∀ x : Projectivization L (L × L),
        x ∈ ML.labels ∨ x ∈ NL.labels → x.rep.2 ≠ 0 → ∃ z : L, z ^ m = x.rep.1 / x.rep.2) ∧
      alignedGenusZeroRationalModelInput k κ L.toIntermediateField c U hU ML x₁ p ∧
      alignedGenusZeroRationalModelInput k κ L.toIntermediateField d V hV NL x₂ p := by
  obtain ⟨L, hEL, hEnough, hμ, hRoots⟩ :=
    exists_finiteGalois_genusZeroFiniteRationalModelRadicalExtension k κ E m c d U V M N
  refine ⟨L, hEL, ?_⟩
  intro i A T Tκ hChar hFG hLκ hSepL hFE ML NL
  exact ⟨hEnough, hμ, hRoots,
    exists_alignedGenusZeroRationalModelInput k κ L.toIntermediateField
      c U hU ML x₁ p (hSepE := hSepL) (hFE := hFE),
    exists_alignedGenusZeroRationalModelInput k κ L.toIntermediateField
      d V hV NL x₂ p (hSepE := hSepL) (hFE := hFE)⟩

end AnabelianGeometry.WeightFiltration
