module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.CanonicalFiniteModelScalarExtension
public import Nyll.AnabelianGeometry.WeightFiltration.FiniteRationalConfigurationRadicals

/-!
# Actual finite rational models over a field containing the cusp roots

The enlarged coefficient field retains both original compactifications
and their open charts, and supplies roots for their actual new labels.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

/-- Both finite rational models at the same Galois extension supplying their
cyclic coordinate roots, with labels given by the actual coefficient maps. -/
theorem exists_finiteGalois_genusZeroFiniteRationalModelRadicalExtension
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsGalois k κ] [IsAlgClosed κ]
    (E : FiniteGaloisIntermediateField k κ) (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity κ m]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens)
    (M : GenusZeroFiniteRationalModel k E c U) (N : GenusZeroFiniteRationalModel k E d V) :
    ∃ (L : FiniteGaloisIntermediateField k κ) (hEL : E ≤ L),
      let i := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp hEL)
      let _A : Algebra E L := i.toRingHom.toAlgebra
      let _T : IsScalarTower k E L :=
        IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
      let ML := GenusZeroFiniteRationalModel.scalarExtension k E L c U M
      let NL := GenusZeroFiniteRationalModel.scalarExtension k E L d V N
      HasEnoughRootsOfUnity L m ∧
      (∀ z : κ, z ^ m = 1 → z ∈ L.toIntermediateField) ∧
      ∀ x : Projectivization L (L × L),
        x ∈ ML.labels ∨ x ∈ NL.labels → x.rep.2 ≠ 0 →
        ∃ z : L, z ^ m = x.rep.1 / x.rep.2 := by
  obtain ⟨L, hEL, hEnough, hμ, hRoots⟩ :=
    exists_finiteGalois_configurationRadicals k κ E M.labels N.labels m
  exact ⟨L, hEL, hEnough, hμ, hRoots⟩

end AnabelianGeometry.WeightFiltration
