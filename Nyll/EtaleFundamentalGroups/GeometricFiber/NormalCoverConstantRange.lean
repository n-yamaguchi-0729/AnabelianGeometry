/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective

/-! # Arithmetic constant-field ranges for normal covers -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.FiniteEtale

/-- For a normal cover with geometrically connected source over its
constant field, the original arithmetic image is exactly the scalar
restriction subgroup of that field. -/
theorem arithmeticCoverProjection_range_of_normal
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (c : Y ⟶ Spec (.of E))
    [GeometricallyConnected f] [GeometricallyConnected c]
    (j : Y ⟶ X) (hj : j ≫ f = c ≫ Spec.algebraMap k E)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Y)
    (hNormal : (fundamentalGroupHom j x).toMonoidHom.range.Normal) :
    ((arithmeticFundamentalGroupHom k K f (x ≫ j)).toMonoidHom.comp
      (fundamentalGroupHom j x).toMonoidHom).range =
      (AlgEquiv.restrictScalarsHom k : Gal(K/E) →* Gal(K/k)).range := by
  let ρ : Gal(K/E) →* Gal(K/k) := AlgEquiv.restrictScalarsHom k
  let π := (arithmeticFundamentalGroupHom k K f (x ≫ j)).toMonoidHom
  let πE := (arithmeticFundamentalGroupHom E K c x).toMonoidHom
  let u := (fundamentalGroupHom j x).toMonoidHom
  let N := (π.comp u).range
  let : N.Normal := by
    change ((π.comp u).range).Normal
    rw [MonoidHom.range_comp]
    exact Subgroup.Normal.map hNormal π (arithmeticFundamentalGroupHom_surjective k K f (x ≫ j))
  obtain ⟨σ, hσ⟩ := arithmeticFundamentalGroupHom_fieldExtension_conjugate k E K f c j hj x
  have hMaps : ρ.comp πE = (MulAut.conj σ).toMonoidHom.comp (π.comp u) := MonoidHom.ext hσ
  have hRange : (ρ.comp πE).range = ρ.range := by
    apply le_antisymm
    · rintro z ⟨u, rfl⟩
      exact ⟨πE u, rfl⟩
    · rintro z ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := arithmeticFundamentalGroupHom_surjective E K c x a
      exact ⟨b, congrArg ρ hb⟩
  change N = ρ.range
  rw [← hRange, hMaps, MonoidHom.range_comp]
  exact (Subgroup.Normal.map_conj_eq (H := N) σ).symm

end AlgebraicGeometry.FiniteEtale
