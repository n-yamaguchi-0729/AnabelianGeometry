/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafIdealFiltration
public import Nyll.SchemeTheory.Cohomology.Sheaves.BasicOpenLocalization
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! # Quasicoherence of the filtration by ideal powers -/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.OModulePresheaf

universe u

variable {R : Type u} [CommRing R] {V : Scheme.{u}}
  (π : V ⟶ Spec (.of R)) (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)

/-- Inclusion of the subsheaf obtained by multiplication by the ideal power. -/
def idealPowInclusion : Hom (idealPow π I F k) F where
  app U := (idealPowSub π I F k U).subtype
  app_smul _ _ _ := rfl
  naturality _ := rfl

theorem idealPowInclusion_range (U : V.affineOpens) :
    LinearMap.range ((idealPowInclusion π I F k).appSections U.val) =
      I.ideal U ^ k • (⊤ : Submodule Γ(V, U.val) (F.obj U.val)) := by
  ext x
  rw [← mem_idealPowSub_iff_of_affine π I F k U x]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · exact fun hx => ⟨⟨x, hx⟩, rfl⟩

theorem isQuasicoherent_idealPow (hFq : F.IsQuasicoherent) :
    (idealPow π I F k).IsQuasicoherent := by
  apply isQuasicoherent_of_localized_range (idealPowInclusion π I F k)
    (fun _ _ _ h => Subtype.ext h) hFq
  intro U f
  let := chartModule U f F
  have := hFq.localized U f
  let S := Γ(V, U.val)
  let T := Γ(V, V.basicOpen f)
  let ρ := (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom
  let : Algebra S T := ρ.toAlgebra
  have : IsLocalization (.powers f) T := U.property.isLocalization_basicOpen f
  have : IsScalarTower S T (F.obj (V.basicOpen f)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have ideal : (I.ideal U ^ k).localized' T (.powers f) (Algebra.linearMap S T) =
      idealSections I (V.basicOpen f) ^ k := by
    erw [Submodule.localized'_eq_span, idealSections, I.ker_subschemeι_app ⟨_,
      U.property.basicOpen f⟩,
      ← I.map_ideal_basicOpen U f, ← Ideal.map_pow]
    rfl
  change ∀ x, (idealPowInclusion π I F k).app (V.basicOpen f) x ∈
    (LinearMap.range ((idealPowInclusion π I F k).appSections U.val)).localized₀
      (.powers f) (chartRes U f F)
  intro x
  rw [idealPowInclusion_range, ← Submodule.restrictScalars_localized' T,
    Submodule.localized'_smul, Submodule.localized'_top, ideal]
  exact x.property

theorem isQuasicoherent_idealPowQuot (hFq : F.IsQuasicoherent) :
    (idealPowQuot π I F k).IsQuasicoherent := by
  let E := idealPowSES π I F k
  exact isQuasicoherent_of_affine_exact E.inc E.proj E.surjective E.exact
    (isQuasicoherent_idealPow π I F (k + 1) hFq) (isQuasicoherent_idealPow π I F k hFq)

end AlgebraicGeometry.OModulePresheaf
