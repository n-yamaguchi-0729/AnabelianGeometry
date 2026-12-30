/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Kummer.CurveCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Kummer.RootFromNormalizationKummerUniqueLift
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Mathlib.AlgebraicGeometry.Normalization

/-!
# Actual affine root coordinates on the normalized Kummer cover

Every point of the original curve has an affine neighborhood on which the
actual normalized cover represents roots of a unit. Its distinguished section
is compared with the literal root of the original generic Kummer algebra.
This retained comparison is necessary to identify the previously constructed
root-scaling automorphisms on geometric fibers.

The scaled section is the extension of the generic root. Its pullback
along the normalization map records its exact value in the root algebra.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace AlgebraicCurve.CurveModel

/-- A local unit Kummer equation on any normal integral scheme has an actual
root coordinate on its normalization, with the root-lifting universal property. -/
theorem exists_affine_root_coordinate
    {R : Type u} [CommRing R] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of R)) (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : R)) (g h : X.functionField) (hg : g ≠ 0) (hh : h ≠ 0)
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V]
    (hdiv : ∀ x ∈ V, g / h ^ (n : ℕ) ∈
        (algebraMap (X.presheaf.stalk x) X.functionField).range ∧
      h ^ (n : ℕ) / g ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    let f := AlgebraicGeometry.Kummer.genericMap (X := X) (n : ℕ) g
    ∃ (v : Γ(X, V)), IsUnit v ∧ ∃ T : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ V),
      T ^ (n : ℕ) = f.fromNormalization.app V v ∧
      AlgebraicGeometry.Kummer.HasGenericValue (n : ℕ) g V T
        (AlgebraicGeometry.Kummer.scaled (n : ℕ) g h) ∧
      ∀ (Z : Scheme.{u}) (z : Z ⟶ X), z ⁻¹ᵁ V = ⊤ →
        ∀ τ : Γ(Z, ⊤), Z.presheaf.map (homOfLE le_top).op τ ^ (n : ℕ) = z.app V v →
          ∃! s : Z ⟶ f.normalization, s ≫ f.fromNormalization = z ∧
            s.app (f.fromNormalization ⁻¹ᵁ V) T = Z.presheaf.map (homOfLE le_top).op τ := by
  intro f
  obtain ⟨v, hv, hvunit⟩ := Scheme.exists_unit_section_algebraMap_germ_eq V
    (g / h ^ (n : ℕ)) (div_ne_zero hg (pow_ne_zero _ hh))
    (fun x hx => (hdiv x hx).1) (fun x hx => by rw [inv_div]; exact (hdiv x hx).2)
  obtain ⟨T, hT, hTpow⟩ := AlgebraicGeometry.Kummer.exists_scaled_section
    (X := X) (k := (n : ℕ)) (g := g) (h := h) (U := V) (u := v) n.ne_zero hv
  have hnv : IsUnit ((n : ℕ) : Γ(X, V)) := by
    have hmap := hn.map (((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ V le_top).hom)
    simpa only [map_natCast] using hmap
  have lift := existsUnique_lift_fromNormalization_kummer_of_isAffineOpen (X := X) hnorm
    (n : ℕ) g V hV inferInstance hnv v hvunit h hh hv T hT
  exact ⟨v, hvunit, T, hTpow, hT, lift⟩

private theorem exists_affine_root_chart_of_cover
    {R : Type u} [CommRing R] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of R)) (hnorm : ∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y))
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : R)) (g : X.functionField) (hg : g ≠ 0) (x : X)
    (hCover : ∃ (r : ℕ) (U : Fin r → X.Opens) (h : Fin r → X.functionField),
      (⨆ a, U a) = ⊤ ∧ (∀ a, h a ≠ 0) ∧ ∀ a (y : X), y ∈ U a →
        g / h a ^ (n : ℕ) ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ∧
        h a ^ (n : ℕ) / g ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range)
    (f : Spec (.of (AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C g :
      Polynomial X.functionField))) ⟶ X)
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap X.functionField _)) ≫
      X.fromSpecStalk (genericPoint X)) :
    let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C g : Polynomial X.functionField)
    let N := f.normalization
    let π := f.fromNormalization
    ∃ (V : X.Opens) (_hV : IsAffineOpen V), x ∈ V ∧
      ∃ (h : X.functionField) (_hh : h ≠ 0) (v : Γ(X, V)), IsUnit v ∧
        ∃ T : Γ(N, π ⁻¹ᵁ V),
          T ^ (n : ℕ) = π.app V v ∧
          f.toNormalization.app (π ⁻¹ᵁ V) T =
            (Spec (.of A)).presheaf.map (homOfLE le_top).op
              ((Scheme.ΓSpecIso (.of A)).inv
                (algebraMap X.functionField A h⁻¹ * AdjoinRoot.root _)) ∧
          ∀ (Z : Scheme.{u}) (z : Z ⟶ X), z ⁻¹ᵁ V = ⊤ →
            ∀ τ : Γ(Z, ⊤), Z.presheaf.map (homOfLE le_top).op τ ^ (n : ℕ) = z.app V v →
              ∃! s : Z ⟶ N, s ≫ π = z ∧
                s.app (π ⁻¹ᵁ V) T = Z.presheaf.map (homOfLE le_top).op τ := by
  subst f
  intro A N π
  obtain ⟨r, U, h, hU, hh, hdiv⟩ := hCover
  have hx : x ∈ (⨆ i, U i) := hU.symm ▸ Set.mem_univ x
  have haex : ∃ a, x ∈ U a := Opens.mem_iSup.mp hx
  let a : Fin r := Classical.choose haex
  have hxa : x ∈ U a := Classical.choose_spec haex
  have hVex : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U a := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxa (U a).isOpen
    exact ⟨V, hV, hxV, hVU⟩
  let V : X.Opens := Classical.choose hVex
  have hV : IsAffineOpen V := (Classical.choose_spec hVex).1
  have hxV : x ∈ V := (Classical.choose_spec hVex).2.1
  have hVU : V ≤ U a := (Classical.choose_spec hVex).2.2
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨V, hV, hxV, h a, hh a, ?_⟩
  exact exists_affine_root_coordinate c hnorm n hn g (h a) hg (hh a) V hV
    (fun y hy => hdiv a y (hVU hy))

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) (n : ℕ+) (u : Pic0.kummerUnits K F n)

/-- Around each actual point, the normalized Kummer cover represents roots of
an actual unit, and its distinguished section is the original generic root
divided by the explicitly supplied local rational factor. -/
theorem exists_kummer_root_chart (hn : IsUnit ((n : ℕ) : K)) (x : M.C) :
    let f := M.kummerGenericMap n u
    let N := f.normalization
    let π := f.fromNormalization
    let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) -
      Polynomial.C (M.ffEquiv (u.val : F)) : Polynomial M.C.functionField)
    ∃ (V : M.C.Opens) (_hV : IsAffineOpen V), x ∈ V ∧
      ∃ (h : M.C.functionField) (_hh : h ≠ 0) (v : Γ(M.C, V)), IsUnit v ∧
        ∃ T : Γ(N, π ⁻¹ᵁ V),
          T ^ (n : ℕ) = π.app V v ∧
          f.toNormalization.app (π ⁻¹ᵁ V) T =
            (Spec (.of A)).presheaf.map (homOfLE le_top).op
              ((Scheme.ΓSpecIso (.of A)).inv
                (algebraMap M.C.functionField A h⁻¹ * AdjoinRoot.root _)) ∧
          ∀ (Z : Scheme.{u}) (z : Z ⟶ M.C), z ⁻¹ᵁ V = ⊤ →
            ∀ τ : Γ(Z, ⊤), Z.presheaf.map (homOfLE le_top).op τ ^ (n : ℕ) = z.app V v →
              ∃! s : Z ⟶ N, s ≫ π = z ∧
                s.app (π ⁻¹ᵁ V) T = Z.presheaf.map (homOfLE le_top).op τ := by
  intro f N π A
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have hnorm : ∀ y : M.C, IsIntegrallyClosed (M.C.presheaf.stalk y) :=
    fun y => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase y).2
  let g : M.C.functionField := M.ffEquiv (u.val : F)
  have hg : g ≠ 0 := (map_ne_zero M.ffEquiv).mpr (Units.ne_zero u.val)
  exact exists_affine_root_chart_of_cover M.toBase hnorm n hn g hg x
    (exists_kummer_unit_cover (K := K) (F := F) M n u) f rfl

end AlgebraicCurve.CurveModel
