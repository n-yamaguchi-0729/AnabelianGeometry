/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveTranscendentalApp
public import Nyll.AlgebraicCurves.Geometry.Curves.IsDomainTensorSections
import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections

/-! # Injectivity of the pole coordinate after extension of scalars -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem injective_tensor_of_transcendental_app
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    {U : C.Opens} (hU : IsAffineOpen U) (f : Γ(C, U))
    (K : Type u) [Field K] [Algebra R K]
    (tr : let s := Scheme.TwoAffineOpenCover.specMap R K
          let _ := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd c s)
            (pullback.fst c s ⁻¹ᵁ U)
          Transcendental K (((pullback.fst c s).app U).hom f)) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Function.Injective
      (Polynomial.aeval ((1 : K) ⊗ₜ[R] f) :
        Polynomial K →ₐ[K] K ⊗[R] Γ(C, U)) := by
  intro A
  let s := Scheme.TwoAffineOpenCover.specMap R K
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd c s) (pullback.fst c s ⁻¹ᵁ U)
  obtain ⟨e, pureTensor⟩ :=
    Scheme.exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen c U hU K
  apply transcendental_iff_injective.mp
  intro alg
  have image := alg.algHom e.toAlgHom
  change IsAlgebraic K (e ((1 : K) ⊗ₜ[R] f)) at image
  rw [pureTensor] at image
  exact tr image

/-- The polynomial algebra embeds without any separate hypothesis on the fibre. -/
theorem injective_pole_coordinate
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (_hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (K : Type u) [Field K] [Algebra R K] :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Function.Injective
      (Polynomial.aeval ((1 : K) ⊗ₜ[R] f) :
        Polynomial K →ₐ[K] K ⊗[R] Γ(C, U)) := by
  intro A
  have outside (x : C) (hx : x ∈ Set.range ε.val.base) : x ∈ V := by
    have mem : x ∈ U ⊔ V := by rw [hUV]; trivial
    exact Or.resolve_left mem (fun h => (hUε x).mp h hx)
  have tr := (transcendental_app_of_twoChart_of_section_mem R c ε U V hUV hUε
    outside f g hf hg hfg).1 K
  exact injective_tensor_of_transcendental_app c hU f K tr

theorem injective_aeval_tensor_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (K : Type u) [Field K] [Algebra R K]
    (_hne : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      Nontrivial (K ⊗[R] Γ(C, U))) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Function.Injective
      (Polynomial.aeval ((1 : K) ⊗ₜ[R] f) :
        Polynomial K →ₐ[K] K ⊗[R] Γ(C, U)) :=
  injective_pole_coordinate R c ε U V hU hV hUV hUε f g hf hg hfg K

end AlgebraicGeometry.SmoothProperCurve
