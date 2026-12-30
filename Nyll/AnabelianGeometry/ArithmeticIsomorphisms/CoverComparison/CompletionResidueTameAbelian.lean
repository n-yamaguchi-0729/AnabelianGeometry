/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CompletionResidueOpenPair
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.TameAbelianOpenPairIso
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Tame abelian groups on the actual residue fibres across completion -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open IsLocalRing NeronModelInfra ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

/-- The actual residue-field comparison identifies the native tame
abelianizations on the two geometric closed fibres, with the pointed map on
all original étale representatives. -/
theorem exists_geometricResidueTameAbelianIso_of_completionResidueSquare
    {R O k : Type} [CommRing R] [CommRing O] [IsLocalRing O] [Field k] [IsAlgClosed k]
    (i : R →+* O) (φ : R →+* k) (e : ResidueField O ≃+* k)
    (h : e.toRingHom.comp ((residue O).comp i) = φ)
    {X U : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] (j : U ⟶ X) [IsOpenImmersion j] :
    let a := Spec.map (CommRingCat.ofHom i)
    let s₀ := Spec.map (CommRingCat.ofHom φ)
    let s := Spec.map (CommRingCat.ofHom (residue O))
    let β := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    let g := j ≫ f
    let f' := pullback.snd f a
    let g' := pullback.snd g a
    let jR : SchemeHomOver g f := ⟨j, rfl⟩
    let jO := fibreRestrictAlong a f g jR
    let j₀ := fibreRestrictAlong s₀ f g jR
    let j₁ := fibreRestrictAlong s f' g' jO
    let c₀ := pullback.snd f s₀
    let c₁ := pullback.snd f' s
    let _ : GeometricallyIntegral f' := inferInstanceAs (GeometricallyIntegral (pullback.snd f a))
    let _ : IsIntegral (pullback f s₀ : Scheme) := GeometricallyIntegral.geometrically_isIntegral
      (f := f) s₀ (pullback.fst f s₀) c₀ (IsPullback.of_hasPullback f s₀)
    let _ : IsIntegral (pullback f' s : Scheme) := GeometricallyIntegral.geometrically_isIntegral
      (f := f') s (pullback.fst f' s) c₁ (IsPullback.of_hasPullback f' s)
    let _ : SmoothOfRelativeDimension 1 f' :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f a))
    let _ : SmoothOfRelativeDimension 1 c₀ :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f s₀))
    let _ : SmoothOfRelativeDimension 1 c₁ :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f' s))
    ∃ (I : pullback g' s ≅ pullback g s₀) (J : pullback f' s ≅ pullback f s₀)
      (h₀ : IsOpenImmersion j₀.val) (h₁ : IsOpenImmersion j₁.val),
      I.hom ≫ j₀.val = j₁.val ≫ J.hom ∧
      J.hom ≫ pullback.fst f s₀ = pullback.fst f' s ≫ pullback.fst f a ∧
      J.hom ≫ pullback.snd f s₀ = pullback.snd f' s ≫ β ∧
      let _ : IsOpenImmersion j₀.val := h₀
      let _ : IsOpenImmersion j₁.val := h₁
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ pullback g' s),
      let y := x ≫ I.hom
      let _ : Nonempty (pullback g' s : Scheme) := ⟨x (closedPoint Ω)⟩
      let _ : Nonempty (pullback g s₀ : Scheme) := ⟨y (closedPoint Ω)⟩
      let _ : IsIntegral (pullback g' s : Scheme) := isIntegral_of_isOpenImmersion j₁.val
      let _ : IsIntegral (pullback g s₀ : Scheme) := isIntegral_of_isOpenImmersion j₀.val
      ∃ A : TopologicalAbelianization (π₁ᵗ(c₁, j₁.val, x)) ≃ₜ*
        TopologicalAbelianization (π₁ᵗ(c₀, j₀.val, y)),
        ∀ v, A (TopologicalAbelianization.mk _ (tameProjection c₁ j₁.val x v)) =
          TopologicalAbelianization.mk _
            (tameProjection c₀ j₀.val y (fundamentalGroupHom I.hom x v)) := by
  intro a s₀ s β g f' g' jR jO j₀ j₁ c₀ c₁ hGI hInt₀ hInt₁ hS hS₀ hS₁
  obtain ⟨I, J, h₀, h₁, hIJ, hJ₁, hJ₂⟩ :=
    exists_geometricResiduePairIso_of_completionResidueSquare i φ e h f j
  refine ⟨I, J, h₀, h₁, hIJ, hJ₁, hJ₂, ?_⟩
  intro hOpen₀ hOpen₁ Ω hF hSep x y hNonempty₁ hNonempty₀ hU₁ hU₀
  let : IsAlgClosed (ResidueField O) := IsAlgClosed.of_ringEquiv k (ResidueField O) e.symm
  let : IsProper f' := inferInstanceAs (IsProper (pullback.snd f a))
  let proper₀ : IsProper c₀ := inferInstanceAs (IsProper (pullback.snd f s₀))
  let proper₁ : IsProper c₁ := inferInstanceAs (IsProper (pullback.snd f' s))
  let : LocallyOfFiniteType c₀ := proper₀.toLocallyOfFiniteType
  let : LocallyOfFiniteType c₁ := proper₁.toLocallyOfFiniteType
  let : IsLocallyNoetherian (pullback f s₀ : Scheme) := LocallyOfFiniteType.isLocallyNoetherian c₀
  let : IsLocallyNoetherian (pullback f' s : Scheme) := LocallyOfFiniteType.isLocallyNoetherian c₁
  exact exists_tameAbelianizationEquiv_of_smoothProperOpenPairIso
    c₁ c₀ j₁.val j₀.val I J hIJ x y rfl e

end EtaleFundamentalGroups.Tame
