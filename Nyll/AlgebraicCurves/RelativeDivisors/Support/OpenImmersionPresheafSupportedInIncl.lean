/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn

/-! # The open subfunctor of divisors with prescribed support -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Identify the inverse image of a subfunctor with the image of an open subscheme. -/
private theorem open_of_preimage_range {F : Scheme.{u}ᵒᵖ ⥤ Type u} (G : Subfunctor F)
    (charts : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ F),
      ∃ V : T.Opens, G.preimage g = Subfunctor.range (yoneda.map V.ι)) :
    IsOpenImmersion.presheaf G.ι := by
  apply MorphismProperty.relative.of_exists
  intro T g
  obtain ⟨V, eq⟩ := charts T g
  let m := yoneda.map V.ι
  have inside : Subfunctor.range (m ≫ g) ≤ G := by
    intro A z hz
    obtain ⟨x, rfl⟩ := hz
    change m.app A x ∈ (G.preimage g).obj A
    rw [eq]
    exact ⟨x, rfl⟩
  refine ⟨V, Subfunctor.lift _ inside, V.ι, ?_, inferInstance⟩
  apply IsPullback.of_forall_isPullback_app
  intro A
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, fun x y h => (cancel_mono V.ι).mp h.2, ?_⟩
  intro z b h
  change z.val = g.app A b at h
  have hb : b ∈ (G.preimage g).obj A := by
    change g.app A b ∈ G.obj A
    rw [← h]
    exact z.property
  rw [eq] at hb
  obtain ⟨x, hx⟩ := hb
  exact ⟨x, Subtype.ext ((congrArg (g.app A) hx).trans h.symm), hx⟩

theorem isOpenImmersion_presheaf_supportedIn_incl {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ)
    (U : 𝒞.Opens) : IsOpenImmersion.presheaf (supportedIn f r U).ι := by
  apply open_of_preimage_range
  intro T g
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective g
  let V := x.2.supportedInLocus U
  refine ⟨V, ?_⟩
  ext A φ
  change (yonedaEquiv.symm x).app A φ ∈ (supportedIn f r U).obj A ↔
    ∃ ψ : A.unop ⟶ V.toScheme, ψ ≫ V.ι = φ
  rw [mem_supportedIn_iff]
  refine (supportedIn_pullbackAlong_iff x.snd U φ rfl).trans ?_
  erw [← Scheme.Opens.range_ι V]
  constructor
  · intro range
    exact ⟨IsOpenImmersion.lift V.ι φ range, IsOpenImmersion.lift_fac V.ι φ range⟩
  · rintro ⟨ψ, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨ψ x, rfl⟩

end AlgebraicGeometry.RelEffCartierDiv
