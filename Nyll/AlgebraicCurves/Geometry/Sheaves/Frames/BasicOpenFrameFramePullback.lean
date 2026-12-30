/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Frames.FrameDescent
public import Nyll.SchemeTheory.Modules.Frames.BasicOpenFrame

/-! # Descending frames along the image of a morphism -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.framesOnImage {X Z : Scheme.{u}} {M : X.Modules}
    (line : IsInvertible M) (p : Z ⟶ X) {ι : Type*} (m : ι → Γ(M, ⊤))
    (cover : ∀ z : Z, ∃ (i : ι) (V : Z.Opens), z ∈ V ∧
      IsFrameOn (M := (Scheme.Modules.pullback p).obj M) (U := ⊤)
        (((pullbackPushforwardAdjunction p).unit.app M).app ⊤ (m i)) V) :
    ∀ x ∈ Set.range p.base, ∃ (i : ι) (U : X.Opens), x ∈ U ∧ IsFrameOn (m i) U := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨i, V, hz, basis⟩ := cover z
  obtain ⟨U, frame, contains⟩ := line.exists_frame_open_pullback p (m i)
  exact ⟨i, U, contains V basis hz, frame⟩

theorem exists_basicOpen_forall_exists_frame_of_frame_pullback
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [UniversallyClosed f]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {ι : Type*} [Finite ι] (m : ι → Γ(M, ⊤))
    (K : Type u) [Field K] [Algebra R K] (𝔭 : PrimeSpectrum R) (h𝔭 : RingHom.ker (algebraMap R K)
      = 𝔭.asIdeal)
    (hgen : ∀ z : ↑(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K)))),
      ∃ (i : ι) (U' : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).Opens),
        z ∈ U' ∧
        ∀ V' : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).Opens, V' ≤ U'
          →
          Function.Bijective fun g : Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap
            R K))), V') =>
            g • (((Scheme.Modules.pullback
                    (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
                      M).presheaf.map
                  (homOfLE (le_top : V' ≤ ⊤)).op
              ((((Scheme.Modules.pullbackPushforwardAdjunction
                  (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R
                    K))))).unit.app M).app ⊤) (m i)) :
              Γ((Scheme.Modules.pullback
                    (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
                      M, V'))) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧ ∀ x : X, f x ∈ PrimeSpectrum.basicOpen g →
      ∃ (i : ι) (U : X.Opens), x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
        Function.Bijective fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (m
          i) : Γ(M, V)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have image := hM.framesOnImage (Limits.pullback.fst f a) m (by
    intro z
    obtain ⟨i, V, hz, gen⟩ := hgen z
    exact ⟨i, V, hz, fun W _ j => gen W j⟩)
  rw [Scheme.Pullback.range_fst] at image
  have point : a (⊥ : PrimeSpectrum K) = 𝔭 := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R K) ⊥ = 𝔭.asIdeal
    rw [← RingHom.ker_eq_comap_bot, h𝔭]
  refine exists_basicOpen_forall_exists_frame f M m 𝔭 fun x hx => ?_
  obtain ⟨i, U, mem, frame⟩ := image x ⟨(⊥ : PrimeSpectrum K), point.trans hx.symm⟩
  exact ⟨i, U, mem, fun _ j => frame le_top j⟩

end AlgebraicGeometry.Scheme.Modules
