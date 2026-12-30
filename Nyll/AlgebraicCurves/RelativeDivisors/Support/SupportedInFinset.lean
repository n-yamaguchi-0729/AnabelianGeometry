/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn

import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier

/-! # Local affine charts containing a divisor fibre -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem exists_supportedIn_of_forall_finset
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S)
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    (r : ℕ) {T : Scheme.{u}} {g : T ⟶ S} (D : RelEffCartierDiv f r g) (t : T) :
    ∃ (W : T.Opens) (_ : t ∈ W) (V : S.affineOpens) (U : 𝒞.affineOpens)
      (_ : (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)),
      (D.pullbackAlong W.ι rfl).SupportedIn U := by
  obtain ⟨V, ht⟩ := Stacks.Divisors.exists_affineOpens_mem (g t)
  have finite := (D.finite_fibreSupport t).image (pullback.fst f g)
  have over : ∀ y ∈ finite.toFinset, f y ∈ V.val := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := finite.mem_toFinset.mp hy
    have point : pullback.snd f g x = t := hx.2
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, point]
    exact ht
  obtain ⟨U, aff, le, contains⟩ := hcov V finite.toFinset over
  let W := D.supportedInLocus U
  have mem : t ∈ W := (D.mem_supportedInLocus_iff_fibre U t).mpr
    (fun y hy => contains y (finite.mem_toFinset.mpr hy))
  exact ⟨W, mem, V, ⟨U, aff⟩, le,
    (D.supportedIn_pullbackAlong_iff U W.ι rfl).mpr (Scheme.Opens.range_ι W).le⟩

end AlgebraicGeometry.RelEffCartierDiv
