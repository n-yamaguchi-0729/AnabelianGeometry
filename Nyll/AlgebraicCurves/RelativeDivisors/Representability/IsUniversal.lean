/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsSheafFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.OpenImmersionPresheafSupportedInIncl
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsRepresentableSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInFinset
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorAffineFibresRepresentable

/-! # Universal divisors from the Hilbert scheme of points -/

@[expose] public section

open CategoryTheory Stacks.Hilbert

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- It suffices to find one affine neighbourhood of each tuple of points in a fibre. -/
theorem exists_isUniversal_of_affineFibres {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f]
    (r : ℕ) (h : ∀ (s : S) (x : Fin r → 𝒞), (∀ i, f (x i) = s) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y), Duniv.IsUniversal := by
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  obtain ⟨⟨H, rep⟩⟩ := exists_representsHilbertFunctorOfRank_of_affineFibres (Over.mk f) r h
  exact ⟨H.left, H.hom, _, isUniversal_of_hilbertFamily rep⟩

theorem exists_isUniversal
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    (r : ℕ) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y), Duniv.IsUniversal := by
  classical
  apply exists_isUniversal_of_affineFibres f r
  intro s x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hs, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  have contained : ∀ z ∈ Finset.univ.image x, f z ∈ V := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hx i).symm ▸ hs
  obtain ⟨U, affine, _, inside⟩ := hcov ⟨V, hV⟩ (Finset.univ.image x) contained
  exact ⟨U, affine, fun i => inside _ (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩

end AlgebraicGeometry.RelEffCartierDiv
