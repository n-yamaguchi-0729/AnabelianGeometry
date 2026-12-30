/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Line
public import Nyll.ModuliOfCurves.Belyi.Presentation
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The geometric thrice punctured line as a Cartesian square
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u
variable {k K : Type u} [Field k] [Field K]

/-- The punctured-line coordinate ring commutes with extension of fields. -/
theorem base_pushout (i : k →+* K) :
    IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom (constants (X : k[X])))
      (CommRingCat.ofHom (constants (X : K[X]))) (CommRingCat.ofHom (onBase i)) := by
  let α := CommRingCat.ofHom i
  let β := CommRingCat.ofHom (constants (X : k[X]))
  let γ := CommRingCat.ofHom (constants (X : K[X]))
  let δ := CommRingCat.ofHom (onBase i)
  have h : α ≫ γ = β ≫ δ := by
    ext a
    exact (onBase_constants i a).symm
  let t (s : PushoutCocone α β) := s.inr (variableX X)
  have ht (s : PushoutCocone α β) : IsUnit (t s * (t s - 1)) := by
    have h' := (variableX_unit k).map s.inr.hom
    rw [map_mul, map_sub, map_one] at h'
    exact h'
  let d (s : PushoutCocone α β) := CommRingCat.ofHom (point s.inl.hom (t s) (ht s))
  have hc (s : PushoutCocone α β) (a : K) : d s (constants X a) = s.inl a :=
    point_constants s.inl.hom _ (ht s) a
  have hx (s : PushoutCocone α β) : d s (variableX X) = s.inr (variableX X) :=
    point_X s.inl.hom _ (ht s)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk h d ?_ ?_ ?_)
  · intro s
    ext a
    exact hc s a
  · intro s
    apply CommRingCat.hom_ext
    apply coords_ext
    · intro a
      change d s (onBase i (constants X a)) = s.inr (constants X a)
      rw [onBase_constants, hc]
      exact congrArg (fun b : CommRingCat.of k ⟶ s.pt => b a) s.condition
    · change d s (onBase i (variableX X)) = s.inr (variableX X)
      rw [onBase_X, hx]
  · intro s m hm hn
    apply CommRingCat.hom_ext
    apply coords_ext
    · intro a
      exact (congrArg (fun b : CommRingCat.of K ⟶ s.pt => b a) hm).trans (hc s a).symm
    · have he : m (onBase i (variableX X)) = s.inr (variableX X) :=
        congrArg (fun b : CommRingCat.of (Base k) ⟶ s.pt => b (variableX X)) hn
      rw [onBase_X] at he
      exact he.trans (hx s).symm

/-- The structure map of the line with zero and one deleted. -/
abbrev structureMap (k : Type u) [Field k] :=
  Spec.map (CommRingCat.ofHom (constants (X : k[X])))

/-- The geometric projection associated to a field inclusion. -/
abbrev projection (i : k →+* K) := Spec.map (CommRingCat.ofHom (onBase i))

theorem base_pullback (i : k →+* K) :
    IsPullback (structureMap K) (projection i) (Spec.map (CommRingCat.ofHom i))
      (structureMap k) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (base_pushout i)

theorem line_connected (K : Type u) [Field K] :
    ConnectedSpace (Spec (.of (Base K))) := by
  have := base_domain K
  change ConnectedSpace (PrimeSpectrum (Base K))
  infer_instance

theorem geometric_connected (i : k →+* K) :
    ConnectedSpace ↑(pullback (Spec.map (CommRingCat.ofHom i)) (structureMap k)) :=
  (base_pullback i).isoPullback.hom.homeomorph.connectedSpace_iff.mp (line_connected K)

end Nyll.ModuliOfCurves.Belyi
