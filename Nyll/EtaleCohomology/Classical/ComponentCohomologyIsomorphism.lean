/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ComponentCohomologyPullback
public import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition
public import Nyll.SchemeTheory.Divisors.IrreducibleComponentIsomorphism
public import Mathlib.LinearAlgebra.Pi

/-!
# Action of a scheme isomorphism on component cohomology

The component coordinates are pullbacks along the inclusions. Functoriality
of pullback identifies the action on each coordinate, including the
permutation of components induced by an automorphism.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
  (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
  (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
  (e : X ≅ Y) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Pullback commutes with restriction to the corresponding components. -/
theorem rationalEllAdicComponentCohomologyEquiv_isomorphism (i : ℕ)
    (a : rationalEllAdicCohomology ℓ Y i) (Z : irreducibleComponents X) :
    rationalEllAdicComponentCohomologyEquiv X hX ℓ i
        (rationalEllAdicCohomologyPullback ℓ e.hom i a) Z =
      rationalEllAdicCohomologyPullback ℓ (Scheme.reducedIrreducibleComponentIso e Z).hom i
        (rationalEllAdicComponentCohomologyEquiv Y hY ℓ i a
          (Scheme.irreducibleComponentsIsoEquiv e Z)) := by
  rw [rationalEllAdicComponentCohomologyEquiv_eq_pullback,
    rationalEllAdicComponentCohomologyEquiv_eq_pullback]
  let ιZ := X.reducedIrreducibleComponentι Z.val Z.property
  let ιW := Y.reducedIrreducibleComponentι (Scheme.irreducibleComponentsIsoEquiv e Z).val
    (Scheme.irreducibleComponentsIsoEquiv e Z).property
  let c := Scheme.reducedIrreducibleComponentIso e Z
  calc
    _ = rationalEllAdicCohomologyPullback ℓ (ιZ ≫ e.hom) i a :=
      (LinearMap.congr_fun (rationalEllAdicCohomologyPullback_comp ιZ e.hom ℓ i) a).symm
    _ = rationalEllAdicCohomologyPullback ℓ (c.hom ≫ ιW) i a :=
      congrArg (fun f => rationalEllAdicCohomologyPullback ℓ f i a)
        (Scheme.reducedIrreducibleComponentIso_hom_ι e Z).symm
    _ = _ := LinearMap.congr_fun (rationalEllAdicCohomologyPullback_comp c.hom ιW ℓ i) a

/-- Conjugating by the decomposition gives the componentwise pullback. -/
theorem rationalEllAdicComponentCohomologyEquiv_conj
    (e : X ≅ X) (i : ℕ) :
    (rationalEllAdicComponentCohomologyEquiv X hX ℓ i).conj
        (rationalEllAdicCohomologyPullback ℓ e.hom i) =
      LinearMap.pi (fun Z : irreducibleComponents X =>
        (rationalEllAdicCohomologyPullback ℓ
          (Scheme.reducedIrreducibleComponentIso e Z).hom i).comp
          (LinearMap.proj (Scheme.irreducibleComponentsIsoEquiv e Z))) := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨b, rfl⟩ := (rationalEllAdicComponentCohomologyEquiv X hX ℓ i).surjective a
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact funext (rationalEllAdicComponentCohomologyEquiv_isomorphism hX hX e ℓ i b)

end EtaleCohomology
