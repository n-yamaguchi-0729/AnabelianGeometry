/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Descent
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Coordinates.Complement

/-!
# Hilbert points in a diamond

The same cubic, with coefficients specialized over the ground field,
works for every coordinate and every separable Hilbert condition.
-/

@[expose] public section

namespace HilbertianFields.Diamond

open IntermediateField Filter

variable {K Ω ι I : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {M : IntermediateField K Ω} {H J : Subgroup Gal(Ω/K)} [H.Normal] [J.Normal]
  {u v : Gal(Ω/K)} {D : Ultrafilter I}

/-- Cubic evaluation turns a ground-field Hilbert point into a Hilbert
point over the intermediate field. -/
theorem hilbertPoint_of_branches [Infinite Ω]
    (hsub : H ⊓ J ≤ M.fixingSubgroup) (hu : u ∈ H) (hv : v ∈ J)
    {m : M} (ha : (m : Ω) ≠ u m) (hb : (m : Ω) ≠ v m) (hc : (m : Ω) ≠ u (v m))
    {x : I → ι × Fin 4 → K} (hx : IsHilbertPoint K (germTuple D x)) :
    IsHilbertPoint M (germTuple D (fun j => cubicValue (algebraMap K M ∘ x j) m)) := by
  let g := germMap (K := K) (E := Ω) D
  let f := germMap (K := M) (E := Ω) D
  let w := germTuple D (fun j => cubicValue (algebraMap K M ∘ x j) m)
  have he : f ∘ w = cubicValue (g ∘ germTuple D x) (m : Ω) := germMap_cubic_tuple M m x D
  have hxΩ : AlgebraicIndependent Ω (g ∘ germTuple D x) :=
    (hx.independent.map' g.injective).extendScalars Ω
  obtain ⟨L, hi, huL, hvL, huvL, hX⟩ := exists_complement hxΩ ha hb hc
  have hind : AlgebraicIndependent Ω (f ∘ w) := by
    rw [he]
    exact hi.restrictScalars (algebraMap Ω L).injective
  refine isHilbertPoint_of_embedding f (x := w)
    (hind.restrictScalars (algebraMap M Ω).injective) ?_
  intro z hz
  apply mem_adjoin_of_germMap hind
  rw [he] at hz ⊢
  exact mem_adjoin_of_translates hsub hu hv hx m L hi huL hvL huvL hX z hz

end HilbertianFields.Diamond
