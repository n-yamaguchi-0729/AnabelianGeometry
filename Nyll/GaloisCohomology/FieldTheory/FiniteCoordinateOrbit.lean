/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic

/-! # Finiteness of conjugates along an algebraic dependence -/

public section

namespace GaloisCohomology

open IntermediateField Polynomial

variable {ι F X : Type*} [Field F] [Field X] [Algebra F X] {x y : X}

/-- If the images of a generator form a finite set, then every
element algebraic over it also has finitely many images. This
works for any family of embeddings, without a group action. -/
theorem finite_images_of_algebraic (g : ι → X →ₐ[F] X)
    (hx : (Set.range (fun i ↦ g i x)).Finite) (hy : IsAlgebraic F⟮x⟯ y) :
    (Set.range (fun i ↦ g i y)).Finite := by
  let R := F⟮x⟯
  let a (i : ι) := (g i).comp R.val
  let z : R := ⟨x, mem_adjoin_simple_self _ _⟩
  have ha : (Set.range a).Finite := by
    apply Set.Finite.of_finite_image (f := fun f : R →ₐ[F] X ↦ f z)
    · rw [← Set.range_comp]
      exact hx
    intro f _ g _ he
    apply adjoin_algHom_ext F
    rintro t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    exact he
  obtain ⟨p, hp, hr⟩ := hy
  let S (f : R →ₐ[F] X) := {t : X | IsRoot (p.map f.toRingHom) t}
  have hs (f : R →ₐ[F] X) : (S f).Finite :=
    finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff f.injective).mpr hp)
  apply (ha.biUnion (fun f _ ↦ hs f)).subset
  rintro _ ⟨i, rfl⟩
  refine Set.mem_biUnion (Set.mem_range_self i) ?_
  change IsRoot (p.map (a i).toRingHom) (g i y)
  have he : (algebraMap X X).comp (a i).toRingHom =
      (g i).toRingHom.comp (algebraMap R X) := rfl
  have hh := map_aeval_eq_aeval_map he p y
  rw [hr, map_zero] at hh
  exact (mem_roots ((Polynomial.map_ne_zero_iff (a i).injective).mpr hp)).mp
    ((mem_roots_iff_aeval_eq_zero ((Polynomial.map_ne_zero_iff (a i).injective).mpr hp)).mpr
      hh.symm)

end GaloisCohomology
