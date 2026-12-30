/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FiniteFields.Boundary
public import Nyll.AlgebraicCurves.FiniteFields.SemilinearPoints
public import StacksFrontier.NumberTheory.Drinfeld.Chebotarev.GaloisCover
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.SmoothProperConnectedComponent
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Twisted Frobenius on integral proper curves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.WeilBound Stacks.EtaleCohomology Stacks.Drinfeld

namespace AlgebraicCurve

/-- A finite order automorphism agrees with a positive power of the
ground field Frobenius at a geometric point in any specified nonempty
open. The original curve may have a nontrivial field of constants. -/
theorem exists_twisted_point_in_open
    {k : Type u} [Field k] [Fintype k] {Z : Scheme.{u}} [IsIntegral Z]
    (f : Z ⟶ Spec (.of k)) [IsProper f] [Smooth f] [IsCurve k f]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (hq : Fintype.card k = p ^ e)
    (σ : Z ≅ Z) (hσ : σ.hom ≫ f = f) {n : ℕ} (hn : 0 < n)
    (hσn : compPow σ.hom n = 𝟙 Z) (U : Z.Opens) (hU : (U : Set Z).Nonempty) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosure k Ω)
      (_ : CharP Ω p) (d : ℕ), 0 < d ∧ ∃ z : Spec (.of Ω) ⟶ Z,
        Set.range z ⊆ U ∧ z ≫ f = baseMap k Ω ∧
          z ≫ σ.hom = Spec.map (CommRingCat.ofHom (iterateFrobenius Ω p (e * d))) ≫ z := by
  have hd : topologicalKrullDim Z = 1 := IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)
  obtain ⟨κ, _, _, _, _, r, hr, hsm, hpr, hg, _⟩ :=
    exists_isSeparable_smooth_isProjectiveMorphism_geometricallyIrreducible k f hd.le
  have : IsProper r := isProper_of_isProjectiveMorphism r hpr
  have : GeometricallyReduced r := geometricallyReduced_of_smooth r
  have : GeometricallyIntegral r :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible r
  have : IsCurve κ r :=
    { toIsVariety := { toIsIntegral := inferInstance }, topologicalKrullDim_eq_one := hd }
  have : Finite κ := Module.finite_of_finite k
  let : Fintype κ := Fintype.ofFinite κ
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have : IsProper (r ≫ baseMap k κ) := hr.symm ▸ inferInstance
  obtain ⟨θ, hθ⟩ := exists_algHom_comp_specMap (k := k) r σ.hom (by rw [hr, hσ])
  obtain ⟨c, hc, hθc⟩ := exists_algHom_eq_iterateFrobenius p e hq θ
  rw [hθc] at hθ
  have he : 0 < e := Nat.pos_of_ne_zero fun he ↦ by
    rw [he, pow_zero] at hq
    exact (Fintype.one_lt_card (α := k)).ne' hq
  let Ω := AlgebraicClosure κ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap κ Ω).injective p
  have : Algebra.IsAlgebraic k κ := Algebra.IsAlgebraic.of_finite k κ
  have : IsAlgClosure k Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans k κ Ω⟩
  obtain ⟨m, hm, z, hz, hzσ⟩ := exists_semilinear_point_avoiding r p σ _ (Nat.mul_pos he hc)
    hθ hn hσn (finite_geometric_points_outside r Ω U hU)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance,
    c * m, Nat.mul_pos hc hm, z.val, not_not.mp hz, ?_, ?_⟩
  · rw [← hr, ← Category.assoc, z.property]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
  · rw [← Nat.mul_assoc]
    exact hzσ

end AlgebraicCurve
