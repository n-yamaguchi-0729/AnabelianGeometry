/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FiniteFields.OpenTwist
import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Twisted points in prescribed opens of smooth curves -/

public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.WeilBound Stacks.EtaleCohomology Stacks.Drinfeld

namespace AlgebraicCurve

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A periodic automorphism of a smooth curve agrees with a positive Frobenius
power somewhere in any prescribed nonempty open. The open itself need not be
invariant under the automorphism. -/
theorem exists_twisted_point_avoiding
    {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [IsSeparated f] [QuasiCompact f] [SmoothOfRelativeDimension 1 f]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (hq : Fintype.card k = p ^ e)
    (σ : X ≅ X) (hσ : σ.hom ≫ f = f) {n : ℕ} (hn : 0 < n)
    (hσn : compPow σ.hom n = 𝟙 X) (U : X.Opens) (hU : (U : Set X).Nonempty) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosure k Ω)
      (_ : CharP Ω p) (d : ℕ), 0 < d ∧ ∃ z : Spec (.of Ω) ⟶ X,
        Set.range z ⊆ U ∧ z ≫ f = baseMap k Ω ∧
          z ≫ σ.hom = Spec.map (CommRingCat.ofHom (iterateFrobenius Ω p (e * d))) ≫ z := by
  let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
  obtain ⟨M, j, hj, hb, _⟩ := exists_curveModel_openImmersion_of_smooth_curve k f
  obtain ⟨τ, ht, he, ht'⟩ :=
    exists_periodic_extension M.toBase j σ (by rw [hb, hσ]) hσn
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsCurve k M.toBase := SmoothOfRelativeDimension.isCurve M.toBase
  let V : M.C.Opens := ⟨j '' (U : Set X), j.isOpenMap _ U.isOpen⟩
  obtain ⟨Ω, _, _, _, _, d, hd, t, hi, hb', ht''⟩ :=
    exists_twisted_point_in_open M.toBase p e hq τ ht hn ht' V (hU.image j)
  have hjt : Set.range t ⊆ Set.range j := hi.trans (Set.image_subset_range _ _)
  let z := IsOpenImmersion.lift j t hjt
  have hz : z ≫ j = t := IsOpenImmersion.lift_fac j t hjt
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, d, hd, z, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, hx, heq⟩ := hi (Set.mem_range_self a)
    have h : j (z a) = t a := by rw [← Scheme.Hom.comp_apply, hz]
    exact (j.isOpenEmbedding.injective (heq.trans h.symm)) ▸ hx
  · rw [← hb, ← Category.assoc, hz, hb']
  · rw [← cancel_mono j, Category.assoc, ← he, ← Category.assoc, hz, ht'',
      Category.assoc, hz]

end AlgebraicCurve
