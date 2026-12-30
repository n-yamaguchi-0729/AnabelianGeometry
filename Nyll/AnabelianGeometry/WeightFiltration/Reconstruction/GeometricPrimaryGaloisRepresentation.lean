/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.ProCGroups.Abelian.AbelianProPModule

/-! # The actual p-adic representation of geometric Galois action -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AlgebraicGeometry.FiniteEtale

universe u v

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k)) [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (geom : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
  (p : ℕ) [Fact p.Prime]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  (e : AbelianProPQuotient p (π₁ᵉᵗ(geom)) ≃ₜ* AbelianProPQuotient p H)

/-- The actual primary geometric action, expressed on the identified
abelian quotient, is a p-adic linear representation of the coefficient group. -/
def geometricPrimaryGaloisRepresentation :
    Representation ℤ_[p] Gal(K/k) (Additive (AbelianProPQuotient p H)) where
  toFun s := continuousHom_padicLinearMap p
    (AbelianProPQuotient.hasOpenNormalBasisInClass p H)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p H)
    (ContinuousMonoidHom.ofClass
      (e.symm.trans ((geometricPrimaryGaloisAut k K f geom p s).trans e)))
  map_one' := by
    ext a
    apply Additive.toMul.injective
    let F := geometricPrimaryGaloisAut k K f geom p 1
    change e (F (e.symm a.toMul)) = a.toMul
    have hh := geometricPrimaryGaloisAut_mul k K f geom p 1 1 (e.symm a.toMul)
    rw [one_mul] at hh
    exact (congrArg e (F.injective hh.symm)).trans (e.apply_symm_apply a.toMul)
  map_mul' s t := by
    ext a
    apply Additive.toMul.injective
    let F (z : Gal(K/k)) := geometricPrimaryGaloisAut k K f geom p z
    change e (F (s * t) (e.symm a.toMul)) = e (F s (e.symm (e (F t (e.symm a.toMul)))))
    rw [e.symm_apply_apply]
    exact congrArg e (geometricPrimaryGaloisAut_mul k K f geom p s t (e.symm a.toMul))

theorem geometricPrimaryGaloisRepresentation_toMul
    (s : Gal(K/k)) (a : Additive (AbelianProPQuotient p H)) :
    (geometricPrimaryGaloisRepresentation k K f geom p e s a).toMul =
      e (geometricPrimaryGaloisAut k K f geom p s (e.symm a.toMul)) := rfl

end AlgebraicGeometry.FiniteEtale
