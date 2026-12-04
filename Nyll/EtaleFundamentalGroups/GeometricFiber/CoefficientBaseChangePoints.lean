/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso

/-! # Coefficient automorphisms on rational points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

section RationalCoefficientPoints

variable (k E : Type u) [Field k] [Field E] [Algebra k E]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (σ : E ≃ₐ[k] E)

local notation "cE" => Limits.pullback.fst (Spec.algebraMap k E) f

/-- The actual coefficient deck automorphism acts on rational points by
inverse precomposition on the source and its literal scheme map on the target. -/
noncomputable def coefficientBaseChangeRationalPoint
    (P : {P : Spec (.of E) ⟶ Limits.pullback (Spec.algebraMap k E) f //
      P ≫ cE = 𝟙 _}) :
    {P : Spec (.of E) ⟶ Limits.pullback (Spec.algebraMap k E) f // P ≫ cE = 𝟙 _} := by
  let e := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  refine ⟨e.inv ≫ P.val ≫ (coefficientBaseChangeIso k E f σ).hom, ?_⟩
  rw [Category.assoc, Category.assoc, coefficientBaseChangeIso_hom_fst,
    ← Category.assoc P.val cE _, P.property, Category.id_comp]
  exact e.inv_hom_id

/-- The original scheme projection retains inverse coefficient
precomposition of the same original point. -/
theorem coefficientBaseChangeRationalPoint_projection
    (P : {P : Spec (.of E) ⟶ Limits.pullback (Spec.algebraMap k E) f //
      P ≫ cE = 𝟙 _}) :
    (coefficientBaseChangeRationalPoint k E f σ P).val ≫
        Limits.pullback.snd (Spec.algebraMap k E) f =
      Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ P.val ≫
        Limits.pullback.snd (Spec.algebraMap k E) f := by
  change (Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
      P.val ≫ (coefficientBaseChangeIso k E f σ).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, coefficientBaseChangeIso_hom_snd]

/-- An ambient automorphism extending the same finite coefficient action
gives the actual field-point square used in Galois-section naturality. -/
theorem coefficientBaseChangeRationalPoint_source
    (κ : Type u) [Field κ] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    (γ : Gal(κ/k))
    (hγ : ∀ a : E, γ (algebraMap E κ a) = algebraMap E κ (σ a))
    (P : {P : Spec (.of E) ⟶ Limits.pullback (Spec.algebraMap k E) f //
      P ≫ cE = 𝟙 _}) :
    Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
        (ξ E κ ≫ (coefficientBaseChangeRationalPoint k E f σ P).val) =
      (ξ E κ ≫ P.val) ≫ (coefficientBaseChangeIso k E f σ).hom := by
  let e := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  have hcoeff : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ ξ E κ = ξ E κ ≫ e.hom := by
    change _ = ξ E κ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : E →+* κ => Spec.map (CommRingCat.ofHom r)) (RingHom.ext hγ)
  change Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
      (ξ E κ ≫ (e.inv ≫ P.val ≫ (coefficientBaseChangeIso k E f σ).hom)) = _
  rw [← Category.assoc, hcoeff, Category.assoc, e.hom_inv_id_assoc,
    ← Category.assoc]

end RationalCoefficientPoints

end AlgebraicGeometry.FiniteEtale
