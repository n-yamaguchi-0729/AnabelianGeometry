module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspResidueConstants
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso

/-!
# The literal coefficient stabilizer of a closed residue point

A normalization prime determines a residue embedding into the algebraic
constant closure. Its corresponding point on the coefficient base change
has the same stabilizer, expressed using the actual scheme coefficient action.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia SchemeTheory

namespace AnabelianGeometry.CuspidalInertia

universe u

/-- The point constructed from the chosen normalization prime is fixed by
coefficient transport exactly when its embedded residue coefficients are fixed. -/
theorem closedCusp_baseChange_point_fixed_iff
    (k A κ Ω : Type u) [Field k] [CommRing A] [Field κ] [Field Ω]
    [Algebra k A] [Algebra k κ] [Algebra k Ω] [Algebra A Ω] [Algebra κ Ω]
    [IsScalarTower k A Ω] [IsScalarTower k κ Ω]
    [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
    (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
    [Algebra.IsAlgebraic k (A ⧸ Q.under A)]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    (s : Spec (.of A) ⟶ X) [Mono s] (hs : s ≫ c = Spec.algebraMap k A)
    (σ : κ ≃ₐ[k] κ) :
    let ρ := closedCuspResidueMap k A κ Ω Q
    let p := Spec.map (CommRingCat.ofHom ρ)
    let x := pullback.lift (𝟙 (Spec (.of κ))) (p ≫ s) (by
      rw [Category.id_comp, Category.assoc, hs, ← Spec.map_comp]
      apply congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of κ => Spec.map h)
      apply CommRingCat.hom_ext
      exact RingHom.ext (fun a => (closedCuspResidueMap_base k A κ Ω Q a).symm))
    let σS := Spec.map (CommRingCat.ofHom σ.toRingHom)
    x ≫ (coefficientBaseChangeIso k κ c σ).hom = σS ≫ x ↔
      ∀ a : A, σ (ρ a) = ρ a := by
  intro ρ p x σS
  let b := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  let θ := coefficientBaseChangeIso k κ c σ
  have hx₁ : x ≫ pullback.fst b c = 𝟙 (Spec (.of κ)) :=
    pullback.lift_fst _ _ _
  have hx₂ : x ≫ pullback.snd b c = p ≫ s :=
    pullback.lift_snd _ _ _
  have hθ₁ : θ.hom ≫ pullback.fst b c = pullback.fst b c ≫ σS :=
    coefficientBaseChangeIso_hom_fst k κ c σ
  have hθ₂ : θ.hom ≫ pullback.snd b c = pullback.snd b c :=
    coefficientBaseChangeIso_hom_snd k κ c σ
  have hL : (x ≫ θ.hom) ≫ pullback.snd b c = p ≫ s := by
    rw [Category.assoc, hθ₂, hx₂]
  have hR : (σS ≫ x) ≫ pullback.snd b c = (σS ≫ p) ≫ s := by
    simp only [Category.assoc, hx₂]
  have hcoeff : p = σS ≫ p ↔ ∀ a : A, σ (ρ a) = ρ a := by
    dsimp only [p, σS]
    rw [← Spec.map_comp]
    constructor
    · intro h a
      exact (congrArg (fun g : CommRingCat.of A ⟶ CommRingCat.of κ => g.hom a)
        (Spec.map_injective h)).symm
    · intro h
      apply congrArg (fun g : CommRingCat.of A ⟶ CommRingCat.of κ => Spec.map g)
      apply CommRingCat.hom_ext
      exact RingHom.ext (fun a => (h a).symm)
  change x ≫ θ.hom = σS ≫ x ↔ _
  constructor
  · intro h
    apply hcoeff.mp
    apply (cancel_mono s).mp
    exact hL.symm.trans ((congrArg (fun y => y ≫ pullback.snd b c) h).trans hR)
  · intro h
    apply pullback.hom_ext
    · change (x ≫ θ.hom) ≫ pullback.fst b c = (σS ≫ x) ≫ pullback.fst b c
      calc
        (x ≫ θ.hom) ≫ pullback.fst b c = (x ≫ pullback.fst b c) ≫ σS := by
          rw [Category.assoc, hθ₁, ← Category.assoc]
        _ = σS := (congrArg (fun y => y ≫ σS) hx₁).trans (Category.id_comp σS)
        _ = (σS ≫ x) ≫ pullback.fst b c := by
          rw [Category.assoc, hx₁, Category.comp_id]
    · exact hL.trans ((congrArg (fun z => z ≫ s) (hcoeff.mpr h)).trans hR.symm)

end AnabelianGeometry.CuspidalInertia
