/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeMixedPointedFamily

/-! # Equivariance when the closed fibre surjects onto the relative mixed quotient -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- Surjectivity from the closed fibre on mixed quotients gives equivariance of the
relative lift by evaluating on closed-fibre representatives. In residue characteristic
zero the closed fibre comparison supplies this surjectivity for all `sigma`. -/
theorem relativeMixedLift_equivariant_of_surjective_mixed_fibre
    {V X : Scheme} [ConnectedSpace V] [ConnectedSpace X] (b : V ⟶ X)
    (fs : V ≅ V) (f : X ≅ X) (hs : fs.hom ≫ b = b ≫ f.hom)
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ V)
    (ts : fiber (y ≫ fs.hom) ≅ fiber y)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (sigma : Set ℕ) (q : π₁ᵉᵗ(y) →ₜ* G) (e : G ≃ₜ* G)
    (hq : ∀ z, e (q z) = q (ts.conjAut (fundamentalGroupHom fs.hom y z)))
    (ub : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(y ≫ b)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (hbs : Function.Surjective (MixedAbelianProSigma.map sigma (fundamentalGroupHom b y)))
    (hub : ub.comp (MixedAbelianProSigma.map sigma (fundamentalGroupHom b y)) =
      MixedAbelianProSigma.map sigma q) :
    let t := fiberPathOfCommutingSquare b b fs.hom f.hom hs y y ts
    let u := ub.comp (MixedAbelianProSigma.mk sigma)
    ∀ z, u (t.conjAut (fundamentalGroupHom f.hom (y ≫ b) z)) =
      MixedAbelianProSigma.congr sigma e (u z) := by
  intro t u z
  let α := fundamentalGroupHom b y
  let d := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
    (fundamentalGroupHom f.hom (y ≫ b))
  let ds := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut ts)).comp
    (fundamentalGroupHom fs.hom y)
  have hcomm (v : π₁ᵉᵗ(y)) : d (α v) = α (ds v) :=
    fundamentalGroupHom_comp_conjAut_of_commuting_square b b fs.hom f.hom hs y y ts v
  have hLift (v : π₁ᵉᵗ(y)) : u (α v) = MixedAbelianProSigma.mk sigma (q v) := by
    have h := DFunLike.congr_fun hub (MixedAbelianProSigma.mk sigma v)
    change ub (MixedAbelianProSigma.map sigma α (MixedAbelianProSigma.mk sigma v)) =
      MixedAbelianProSigma.map sigma q (MixedAbelianProSigma.mk sigma v) at h
    change ub (MixedAbelianProSigma.mk sigma (α v)) = MixedAbelianProSigma.mk sigma (q v)
    simpa only [MixedAbelianProSigma.map_apply_mk] using h
  obtain ⟨w, hw⟩ := hbs (MixedAbelianProSigma.mk sigma z)
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective
    (MixedAbelianProSigma.kernel sigma (π₁ᵉᵗ(y))) w
  have hv : MixedAbelianProSigma.mk sigma (α v) = MixedAbelianProSigma.mk sigma z :=
    (MixedAbelianProSigma.map_apply_mk sigma α v).symm.trans hw
  have hdz : u (d z) = u (d (α v)) := by
    change ub (MixedAbelianProSigma.mk sigma (d z)) =
      ub (MixedAbelianProSigma.mk sigma (d (α v)))
    rw [← MixedAbelianProSigma.map_apply_mk sigma d z,
      ← MixedAbelianProSigma.map_apply_mk sigma d (α v), hv]
  calc
    u (d z) = u (d (α v)) := hdz
    _ = u (α (ds v)) := congrArg u (hcomm v)
    _ = MixedAbelianProSigma.mk sigma (q (ds v)) := hLift _
    _ = MixedAbelianProSigma.mk sigma (e (q v)) :=
      congrArg (MixedAbelianProSigma.mk sigma) (hq v).symm
    _ = MixedAbelianProSigma.congr sigma e (MixedAbelianProSigma.mk sigma (q v)) :=
      (MixedAbelianProSigma.congr_apply_mk sigma e (q v)).symm
    _ = MixedAbelianProSigma.congr sigma e (u z) :=
      congrArg (MixedAbelianProSigma.congr sigma e)
        ((hLift v).symm.trans (congrArg ub hv))

end AnabelianGeometry.WeightFiltration
