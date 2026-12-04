/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverGeometricSquare
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.EmptyBoundaryTameComparison
public import Nyll.ProCGroups.Abelian.PrimaryFixedDetection

/-! # Matching proper relative abelian and primary tame lifts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace EtaleFundamentalGroups.Tame

private theorem inversePointTransport_pointedHom
    {P D : Scheme} {Ω : Type} [Field Ω]
    (d : P ⟶ D) (y : Spec (.of Ω) ⟶ P) (z : Spec (.of Ω) ⟶ D)
    (h : y ≫ d = z) (v : π₁ᵉᵗ(y)) :
    (continuousConjAut (eqToIso (congrArg fiber h))).symm
      (pointedFundamentalGroupHom d y z h v) = fundamentalGroupHom d y v := by
  subst z
  rfl

/-- For a proper closed chart, one proper relative abelian lift supplies
both native tame lifts with the same primary projection. The abelian lift
and the primary lift keep their original closed-fibre representatives. -/
theorem exists_properRelativeTameLifts_of_abelianLift
    {k Ω : Type} [Field k] [Field Ω] [IsSepClosed Ω]
    {C U P O D : Scheme} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j] [IsIso j] (J : C ≅ P)
    (d : P ⟶ D) (b : U ⟶ O) (o : O ⟶ D)
    (hSquare : b ≫ o = (j ≫ J.hom) ≫ d)
    (x : Spec (.of Ω) ⟶ U) (p : ℕ) [Fact p.Prime] :
    let a := j ≫ J.hom
    let y := x ≫ a
    let z := (x ≫ b) ≫ o
    let hy : y ≫ d = z := (Category.assoc x a d).trans
      ((congrArg (fun f => x ≫ f) hSquare.symm).trans (Category.assoc x b o).symm)
    let coord := (continuousConjAut (eqToIso (congrArg fiber hy))).symm
    let G := π₁ᵗ(c, j, x)
    ∀ (r : π₁ᵉᵗ(y ≫ d) →ₜ* TopologicalAbelianization (π₁ᵉᵗ(y))),
      (∀ v, r (fundamentalGroupHom d y v) =
        TopologicalAbelianization.mk (π₁ᵉᵗ(y)) v) →
    ∃ (E : π₁ᵉᵗ(y) ≃ₜ* G)
      (rAb : π₁ᵉᵗ(x ≫ b) →ₜ* TopologicalAbelianization G)
      (rP : π₁ᵉᵗ(z) →ₜ* AbelianProPQuotient p G),
      (∀ v, E (fundamentalGroupHom a x v) = tameProjection c j x v) ∧
      (∀ v, rAb v = TopologicalAbelianization.map
        (ContinuousMonoidHom.toContinuousMonoidHom E)
        (r (coord (fundamentalGroupHom o (x ≫ b) v)))) ∧
      (∀ v, rAb (fundamentalGroupHom b x v) =
        TopologicalAbelianization.mk G (tameProjection c j x v)) ∧
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (rAb v)).1 =
        rP (fundamentalGroupHom o (x ≫ b) v)) ∧
      ∀ v, rP (fundamentalGroupHom o (x ≫ b) (fundamentalGroupHom b x v)) =
        AbelianProPQuotient.mk p G (tameProjection c j x v) := by
  intro a y z hy coord G r hr
  let : IsIso a := inferInstanceAs (IsIso (j ≫ J.hom))
  let A := pointedFundamentalGroupEquivOfIso (asIso a) x y rfl
  let B := tameProjectionEquivOfSurjectiveOpen c j (asIso j).hom.homeomorph.surjective x
  let E := A.symm.trans B
  have hE (v : π₁ᵉᵗ(x)) : E (fundamentalGroupHom a x v) = tameProjection c j x v := by
    have hAv : A v = fundamentalGroupHom a x v :=
      pointedFundamentalGroupEquivOfIso_apply (asIso a) x y rfl v
    change B (A.symm (fundamentalGroupHom a x v)) = _
    rw [← hAv, A.symm_apply_apply]
    rfl
  let q := TopologicalAbelianization.map (ContinuousMonoidHom.toContinuousMonoidHom E)
  let R := q.comp (r.comp (ContinuousMonoidHom.toContinuousMonoidHom coord))
  let rAb := R.comp (fundamentalGroupHom o (x ≫ b))
  let rP := (ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))).comp R
  have hrClosed (v : π₁ᵉᵗ(x)) : rAb (fundamentalGroupHom b x v) =
      TopologicalAbelianization.mk G (tameProjection c j x v) := by
    have hsquare := pointedFundamentalGroupHom_cover_commutes o a b d hSquare.symm
      x (x ≫ b) y z rfl rfl hy rfl
    have hs : pointedFundamentalGroupHom d y z hy (fundamentalGroupHom a x v) =
        fundamentalGroupHom o (x ≫ b) (fundamentalGroupHom b x v) :=
      DFunLike.congr_fun hsquare v
    change q (r (coord (fundamentalGroupHom o (x ≫ b) (fundamentalGroupHom b x v)))) = _
    rw [← hs, inversePointTransport_pointedHom, hr, TopologicalAbelianization.map_apply_mk]
    exact congrArg (TopologicalAbelianization.mk G) (hE v)
  refine ⟨E, rAb, rP, hE, fun _ => rfl, hrClosed, fun _ => rfl, ?_⟩
  intro v
  change QuotientGroup.mk' _ (rAb (fundamentalGroupHom b x v)) = _
  rw [hrClosed]
  rfl

end EtaleFundamentalGroups.Tame
