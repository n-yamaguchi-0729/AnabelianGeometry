/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.UnpointedAbelJacobiPi1
public import Nyll.JacobianVarieties.Picard.Unpointed.UnpointedAlbanese
public import Nyll.JacobianVarieties.Picard.AbelJacobi.PositiveGenusPointSeparation
public import Nyll.AbelianVarieties.Geometry.Morphisms
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianHomFaithfulness
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperGroupScheme
public import Nyll.AlgebraicCurves.Geometry.Schemes.Points.SchemeHomOverExtAlgebraicClosurePoint

/-!
# Positive-genus pointed abelian faithfulness

An endomorphism of the original smooth proper curve fixing an actual rational
point is the identity when its canonical action on full geometric
abelianization is the identity. The proof constructs its original Jacobian
endomorphism through the existing Albanese factorization, proves the actual
fundamental-group square, invokes actual abelian-variety faithfulness, and
returns to the curve using positive-genus Abel--Jacobi point separation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve NeronModelInfra GoodReductionJacobian
open ProCGroups.Abelian
open scoped IsMulCommutative

namespace JacobianVarieties.Picard.Unpointed

universe u

/-- For a positive-genus smooth proper curve in characteristic zero, an
actual endomorphism fixing a rational point and acting trivially on the
full pointed abelianized fundamental group is the identity. -/
theorem endomorphism_eq_id_of_genus_pos_of_pointedFullAbelianAction_eq_id
    {K F : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase]
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 0 < geometricGenus K M.toBase)
    (σ : SchemeHomOver M.toBase M.toBase)
    (hσ : NeronModelInfra.schemeHomOverComp ε σ = ε)
    (hAb : TopologicalAbelianization.map
        (pointedFundamentalGroupHom σ.1 ε.1 ε.1 (congrArg Subtype.val hσ)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(ε.1))) :
    σ = NeronModelInfra.schemeHomOverId M.toBase := by
  let c := M.toBase
  let L := groupLaw K c
  let hc : L.IsCommutative := groupLaw_commutative K c
  have : Smooth (toBase K c) := smooth K c
  have : IsProper (toBase K c) := proper K c
  have : GeometricallyIntegral (toBase K c) := geometricallyIntegral K c
  have : GeometricallyConnected (toBase K c) := geometricallyConnected K c
  have : ConnectedSpace (Jacobian K c) :=
    GeometricallyConnected.connectedSpace (toBase K c) (toBase K c).isOpenMap
  let aj : SchemeHomOver c (toBase K c) := abelJacobi c ε
  let e : Spec (.of K) ⟶ Jacobian K c := (L.one (𝟙 (Spec (.of K)))).1
  have haj : ε.1 ≫ aj.1 = e := abelJacobi_basepoint c ε
  have hσpoint : ε.1 ≫ σ.1 = ε.1 := congrArg Subtype.val hσ
  let q : SchemeHomOver c (toBase K c) := NeronModelInfra.schemeHomOverComp σ aj
  have hq : NeronModelInfra.schemeHomOverComp ε q = L.one (𝟙 (Spec (.of K))) := by
    apply Subtype.ext
    change ε.1 ≫ (σ.1 ≫ aj.1) = e
    rw [← Category.assoc, hσpoint, haj]
  obtain ⟨φ, hfactor, _⟩ := exists_unique_abelJacobi_factorization c ε (toBase K c) L q hq
  have hφone : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (.of K)))) φ =
      L.one (𝟙 (Spec (.of K))) := by
    apply Subtype.ext
    change e ≫ φ.1 = e
    calc
      e ≫ φ.1 = (ε.1 ≫ aj.1) ≫ φ.1 := congrArg (· ≫ φ.1) haj.symm
      _ = ε.1 ≫ (aj.1 ≫ φ.1) := Category.assoc _ _ _
      _ = ε.1 ≫ q.1 := congrArg (ε.1 ≫ ·) hfactor
      _ = (ε.1 ≫ σ.1) ≫ aj.1 := (Category.assoc _ _ _).symm
      _ = ε.1 ≫ aj.1 := congrArg (· ≫ aj.1) hσpoint
      _ = e := haj
  have hφhom : L.IsHom L φ :=
    ((abelianSchemePropertyBundle K c).preserves_mul_iff_preserves_one
      (abelianSchemePropertyBundle K c) L L φ).mpr hφone
  let p : π₁ᵉᵗ(ε.1) →ₜ* π₁ᵉᵗ(e) := pointedFundamentalGroupHom aj.1 ε.1 e haj
  let a : π₁ᵉᵗ(ε.1) →ₜ* π₁ᵉᵗ(ε.1) :=
    pointedFundamentalGroupHom σ.1 ε.1 ε.1 hσpoint
  have hφpoint : e ≫ φ.1 = e := congrArg Subtype.val hφone
  let b : π₁ᵉᵗ(e) →ₜ* π₁ᵉᵗ(e) :=
    pointedFundamentalGroupHom φ.1 e e hφpoint
  have hpsurj : Function.Surjective p := by
    have hbase (y : Spec (.of K) ⟶ Jacobian K c) (hy : ε.1 ≫ aj.1 = y) :
        Function.Surjective (pointedFundamentalGroupHom aj.1 ε.1 y hy) := by
      subst y
      exact abelJacobi_fundamentalGroupHom_surjective M ε ε.1
    exact hbase e haj
  have hsquare : b.comp p = p.comp a := by
    change (pointedFundamentalGroupHom φ.1 e e hφpoint).comp
      (pointedFundamentalGroupHom aj.1 ε.1 e haj) =
        (pointedFundamentalGroupHom aj.1 ε.1 e haj).comp
          (pointedFundamentalGroupHom σ.1 ε.1 ε.1 hσpoint)
    rw [pointedFundamentalGroupHom_comp aj.1 φ.1 ε.1 e e haj hφpoint,
      pointedFundamentalGroupHom_comp σ.1 aj.1 ε.1 ε.1 e hσpoint haj]
    have hcongr {r s : M.C ⟶ Jacobian K c} (hrs : r = s)
        (hr : ε.1 ≫ r = e) (hs : ε.1 ≫ s = e) :
        pointedFundamentalGroupHom r ε.1 e hr =
          pointedFundamentalGroupHom s ε.1 e hs := by
      subst s
      rfl
    exact hcongr hfactor _ _
  have : IsMulCommutative π₁ᵉᵗ(e) := ⟨⟨L.fundamentalGroup_mul_comm⟩⟩
  have hpa (γ : π₁ᵉᵗ(ε.1)) : p (a γ) = p γ := by
    have hγ : TopologicalAbelianization.mk π₁ᵉᵗ(ε.1) (a γ) =
        TopologicalAbelianization.mk π₁ᵉᵗ(ε.1) γ :=
      DFunLike.congr_fun hAb (TopologicalAbelianization.mk π₁ᵉᵗ(ε.1) γ)
    have hpγ := congrArg (TopologicalAbelianization.lift p) hγ
    simpa only [TopologicalAbelianization.lift_apply_mk] using hpγ
  have hb : b = ContinuousMonoidHom.id π₁ᵉᵗ(e) := by
    apply ContinuousMonoidHom.ext
    intro δ
    obtain ⟨γ, rfl⟩ := hpsurj δ
    exact (DFunLike.congr_fun hsquare γ).trans (hpa γ)
  have hφ : φ = NeronModelInfra.schemeHomOverId (toBase K c) :=
    L.hom_eq_id_of_pointedFundamentalGroupHom_eq_id (toBase K c) hc φ hφhom hb
  have hσaj : σ.1 ≫ aj.1 = aj.1 := by
    have h := hfactor.symm
    rw [hφ] at h
    exact h.trans (Category.comp_id aj.1)
  apply SchemeHomOver.ext_of_forall_algebraicClosure_point_of_isReduced_of_flat
    K (AlgebraicClosure K) σ (NeronModelInfra.schemeHomOverId c)
  intro x
  have hxy : NeronModelInfra.schemeHomOverComp
      (NeronModelInfra.schemeHomOverComp x σ) aj = NeronModelInfra.schemeHomOverComp x aj := by
    apply Subtype.ext
    change (x.1 ≫ σ.1) ≫ aj.1 = x.1 ≫ aj.1
    rw [Category.assoc, hσaj]
  have hx := abelJacobi_geometricPoint_injective_of_genus_pos c ε hg hxy
  change x.1 ≫ σ.1 = x.1 ≫ 𝟙 M.C
  rw [Category.comp_id]
  exact congrArg Subtype.val hx

end JacobianVarieties.Picard.Unpointed
