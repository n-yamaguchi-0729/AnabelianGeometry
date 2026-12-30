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
        (pointedFundamentalGroupHom σ.val ε.val ε.val (congrArg Subtype.val hσ)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(ε.val))) :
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
  let e : Spec (.of K) ⟶ Jacobian K c := (L.one (𝟙 (Spec (.of K)))).val
  have haj : ε.val ≫ aj.val = e := abelJacobi_basepoint c ε
  have hσpoint : ε.val ≫ σ.val = ε.val := congrArg Subtype.val hσ
  let q : SchemeHomOver c (toBase K c) := NeronModelInfra.schemeHomOverComp σ aj
  have hq : NeronModelInfra.schemeHomOverComp ε q = L.one (𝟙 (Spec (.of K))) := by
    apply Subtype.ext
    change ε.val ≫ (σ.val ≫ aj.val) = e
    rw [← Category.assoc, hσpoint, haj]
  obtain ⟨φ, hfactor, _⟩ := exists_unique_abelJacobi_factorization c ε (toBase K c) L q hq
  have hφone : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (.of K)))) φ =
      L.one (𝟙 (Spec (.of K))) := by
    apply Subtype.ext
    change e ≫ φ.val = e
    calc
      e ≫ φ.val = (ε.val ≫ aj.val) ≫ φ.val := congrArg (· ≫ φ.val) haj.symm
      _ = ε.val ≫ (aj.val ≫ φ.val) := Category.assoc _ _ _
      _ = ε.val ≫ q.val := congrArg (ε.val ≫ ·) hfactor
      _ = (ε.val ≫ σ.val) ≫ aj.val := (Category.assoc _ _ _).symm
      _ = ε.val ≫ aj.val := congrArg (· ≫ aj.val) hσpoint
      _ = e := haj
  have hφhom : L.IsHom L φ :=
    ((abelianSchemePropertyBundle K c).preserves_mul_iff_preserves_one
      (abelianSchemePropertyBundle K c) L L φ).mpr hφone
  let p : π₁ᵉᵗ(ε.val) →ₜ* π₁ᵉᵗ(e) := pointedFundamentalGroupHom aj.val ε.val e haj
  let a : π₁ᵉᵗ(ε.val) →ₜ* π₁ᵉᵗ(ε.val) :=
    pointedFundamentalGroupHom σ.val ε.val ε.val hσpoint
  have hφpoint : e ≫ φ.val = e := congrArg Subtype.val hφone
  let b : π₁ᵉᵗ(e) →ₜ* π₁ᵉᵗ(e) :=
    pointedFundamentalGroupHom φ.val e e hφpoint
  have hpsurj : Function.Surjective p := by
    have hbase (y : Spec (.of K) ⟶ Jacobian K c) (hy : ε.val ≫ aj.val = y) :
        Function.Surjective (pointedFundamentalGroupHom aj.val ε.val y hy) := by
      subst y
      exact abelJacobi_fundamentalGroupHom_surjective M ε ε.val
    exact hbase e haj
  have hsquare : b.comp p = p.comp a := by
    change (pointedFundamentalGroupHom φ.val e e hφpoint).comp
      (pointedFundamentalGroupHom aj.val ε.val e haj) =
        (pointedFundamentalGroupHom aj.val ε.val e haj).comp
          (pointedFundamentalGroupHom σ.val ε.val ε.val hσpoint)
    rw [pointedFundamentalGroupHom_comp aj.val φ.val ε.val e e haj hφpoint,
      pointedFundamentalGroupHom_comp σ.val aj.val ε.val ε.val e hσpoint haj]
    have hcongr {r s : M.C ⟶ Jacobian K c} (hrs : r = s)
        (hr : ε.val ≫ r = e) (hs : ε.val ≫ s = e) :
        pointedFundamentalGroupHom r ε.val e hr =
          pointedFundamentalGroupHom s ε.val e hs := by
      subst s
      rfl
    exact hcongr hfactor _ _
  have : IsMulCommutative π₁ᵉᵗ(e) := ⟨⟨L.fundamentalGroup_mul_comm⟩⟩
  have hpa (γ : π₁ᵉᵗ(ε.val)) : p (a γ) = p γ := by
    have hγ : TopologicalAbelianization.mk π₁ᵉᵗ(ε.val) (a γ) =
        TopologicalAbelianization.mk π₁ᵉᵗ(ε.val) γ :=
      DFunLike.congr_fun hAb (TopologicalAbelianization.mk π₁ᵉᵗ(ε.val) γ)
    have hpγ := congrArg (TopologicalAbelianization.lift p) hγ
    simpa only [TopologicalAbelianization.lift_apply_mk] using hpγ
  have hb : b = ContinuousMonoidHom.id π₁ᵉᵗ(e) := by
    apply ContinuousMonoidHom.ext
    intro δ
    obtain ⟨γ, rfl⟩ := hpsurj δ
    exact (DFunLike.congr_fun hsquare γ).trans (hpa γ)
  have hφ : φ = NeronModelInfra.schemeHomOverId (toBase K c) :=
    L.hom_eq_id_of_pointedFundamentalGroupHom_eq_id (toBase K c) hc φ hφhom hb
  have hσaj : σ.val ≫ aj.val = aj.val := by
    have h := hfactor.symm
    rw [hφ] at h
    exact h.trans (Category.comp_id aj.val)
  apply SchemeHomOver.ext_of_forall_algebraicClosure_point_of_isReduced_of_flat
    K (AlgebraicClosure K) σ (NeronModelInfra.schemeHomOverId c)
  intro x
  have hxy : NeronModelInfra.schemeHomOverComp
      (NeronModelInfra.schemeHomOverComp x σ) aj = NeronModelInfra.schemeHomOverComp x aj := by
    apply Subtype.ext
    change (x.val ≫ σ.val) ≫ aj.val = x.val ≫ aj.val
    rw [Category.assoc, hσaj]
  have hx := abelJacobi_geometricPoint_injective_of_genus_pos c ε hg hxy
  change x.val ≫ σ.val = x.val ≫ 𝟙 M.C
  rw [Category.comp_id]
  exact congrArg Subtype.val hx

end JacobianVarieties.Picard.Unpointed
