/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.KernelPointComparison
public import Nyll.AbelianVarieties.Geometry.AffineHopfAlgebra
public import Nyll.AbelianVarieties.Geometry.Torsion.Degree
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra

/-! # Finite flat coordinates of the actual abelian-scheme torsion kernel -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {J : Scheme.{u}}
variable {f : J ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) (hc : G.IsCommutative)

/-- The finite flat coordinate algebra of the actual multiplication kernel
has additive points compatible with the original torsion points over every coefficient algebra. -/
theorem exists_finiteFlatHopf_torsionLevelComparison
    (hA : AbelianSchemePropertyBundle R f) (n : ℕ+) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra R H),
      Module.Finite R H ∧ Module.Flat R H ∧
      ∃ e : ∀ (T : Type u) [CommRing T] [Algebra R T],
        Additive (WithConv (H →ₐ[R] T)) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc T) n,
        ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
          (σ : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
          (e T' (Additive.ofMul (WithConv.toConv (σ.comp φ.ofConv)))).val =
            AlgPoints.map σ (e T (Additive.ofMul φ)).val := by
  let q := G.schemeKerStr n
  have hq := G.isFinite_and_flat_schemeKerStr_of_ne_zero hc hA n n.ne_zero
  let : IsFinite q := hq.1
  let : Flat q := hq.2
  let L := G.schemeKerLaw hc n
  have hL : L.IsCommutative := IsCommutative.schemeKerLaw G hc n
  obtain ⟨H, hRing, hHopf, _, hFlat, _, iso, e, _, hmul, hnat⟩ :=
    exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom L (fun t x y ↦ hL.mul_comm t x y)
  let : CommRing H := hRing
  let : HopfAlgebra R H := hHopf
  have hFin : Module.Finite R H := by
    let : Algebra R Γ(G.schemeKer (n : ℕ), ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop).hom.toAlgebra
    have hFinite := RingHom.finite_algebraMap.mpr
      (inferInstance : Module.Finite R (SchemeTheory.Affine.FiniteScheme.coordinateAlgebra q))
    rw [SchemeTheory.Affine.FiniteScheme.coordinateAlgebra_algebraMap] at hFinite
    let : Module.Finite R Γ(G.schemeKer (n : ℕ), ⊤) := RingHom.finite_algebraMap.mp hFinite
    exact Module.Finite.of_surjective iso.symm.toLinearMap iso.symm.surjective
  let m (T : Type u) [CommRing T] [Algebra R T] :
      Additive (WithConv (H →ₐ[R] T)) ≃+ L.AlgPoints hL T :=
    { toEquiv := (e T).trans AlgPoints.equivPoint.symm
      map_add' := fun x y ↦ AlgPoints.toPoint_injective (hmul T x.toMul y.toMul) }
  let E (T : Type u) [CommRing T] [Algebra R T] :
      Additive (WithConv (H →ₐ[R] T)) ≃+ ProCGroups.torsionLevel (G.AlgPoints hc T) n :=
    (m T).trans (G.torsionLevelEquivKernelAlgPoints hc T n).symm
  have hEq (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)) :
      G.torsionLevelEquivAlgSchemeKerPoints hc T n (E T (Additive.ofMul φ)) = e T φ := by
    have heq := (G.torsionLevelEquivKernelAlgPoints hc T n).apply_symm_apply
      (m T (Additive.ofMul φ))
    exact congrArg AlgPoints.toPoint heq
  refine ⟨H, hRing, hHopf, hFin, hFlat, E, fun T T' _ _ _ _ σ φ ↦ ?_⟩
  let x := E T (Additive.ofMul φ)
  let y : ProCGroups.torsionLevel (G.AlgPoints hc T') n := ⟨AlgPoints.map σ x.val, by
    change (n : ℕ) • AlgPoints.map σ x.val = 0
    have hx : (n : ℕ) • x.val = 0 := x.property
    rw [← map_nsmul, hx, map_zero]⟩
  have hEy : E T' (Additive.ofMul (WithConv.toConv (σ.comp φ.ofConv))) = y := by
    apply (G.torsionLevelEquivAlgSchemeKerPoints hc T' n).injective
    apply Subtype.ext
    rw [hEq, G.torsionLevelEquivAlgSchemeKerPoints_map hc σ n x y rfl]
    change (e T' (WithConv.toConv (σ.comp φ.ofConv))).val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      (G.torsionLevelEquivAlgSchemeKerPoints hc T n (E T (Additive.ofMul φ))).val
    rw [hEq]
    exact hnat T T' σ φ
  exact congrArg Subtype.val hEy

end GoodReductionJacobian.RelativeGroupLaw
