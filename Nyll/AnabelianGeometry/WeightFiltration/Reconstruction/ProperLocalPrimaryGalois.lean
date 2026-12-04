/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticExactSequence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFieldBaseChange
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # Local Galois invariance of proper primary specialization -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The original proper primary specialization is invariant under the actual
local arithmetic-primary action. The left and right coefficient-fibre
presentations agree via the literal cartesian field comparison. -/
theorem properCompleteGeometricSpecialization_primary_geometricGaloisAut
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [GeometricallyConnected f]
    {k F K Ωη Ωs : Type u} [Field k] [IsSepClosed k] [Field F] [Field K]
    [Algebra F K] [IsSepClosure F K]
    [Field Ωη] [IsSepClosed Ωη] [Field Ωs]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (ηF : Spec (.of F) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
    (hη : η = Spec.algebraMap F K ≫ ηF)
    (yη : Spec (.of Ωη) ⟶ Limits.pullback f η) (ys : Spec (.of Ωs) ⟶ Limits.pullback f s)
    (t : fiber (yη ≫ pullback.fst f η) ≅ fiber (ys ≫ pullback.fst f s))
    (p : ℕ) [Fact p.Prime] (σ : Gal(K/F)) :
    let fF := pullback.snd f ηF
    let cart := (fieldBaseChangeMap_isPullback f ηF η (algebraMap F K) hη).flip
    let I : Limits.pullback f η ≅ Limits.pullback (Spec.algebraMap F K) fF := cart.isoPullback
    let y := yη ≫ I.hom
    let hy : y ≫ I.inv = yη :=
      (Category.assoc _ _ _).trans
        ((congrArg (yη ≫ ·) I.hom_inv_id).trans (Category.comp_id yη))
    let back := pointedFundamentalGroupHom I.inv y yη hy
    let sp : π₁ᵉᵗ(yη) →ₜ* π₁ᵉᵗ(ys) :=
      properCompleteGeometricSpecializationHom (K := K) (Ωη := Ωη) (Ωs := Ωs)
        R f s ι hs η yη ys t
    let a := AbelianProPQuotient.map p (G := π₁ᵉᵗ(y)) (H := π₁ᵉᵗ(ys)) (sp.comp back)
    let _ : CompactSpace (Limits.pullback f ηF : Scheme.{u}) :=
      QuasiCompact.compactSpace_of_compactSpace fF
    let _ : QuasiSeparatedSpace (Limits.pullback f ηF : Scheme.{u}) :=
      quasiSeparatedSpace_of_quasiSeparated fF
    let _ : ConnectedSpace (Limits.pullback (Spec.algebraMap F K) fF : Scheme.{u}) :=
      GeometricallyConnected.connectedSpace_of_subsingleton (pullback.fst (Spec.algebraMap F K) fF)
    ∀ v : AbelianProPQuotient p (π₁ᵉᵗ(y)),
      a (geometricPrimaryGaloisAut F K fF y p σ v) = a v := by
  intro fF cart I y hy back sp a cpt qs conn v
  let q := fieldBaseChangeMap f ηF η (algebraMap F K) hη
  let : CompactSpace (Limits.pullback f ηF : Scheme.{u}) := cpt
  let : QuasiSeparatedSpace (Limits.pullback f ηF : Scheme.{u}) := qs
  let : ConnectedSpace (Limits.pullback (Spec.algebraMap F K) fF : Scheme.{u}) := conn
  let pr := pullback.snd (Spec.algebraMap F K) fF
  let prT := pullback.fst f ηF
  let prη := pullback.fst f η
  let z := yη ≫ prη
  have hI : I.hom ≫ pr = q := cart.isoPullback_hom_snd
  have hIq : I.inv ≫ q = pr := by
    rw [← hI, ← Category.assoc, I.inv_hom_id, Category.id_comp]
  have hq : q ≫ prT = prη := fieldBaseChangeMap_fst f ηF η (algebraMap F K) hη
  have hm : pr ≫ prT = I.inv ≫ prη := by
    rw [← hq, ← Category.assoc, hIq]
  have hz : (y ≫ pr) ≫ prT = z := by
    change (y ≫ pr) ≫ prT = yη ≫ prη
    rw [Category.assoc, hm, ← Category.assoc, hy]
  let Q := pointedFundamentalGroupHom prT (y ≫ pr) z hz
  have hQ : Q.comp (fundamentalGroupHom pr y) =
      (fundamentalGroupHom prη yη).comp back := by
    have hL := pointedFundamentalGroupHom_comp pr prT y (y ≫ pr) z rfl hz
    have hR := pointedFundamentalGroupHom_comp I.inv prη y yη z hy rfl
    exact hL.trans ((pointedFundamentalGroupHom_eq_of_morphism_eq hm y z _ _).trans hR.symm)
  let π := arithmeticFundamentalGroupHom F K fF (y ≫ pr)
  let T := geometricFundamentalGroupKernelEquiv F K (Limits.pullback f ηF) fF y
  obtain ⟨c, hc⟩ :=
    (arithmetic_exactSequence_of_isSepClosure F K (Limits.pullback f ηF) fF y).2.1 σ
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(y)) v
  let eΓ := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker c (T d)
  let b := T.symm eΓ
  have hb : fundamentalGroupHom pr y b =
      c * fundamentalGroupHom pr y d * c⁻¹ := congrArg Subtype.val (T.apply_symm_apply eΓ)
  have hσ := geometricPrimaryGaloisAut_mk_of_conjugate F K fF y p c d b hb
  rw [hc] at hσ
  change AbelianProPQuotient.map p (sp.comp back)
        (geometricPrimaryGaloisAut F K fF y p σ
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d)) =
      AbelianProPQuotient.map p (sp.comp back) (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d)
  rw [hσ, AbelianProPQuotient.map_apply_mk, AbelianProPQuotient.map_apply_mk]
  let E := fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs ys
  let B := (AbelianProPQuotient.mk p (π₁ᵉᵗ(ys))).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom E.symm).comp
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp Q))
  have hB (r : π₁ᵉᵗ(y)) :
      B (fundamentalGroupHom pr y r) =
        AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (sp (back r)) := by
    exact congrArg
      (fun w => AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (E.symm (continuousConjAut t w)))
      (DFunLike.congr_fun hQ r)
  change AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (sp (back b)) =
    AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (sp (back d))
  rw [← hB b, ← hB d, hb, map_mul, map_mul, map_inv,
    mul_comm (B c) (B (fundamentalGroupHom pr y d)), mul_inv_cancel_right]

end AlgebraicGeometry.FiniteEtale
