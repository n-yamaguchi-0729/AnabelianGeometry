/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Geometry.AlgEquivFunctionFieldIso
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.BoundaryModelTransport
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverHyperbolicity

/-! # Hyperbolicity on a prescribed compactification of a finite étale cover -/

public section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- The compactification constructed by normalization and a second compactification
of the same open curve have the same genus and the same number of punctures. -/
theorem genus_boundary_eq_of_common_open
    {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K L)
    {U : Scheme} [Nonempty U] (j : U ⟶ M.C) (i : U ⟶ N.C)
    [IsOpenImmersion j] [IsOpenImmersion i] (h : j ≫ M.toBase = i ≫ N.toBase) :
    genusFF K F = genusFF K L ∧
      Nat.card (M.openBoundaryPlaces j) = Nat.card (N.openBoundaryPlaces i) := by
  have hs : (Iso.refl U).hom ≫ (i ≫ N.toBase) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = j ≫ M.toBase := by
    simpa only [Iso.refl_hom, Category.id_comp, RingEquiv.toRingHom_refl',
      CommRingCat.ofHom_id, Spec.map_id, Category.comp_id] using h.symm
  obtain ⟨e, he, hb⟩ := Scheme.exists_semilinear_compactificationIso
    M.toBase N.toBase j i (Iso.refl U) (RingEquiv.refl K) hs
  have hc : e.hom ≫ N.toBase = M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id] using hb
  let _ := M.functionFieldAlgebra
  let _ := N.functionFieldAlgebra
  obtain ⟨σ⟩ := nonempty_algEquiv_functionField_of_iso M.toBase N.toBase e hc
  exact ⟨genusFF_eq_of_algEquiv (M.ffAlgEquiv.trans (σ.trans N.ffAlgEquiv.symm)),
    Nat.card_congr (boundaryPlaceEquivOfModelIso M N j i e (Iso.refl U) he.symm)⟩

/-- Riemann–Hurwitz on the actual finite étale cover, with the inequality
transported to the specified proper model. The boundary can be empty. -/
theorem hyperbolic_of_finiteEtale_model
    {K F L : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Field L] [Algebra K F] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K L)
    {X Y : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] (j : X ⟶ M.C) (i : Y ⟶ N.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j] [IsOpenImmersion i]
    (v : Y ⟶ X) [IsFiniteEtale v] (h : v ≫ j ≫ M.toBase = i ≫ N.toBase)
    (hX : 0 < 2 * (genusFF K F : ℤ) - 2 + (Nat.card (M.openBoundaryPlaces j) : ℤ)) :
    0 < 2 * (genusFF K L : ℤ) - 2 + (Nat.card (N.openBoundaryPlaces i) : ℤ) := by
  let W : FiniteEtale X := FiniteEtale.mk v
  have : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace Y)
  have : IsConnected W := FiniteEtale.isConnected_of_connectedSpace_left W
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let cW : W.left ⟶ Spec (.of K) := W.hom ≫ j ≫ M.toBase
  let : Algebra K W.left.functionField := (baseToFunctionField cW).toAlgebra
  have hnum : 0 < 2 * (genusFF K F : ℤ) +
      (M.openBoundaryPlaces_finite j).toFinset.card - 2 := by
    let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨P, d, a, ha, hd, _, hsq, _, hP⟩ :=
    exists_hyperbolic_open_cover_model M j W hnum
  let aY : Y ⟶ P.C := a
  have : IsOpenImmersion aY := ha
  have hbase : aY ≫ P.toBase = i ≫ N.toBase := by
    change a ≫ P.toBase = _
    rw [← hd, ← Category.assoc, hsq, Category.assoc]
    exact h
  obtain ⟨hg, hr⟩ := genus_boundary_eq_of_common_open P N aY i hbase
  let : Fintype (P.openBoundaryPlaces aY) := (P.openBoundaryPlaces_finite aY).fintype
  change 0 < 2 * (genusFF K W.left.functionField : ℤ) +
    (P.openBoundaryPlaces_finite aY).toFinset.card - 2 at hP
  rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card, hg, hr] at hP
  omega

end AnabelianGeometry.GeometricFundamentalGroup
