/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.HorizontalSignedDivisorProduct
public import Nyll.JacobianVarieties.Kummer.BalancedHorizontalResidues
public import Nyll.AlgebraicCurves.Models.Divisors.HorizontalFibreMultiplicities
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPointLineBundleIsoIdealModuleIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso

/-! # A signed horizontal line root chosen for a prescribed balanced residue vector -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped BigOperators

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

/-- The horizontal signed root can be chosen with any prescribed balanced residues.
The sign accounts for the inverse of the positive Cartier coefficient in the radical. -/
theorem exists_tensorRoot_for_balancedResidueVector
    {R : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {ι : Type u} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (marks : ι → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : R)) (a : ι → ZMod (n : ℕ)) (ha : ∑ i, a i = 0) :
    ∃ l : List (ι × ι),
      let I := (l.map (fun p ↦ (RelEffCartierDiv.ofPoint c (marks p.1).val
        (marks p.1).property).I)).prod
      let J := (l.map (fun p ↦ (RelEffCartierDiv.ofPoint c (marks p.2).val
        (marks p.2).property).I)).prod
      I.IsInvertible ∧ J.IsInvertible ∧
        (∃ L : RigidifiedLineBundle c ε (𝟙 (Spec (.of R))), FibrewiseAlgEquivZero L ∧
          Nonempty (L.L.tensorPow (n : ℕ) ≅ I.invModule ⊗ J.module)) ∧
        ∀ i : ι,
          ((((l.map (fun p ↦ if p.2 = i then (1 : ℕ) else 0)).sum : ℤ) -
            ((l.map (fun p ↦ if p.1 = i then (1 : ℕ) else 0)).sum : ℤ)) : ZMod (n : ℕ)) = a i := by
  have hneg : ∑ i, -a i = 0 := by rw [Finset.sum_neg_distrib, ha, neg_zero]
  obtain ⟨l, hl⟩ := JacobianVarieties.Kummer.exists_pointDifferenceList_of_sum_zero i₀ n
    (fun i ↦ -a i) hneg
  have hroot := h.exists_tensorRoot_horizontalPointProducts (n : ℕ) hn
    (l.map fun p ↦ (marks p.1, marks p.2))
  simp only [List.map_map] at hroot
  obtain ⟨hI, hJ, hL⟩ := hroot
  refine ⟨l, hI, hJ, hL, fun i ↦ ?_⟩
  let f₁ (p : ι × ι) : ℕ := if p.1 = i then 1 else 0
  let f₂ (p : ι × ι) : ℕ := if p.2 = i then 1 else 0
  have hsum (s : List (ι × ι)) :
      ((s.map fun p ↦ (f₁ p : ℤ) - (f₂ p : ℤ)).sum : ℤ) =
        ((s.map f₁).sum : ℤ) - ((s.map f₂).sum : ℤ) := by
    induction s with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero]
    | cons p s ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
      omega
  have hc (p : ι × ι) : ((if p.1 = i then (1 : ℤ) else 0) - (if p.2 = i then 1 else 0)) =
      (f₁ p : ℤ) - (f₂ p : ℤ) := by simp only [f₁, f₂, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  have hv := hl i
  simp only [hc, hsum] at hv
  rw [Int.cast_sub] at hv
  change (((l.map f₂).sum : ℤ) - ((l.map f₁).sum : ℤ) : ZMod (n : ℕ)) = a i
  exact (neg_sub _ _).symm.trans (by rw [hv, neg_neg])

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

namespace AlgebraicGeometry.RelPicard

/-- The relative product of graph ideals on the identity base has literally the
product of geometric graph ideals on any scalar fibre. -/
theorem comap_horizontalPointProduct_geometricFibre
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsSeparated c]
    {k : Type u} [Field k] (e : Spec (.of k) ⟶ Spec (.of R))
    {ι : Type u} (marks : ι → SchemeHomOver (𝟙 (Spec (.of R))) c) (l : List ι) :
    let q : SchemeHomOver e (𝟙 (Spec (.of R))) := ⟨e, Category.comp_id e⟩
    let p (i : ι) := graphOver c (e ≫ (marks i).val)
      (by rw [Category.assoc, (marks i).property, Category.comp_id])
    ((l.map fun i ↦ (RelEffCartierDiv.ofPoint c (marks i).val (marks i).property).I).prod).comap
      (baseChangeSnd c q) = (l.map fun i ↦ (p i).ker).prod := by
  intro q p
  have hi (i : ι) : (RelEffCartierDiv.ofPoint c (marks i).val (marks i).property).I.comap
      (baseChangeSnd c q) = (p i).ker := by
    have h := RelEffCartierDiv.pullbackAlong_ofPoint c (marks i).val (marks i).property q.val
      q.property
    exact congrArg RelEffCartierDiv.I h
  rw [Scheme.IdealSheafData.comap_listProd]
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun i _ => hi i))

/-- Transporting the actual fibre to a curve model over the same field preserves
both the original marked point's rational section and its actual defining ideal. -/
theorem horizontalPointIdeal_comap_fibreIso
    {R k : Type u} [CommRing R] [Field k]
    {C Y : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsSeparated c]
    (e : Spec (.of k) ⟶ Spec (.of R)) (y : Y ⟶ Spec (.of k))
    (φ : Y ≅ pullback c e) (hφ : φ.hom ≫ pullback.snd c e = y)
    (m : SchemeHomOver (𝟙 (Spec (.of R))) c) :
    let q : SchemeHomOver e (𝟙 (Spec (.of R))) := ⟨e, Category.comp_id e⟩
    let p := graphOver c (e ≫ m.val) (by rw [Category.assoc, m.property, Category.comp_id])
    let z := φ.hom ≫ baseChangeSnd c q
    (p ≫ φ.inv) ≫ y = 𝟙 _ ∧ IsClosedImmersion (p ≫ φ.inv) ∧
      (RelEffCartierDiv.ofPoint c m.val m.property).I.comap z = (p ≫ φ.inv).ker ∧
      z ≫ pullback.snd c (𝟙 (Spec (.of R))) = y ≫ e := by
  intro q p z
  have hR : (p ≫ φ.inv) ≫ y = 𝟙 _ := by
    simp only [← hφ, Category.assoc, Iso.inv_hom_id_assoc, p, graphOver_snd]
  have hClosed : IsClosedImmersion (p ≫ φ.inv) := inferInstance
  have hk : (RelEffCartierDiv.ofPoint c m.val m.property).I.comap (baseChangeSnd c q) = p.ker := by
    have h := RelEffCartierDiv.pullbackAlong_ofPoint c m.val m.property q.val q.property
    exact congrArg RelEffCartierDiv.I h
  refine ⟨hR, hClosed, ?_, ?_⟩
  · change (RelEffCartierDiv.ofPoint c m.val m.property).I.comap
      (φ.hom ≫ baseChangeSnd c q) = _
    rw [Scheme.IdealSheafData.comap_comp, hk]
    have heq : p.ker.comap φ.hom = p.ker.map φ.inv := by
      apply le_antisymm
      · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp,
          φ.inv_hom_id, Scheme.IdealSheafData.comap_id]
      · have h := Scheme.IdealSheafData.comap_mono φ.hom
          (Scheme.IdealSheafData.comap_map_le p.ker φ.inv)
        change ((p.ker.map φ.inv).comap φ.inv).comap φ.hom ≤ p.ker.comap φ.hom at h
        rwa [← Scheme.IdealSheafData.comap_comp, φ.hom_inv_id, Scheme.IdealSheafData.comap_id] at h
    rw [heq, Scheme.Hom.ker_comp]
  · change (φ.hom ≫ baseChangeSnd c q) ≫ pullback.snd c (𝟙 (Spec (.of R))) = _
    rw [Category.assoc, baseChangeSnd_snd, ← Category.assoc, hφ]

/-- The actual open fibre pulled from the relative puncture gives the two
commutative squares needed for the signed root and its geometric scalar. -/
theorem puncturedGeometricFibre_cartesianComparisons
    {R k : Type u} [CommRing R] [Field k]
    {C U Y X : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (e : Spec (.of k) ⟶ Spec (.of R)) (y : Y ⟶ Spec (.of k))
    (φ : Y ≅ pullback c e) (hφ : φ.hom ≫ pullback.snd c e = y)
    (q : U ⟶ pullback c (𝟙 (Spec (.of R)))) :
    let q₀ : SchemeHomOver e (𝟙 (Spec (.of R))) := ⟨e, Category.comp_id e⟩
    let z := φ.hom ≫ baseChangeSnd c q₀
    ∀ ψ : X ≅ pullback q z,
      let g := ψ.hom ≫ pullback.fst q z
      let j := ψ.hom ≫ pullback.snd q z
      (g ≫ q = j ≫ z) ∧
        g ≫ (q ≫ pullback.snd c (𝟙 (Spec (.of R)))) = (j ≫ y) ≫ e := by
  intro q₀ z ψ g j
  have h₁ : g ≫ q = j ≫ z :=
    (Category.assoc _ _ _).trans
      ((congrArg (ψ.hom ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  have h₂ : z ≫ pullback.snd c (𝟙 (Spec (.of R))) = y ≫ e := by
    change (φ.hom ≫ baseChangeSnd c q₀) ≫ pullback.snd c (𝟙 (Spec (.of R))) = _
    rw [Category.assoc, baseChangeSnd_snd, ← Category.assoc, hφ]
  exact ⟨h₁, by rw [← Category.assoc g, h₁, Category.assoc, h₂, Category.assoc]; rfl⟩

end AlgebraicGeometry.RelPicard
