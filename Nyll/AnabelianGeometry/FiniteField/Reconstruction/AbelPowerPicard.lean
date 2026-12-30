/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPowerMap
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.SectionCoordinates

/-! # Computing the K-points of a matrix of Abel sums -/

@[expose] public noncomputable section

universe u v

open CategoryTheory NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.SchemePower

variable {K : Type u} [Field K] {C J : Scheme.{u}}
  {c : C ⟶ Spec (.of K)} {f : J ⟶ Spec (.of K)}
  {I B : Type*} (X : SchemePower c I) (Y : SchemePower f B)
  {L : Type v} (e : SchemeHomOver (𝟙 (Spec (.of K))) c ≃ L)

/-- Transport the point coordinates on a power by a given equivalence. -/
def coordinates : SchemeHomOver (𝟙 (Spec (.of K))) X.base ≃ (I → L) :=
  (X.points _).trans (Equiv.piCongrRight fun _ => e)

theorem coordinates_apply (x : SchemeHomOver (𝟙 (Spec (.of K))) X.base) (i : I) :
    X.coordinates e x i = e (X.points _ x i) := rfl

variable [Fintype I] (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
  (aj : SchemeHomOver c f) (n : B → I → ℤ)
  {A : Type v} [AddCommGroup A] (a : A ≃+ G.AlgPoints hc K)
  (b : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) f)

/-- Evaluate all rows of the matrix in any additive coordinate system
on the rational points of the target. -/
theorem abelMatrix_value (hb : ∀ u, (b u).val = (RelativeGroupLaw.AlgPoints.toPoint (a u)).val)
    (u : L → A) (hu : ∀ x, (RelativeGroupLaw.AlgPoints.toPoint (a (u (e x)))).val =
      x.val ≫ aj.val) (x : SchemeHomOver (𝟙 (Spec (.of K))) X.base)
    (y : SchemeHomOver (𝟙 (Spec (.of K))) Y.base) :
    x.val ≫ (X.abelMatrix Y G hc aj n).val = y.val ↔
      (fun j => ∑ i, n j i • u (X.coordinates e x i)) = Y.coordinates b.symm y := by
  let z := NeronModelInfra.schemeHomOverComp x (X.abelMatrix Y G hc aj n)
  have h (j : B) : b (∑ i, n j i • u (X.coordinates e x i)) = Y.points _ z j := by
    apply Subtype.ext
    rw [hb, map_sum, Y.points_val]
    simp only [map_zsmul]
    change _ = (x.val ≫ (X.abelMatrix Y G hc aj n).val) ≫ (Y.proj j).val
    rw [Category.assoc]
    have hid : 𝟙 (Spec (.of K)) = Spec.algebraMap K K := by
      change _ = Spec.map (CommRingCat.ofHom (RingHom.id K))
      rw [CommRingCat.ofHom_id, Spec.map_id]
    exact (X.abelMatrix_proj_algPoints Y G hc aj n hid x
      (fun i => a (u (X.coordinates e x i))) (fun i => (hu _).symm) j).symm
  have he : (fun j => ∑ i, n j i • u (X.coordinates e x i)) =
      Y.coordinates b.symm z := by
    funext j
    rw [coordinates_apply, ← h j, Equiv.symm_apply_apply]
  rw [he, (Y.coordinates b.symm).injective.eq_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end AlgebraicGeometry.SchemePower
