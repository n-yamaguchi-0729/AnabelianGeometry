/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryAction
public import Nyll.AlgebraicCurves.Models.ConstantExtension.SemilinearAutBaseAutEqPointPlaceEqSmul
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Literal geometric boundary points and their model places -/

@[expose] public section

universe u

noncomputable section

open AlgebraicCurve AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AnabelianGeometry.FiniteField

variable {k κ F : Type u} [Field k] [Field κ] [Field F] [Algebra k κ] [Algebra κ F]
  {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) (M : CurveModel κ F)
  (eC : M.C ≅ pullback c (Spec.algebraMap k κ))
  (heC : eC.hom ≫ pullback.snd c (Spec.algebraMap k κ) = M.toBase)

local notation "b" => Spec.algebraMap k κ
local notation "pr" => eC.hom ≫ pullback.fst c b

include heC in
private theorem boundaryProjection_over : pr ≫ c = M.toBase ≫ b := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, heC]

include heC in
/-- Projecting a rational section preserves its original coefficient map. -/
theorem boundarySectionProjection_property
    (q : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase) : (q.val ≫ pr) ≫ c = b := by
  rw [Category.assoc, boundaryProjection_over c M eC heC, ← Category.assoc,
    q.property, Category.id_comp]

/-- A geometric point of the arithmetic proper curve is the same rational
section of its marked compactification over the original constant closure. -/
noncomputable def geometricBoundarySectionEquiv :
    SchemeHomOver b c ≃ SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase where
  toFun p := ⟨pullback.lift p.val (𝟙 _) (p.property.trans (Category.id_comp b).symm) ≫
    eC.inv, by
      rw [Category.assoc, ← heC, Iso.inv_hom_id_assoc, pullback.lift_snd]⟩
  invFun q := ⟨q.val ≫ pr, boundarySectionProjection_property c M eC heC q⟩
  left_inv p := by
    apply Subtype.ext
    change (pullback.lift p.val (𝟙 _) (p.property.trans (Category.id_comp b).symm) ≫
      eC.inv) ≫ eC.hom ≫ pullback.fst c b = p.val
    rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  right_inv q := by
    apply Subtype.ext
    apply (cancel_mono eC.hom).mp
    change (pullback.lift (q.val ≫ pr) (𝟙 _)
      ((boundarySectionProjection_property c M eC heC q).trans (Category.id_comp b).symm) ≫
      eC.inv) ≫ eC.hom = q.val ≫ eC.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc, heC, q.property]

/-- The corresponding rational section projects to the same original point. -/
theorem geometricBoundarySectionEquiv_project (p : SchemeHomOver b c) :
    (geometricBoundarySectionEquiv c M eC heC p).val ≫ pr = p.val :=
  congrArg Subtype.val ((geometricBoundarySectionEquiv c M eC heC).left_inv p)

variable [IsAlgClosed κ] {U X : Scheme.{u}}

/-- The original geometric cusp point corresponds to the place whose
rational section is its literal pullback to the chosen model. -/
noncomputable def geometricBoundaryPointEquiv_openBoundaryPlaces
    (he : eC.hom ≫ pullback.snd c b = M.toBase) (i : U ⟶ C) (j : X ⟶ M.C)
    (hboundary : Set.range j = pr ⁻¹' Set.range i) :
    GeometricBoundaryPoint k κ c i ≃ M.openBoundaryPlaces j := by
  let E := geometricBoundarySectionEquiv c M eC he
  let e : SchemeHomOver b c ≃ Place κ F := E.trans M.pointEquivPlace
  have h (p : SchemeHomOver b c) : p.val (IsLocalRing.closedPoint κ) ∉ Set.range i ↔
      (M.placeEquiv.symm (e p)).val ∉ Set.range j := by
    let q := E p
    have hc : (M.placeEquiv.symm (e p)).val = q.val (IsLocalRing.closedPoint κ) := by
      change (M.placeEquiv.symm (M.placeEquiv (pointEquivClosedPoint M.toBase q))).val = _
      exact congrArg Subtype.val (M.placeEquiv.symm_apply_apply (pointEquivClosedPoint M.toBase q))
    rw [hc, hboundary]
    change _ ↔ (q.val ≫ pr) (IsLocalRing.closedPoint κ) ∉ Set.range i
    exact iff_of_eq (congrArg (fun m : Spec (.of κ) ⟶ C =>
      m (IsLocalRing.closedPoint κ) ∉ Set.range i)
      (geometricBoundarySectionEquiv_project c M eC he p).symm)
  exact e.subtypeEquiv h

/-- The original Galois action on the boundary point agrees with the
semilinear action on its actual place. -/
theorem geometricBoundaryPointEquiv_place_smul
    (he : eC.hom ≫ pullback.snd c b = M.toBase) (i : U ⟶ C) (j : X ⟶ M.C)
    (hboundary : Set.range j = pr ⁻¹' Set.range i)
    (σ : Gal(κ/k)) (θ : M.C ≅ M.C) (g : SemilinearAut κ F)
    (hθproj : θ.hom ≫ pr = pr)
    (hθbase : θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    (hpoint : ∀ x y : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase,
      y.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val →
        M.pointEquivPlace y = g • M.pointEquivPlace x) :
    let : MulAction Gal(κ/k) (GeometricBoundaryPoint k κ c i) := geometricBoundaryAction k κ c i
    ∀ s : GeometricBoundaryPoint k κ c i,
      (geometricBoundaryPointEquiv_openBoundaryPlaces c M eC he i j hboundary (σ • s)).val =
        g • ((geometricBoundaryPointEquiv_openBoundaryPlaces c M eC he i j hboundary s).val :
          Place κ F) := by
  intro act s
  let u := geometricBoundarySectionEquiv c M eC he s.val
  let v := geometricBoundarySectionEquiv c M eC he (σ • s).val
  let q := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hs : v.val ≫ θ.hom = q ≫ u.val := by
    apply (cancel_mono eC.hom).mp
    apply pullback.hom_ext
    · simp only [Category.assoc]
      calc
        v.val ≫ θ.hom ≫ pr = v.val ≫ pr := congrArg (v.val ≫ ·) hθproj
        _ = (σ • s).val.val := geometricBoundarySectionEquiv_project c M eC he (σ • s).val
        _ = q ≫ s.val.val := geometricBoundaryAction_smul_val k κ c i σ s
        _ = q ≫ u.val ≫ pr :=
          (congrArg (q ≫ ·) (geometricBoundarySectionEquiv_project c M eC he s.val)).symm
    · simp only [Category.assoc, he]
      calc
        v.val ≫ θ.hom ≫ M.toBase = v.val ≫ M.toBase ≫ q := congrArg (v.val ≫ ·) hθbase
        _ = q := by rw [← Category.assoc, v.property, Category.id_comp]
        _ = q ≫ u.val ≫ M.toBase := by rw [u.property, Category.comp_id]
  exact hpoint u v hs

end AnabelianGeometry.FiniteField
