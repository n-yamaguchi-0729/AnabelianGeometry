/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

/-!
Global sections identify with degree-zero Cech cohomology for a two-affine open cover.
The sheaf condition supplies a ring equivalence with the equalizer of chart restrictions.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_TwoAffineOpenCover_toH0_bijective

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
namespace Scheme
open _root_.AlgebraicGeometry.Scheme
namespace TwoAffineOpenCover
open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace SheafCondition

variable (X : Scheme.{u}) (U V : X.Opens)

/-- The ring of pairs of sections agreeing on the intersection of the two opens. -/
abbrev _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.SheafCondition.eqLocus
    : Subring (Γ(X, U) × Γ(X, V)) :=
  RingHom.eqLocus
    ((X.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op).hom.comp (RingHom.fst Γ(X, U) Γ(X, V)))
    ((X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op).hom.comp (RingHom.snd Γ(X, U) Γ(X, V)))

open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.SheafCondition
theorem mem_eqLocus_iff (s : Γ(X, U) × Γ(X, V)) :
    s ∈ eqLocus X U V ↔
      (X.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op).hom s.1
        = (X.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op).hom s.2 :=
  Iff.rfl

/-- Identify global sections with matching sections on the two opens of a cover. -/
def gammaEquiv (h : U ⊔ V = ⊤) : Γ(X, ⊤) ≃+* eqLocus X U V :=
  (X.presheaf.mapIso (eqToIso h).op).commRingCatIsoToRingEquiv.trans
    (X.sheaf.objSupIsoProdEqLocus U V).commRingCatIsoToRingEquiv

theorem gammaEquiv_apply_fst (h : U ⊔ V = ⊤) (a : Γ(X, ⊤)) :
    (gammaEquiv X U V h a).val.1 = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a := by
  change ((X.sheaf.objSupIsoProdEqLocus U V).hom (X.presheaf.map (eqToHom h).op a)).val.1 = _
  rw [X.sheaf.objSupIsoProdEqLocus_hom_fst]
  change (X.presheaf.map (homOfLE le_sup_left : U ⟶ U ⊔ V).op).hom
    ((X.presheaf.map (eqToHom h).op).hom a) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp_eqToHom]

theorem gammaEquiv_apply_snd (h : U ⊔ V = ⊤) (a : Γ(X, ⊤)) :
    (gammaEquiv X U V h a).val.2 = (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom a := by
  change ((X.sheaf.objSupIsoProdEqLocus U V).hom (X.presheaf.map (eqToHom h).op a)).val.2 = _
  rw [X.sheaf.objSupIsoProdEqLocus_hom_snd]
  change (X.presheaf.map (homOfLE le_sup_right : V ⟶ U ⊔ V).op).hom
    ((X.presheaf.map (eqToHom h).op).hom a) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp_eqToHom]

end SheafCondition

open SheafCondition

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)
    (c : X ⟶ Spec (.of R))

theorem toH0_bijective' : letI := algebraOfHom c ⊤; Function.Bijective (𝒱.toH0 c) := by
  let := algebraOfHom c ⊤
  let matching : eqLocus X 𝒱.U0 𝒱.U1 ≃ (𝒱.structureSheafSections c).H0 :=
    Equiv.subtypeEquivRight fun p => (mem_eqLocus_iff X 𝒱.U0 𝒱.U1 p).trans
      (TwoChartCech.Cover.mem_H0_structureSheaf_iff (𝒱.cover c) p).symm
  let e := (gammaEquiv X 𝒱.U0 𝒱.U1 𝒱.sup_eq_top).toEquiv.trans matching
  have he : ⇑(𝒱.toH0 c) = e := by
    funext s
    apply Subtype.ext
    rw [toH0_apply_coe]
    exact Prod.ext (gammaEquiv_apply_fst X _ _ _ s).symm (gammaEquiv_apply_snd X _ _ _ s).symm
  rw [he]
  exact e.bijective

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.toH0_bijective
    {R : Type u} [CommRing R] {X : AlgebraicGeometry.Scheme.{u}}
    (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ AlgebraicGeometry.Spec (.of R)) :
    letI := AlgebraicGeometry.Scheme.TwoAffineOpenCover.algebraOfHom c ⊤
    Function.Bijective (𝒱.toH0 c) :=
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.toH0_bijective' 𝒱 c

end
end AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_TwoAffineOpenCover_toH0_bijective
end ProofImplementation
