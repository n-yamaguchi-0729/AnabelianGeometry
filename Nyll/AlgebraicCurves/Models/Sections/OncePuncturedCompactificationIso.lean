/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso

/-! # Compactifications with one rational point removed -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

/-- A linear isomorphism of two once-punctured curves extends to a linear
isomorphism of their smooth proper compactifications carrying the first
specified rational point to the second. -/
theorem exists_pointedCompactificationIso_of_oncePuncturedIso
    {K : Type u} [Field K] [IsAlgClosed K] {X Y U V : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [Nonempty U]
    (cX : X ⟶ Spec (.of K)) (cY : Y ⟶ Spec (.of K))
    [IsProper cX] [SmoothOfRelativeDimension 1 cX]
    [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (x : Spec (.of K) ⟶ X) (y : Spec (.of K) ⟶ Y)
    (hx : x ≫ cX = 𝟙 _) (hy : y ≫ cY = 𝟙 _)
    (jX : U ⟶ X) (jY : V ⟶ Y) [IsOpenImmersion jX] [IsOpenImmersion jY]
    (hX : Set.range jX = ({x (IsLocalRing.closedPoint K)} : Set X)ᶜ)
    (hY : Set.range jY = ({y (IsLocalRing.closedPoint K)} : Set Y)ᶜ)
    (e : U ≅ V) (he : e.hom ≫ jY ≫ cY = jX ≫ cX) :
    ∃ E : X ≅ Y, jX ≫ E.hom = e.hom ≫ jY ∧ E.hom ≫ cY = cX ∧ x ≫ E.hom = y := by
  have hsem : e.hom ≫ (jY ≫ cY) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = jX ≫ cX := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
      using he
  obtain ⟨E, hcomm, hE⟩ :=
    exists_semilinear_compactificationIso cX cY jX jY e (RingEquiv.refl K) hsem
  have hbase : E.hom ≫ cY = cX := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
      using hE
  refine ⟨E, hcomm, hbase, ?_⟩
  let z := IsLocalRing.closedPoint K
  have hxout : x z ∉ Set.range jX := by
    rw [hX]
    exact fun h => h rfl
  have hpoint : E.hom (x z) = y z := by
    by_contra hne
    have hmem : E.hom (x z) ∈ Set.range jY := by
      rw [hY]
      exact hne
    obtain ⟨v, hv⟩ := hmem
    apply hxout
    refine ⟨e.inv v, E.hom.homeomorph.injective ?_⟩
    calc
      E.hom (jX (e.inv v)) = jY (e.hom (e.inv v)) :=
        congrArg (fun a : U ⟶ Y => a (e.inv v)) hcomm
      _ = jY v := congrArg jY (congrArg (fun a : V ⟶ V => a v) e.inv_hom_id)
      _ = E.hom (x z) := hv
  have hpointBase : (x ≫ E.hom) ≫ cY = 𝟙 _ := by
    rw [Category.assoc, hbase, hx]
  have hclosed : pointEquivClosedPoint cY ⟨x ≫ E.hom, hpointBase⟩ =
      pointEquivClosedPoint cY ⟨y, hy⟩ := Subtype.ext hpoint
  exact congrArg Subtype.val ((pointEquivClosedPoint cY).injective hclosed)

end AlgebraicGeometry.Scheme
