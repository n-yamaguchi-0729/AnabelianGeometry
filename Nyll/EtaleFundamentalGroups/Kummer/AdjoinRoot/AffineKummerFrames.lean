/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Descent.UnitCocycleTrivializations
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Local frames and radicands of an invertible sheaf with a power trivialization -/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A power trivialization gives an actual affine covering by local frames,
with unit radicands and the same transition coefficients as the frames. -/
theorem exists_affineKummerFrameData {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertible L) (n : ℕ) (α : L.tensorPow n ≅ 𝟙_ X.Modules) :
    ∃ (U : X → X.affineOpens) (s : ∀ i : X, Γ(L, (U i).val))
      (c : UnitCocycle (fun i ↦ (U i).val)) (a : ∀ i : X, Γ(X, (U i).val)ˣ),
      (∀ i : X, i ∈ (U i).val) ∧ (∀ i : X, IsFrameOn (s i) (U i).val) ∧
      (∀ i : X, (a i : Γ(X, (U i).val)) =
        ofUnitSection (U i).val (α.hom.app (U i).val (tensorPowSection (s i) n))) ∧
      (∀ i j : X, L.presheaf.map (homOfLE (inf_le_right : (U i).val ⊓ (U j).val ≤
        (U j).val)).op (s j) =
        c.u i j • L.presheaf.map (homOfLE (inf_le_left : (U i).val ⊓ (U j).val ≤
          (U i).val)).op (s i)) ∧
      ∀ i j : X, rO (inf_le_right : (U i).val ⊓ (U j).val ≤ (U j).val) (a j : Γ(X, (U j).val)) =
        (c.u i j) ^ n * rO (inf_le_left : (U i).val ⊓ (U j).val ≤ (U i).val) (a i : Γ(X,
          (U i).val)) := by
  classical
  have hPoint (x : X) : ∃ (V : X.affineOpens) (t : Γ(L, V.val)), x ∈ V.val ∧ IsFrameOn t V.val := by
    obtain ⟨W, hxW, ⟨τ⟩⟩ := hL.exists_trivialization x
    obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (X := X) hxW
    obtain ⟨t, ht⟩ := exists_isFrameOn_of_pullback_iso_unit W τ
    have hle : V ≤ W := hVW
    let j : V ⟶ W := homOfLE hle
    exact ⟨⟨V, hV⟩, L.presheaf.map j.op t, hxV, (ht.map j).mono hle⟩
  choose U s hx hs using hPoint
  obtain ⟨c, hc⟩ := exists_unitCocycle_map_eq_smul_of_isFrameOn s hs
  let value (V : X.Opens) (t : Γ(L, V)) : Γ(X, V) :=
    ofUnitSection V (α.hom.app V (tensorPowSection t n))
  have hUnit (V : X.Opens) (t : Γ(L, V)) (ht : IsFrameOn t V) : IsUnit (value V t) := by
    let q : Γ(𝟙_ X.Modules, V) := α.hom.app V (tensorPowSection t n)
    have hq : IsFrameOn q V := (ht.tensorPowSection n).map_iso α
    obtain ⟨b, hb⟩ := (hq (le_refl V) (le_refl V)).surjective (unitSection V)
    have hId : (𝟙_ X.Modules).presheaf.map (homOfLE (le_refl V)).op q = q := by
      rw [Subsingleton.elim (homOfLE (le_refl V)) (𝟙 V), op_id,
        (𝟙_ X.Modules).presheaf.map_id]
      rfl
    rw [hId] at hb
    have hmul : b * value V t = 1 := by
      calc
        b * value V t = b * ofUnitSection V q := rfl
        _ = ofUnitSection V (b • q) := (ofUnitSection_smul V b q).symm
        _ = ofUnitSection V (unitSection V) := congrArg (ofUnitSection V) hb
        _ = 1 := rfl
    exact IsUnit.of_mul_eq_one_right b hmul
  let a (i : X) : Γ(X, (U i).val)ˣ := (hUnit (U i).val (s i) (hs i)).unit
  have ha (i : X) : (a i : Γ(X, (U i).val)) = value (U i).val (s i) :=
    (hUnit (U i).val (s i) (hs i)).unit_spec
  have hRestrict {V W : X.Opens} (h : W ≤ V) (t : Γ(L, V)) :
      rO h (value V t) = value W (L.presheaf.map (homOfLE h).op t) := by
    let j := homOfLE h
    have hNat := ConcreteCategory.congr_hom (α.hom.mapPresheaf.naturality j.op)
      (tensorPowSection t n)
    change α.hom.app W ((L.tensorPow n).presheaf.map j.op (tensorPowSection t n)) =
      (𝟙_ X.Modules).presheaf.map j.op (α.hom.app V (tensorPowSection t n)) at hNat
    change (X.presheaf.map j.op).hom (ofUnitSection V (α.hom.app V (tensorPowSection t n))) =
      ofUnitSection W (α.hom.app W (tensorPowSection (L.presheaf.map j.op t) n))
    rw [← ofUnitSection_map, ← hNat, map_tensorPowSection]
  have hScale (V : X.Opens) (b : Γ(X, V)) (t : Γ(L, V)) :
      value V (b • t) = b ^ n * value V t := by
    change ofUnitSection V (α.hom.app V (tensorPowSection (b • t) n)) = _
    rw [tensorPowSection_smul, Hom.app_smul, ofUnitSection_smul]
  refine ⟨U, s, c, a, hx, hs, ha, hc, ?_⟩
  intro i j
  rw [ha j, ha i, hRestrict, hRestrict, hc i j, hScale]

end EtaleFundamentalGroups.Kummer
