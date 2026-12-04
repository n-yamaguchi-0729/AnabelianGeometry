/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootFrameChange
public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerFrames
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Comparison with a frame chosen at a punctured boundary chart -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Scheme.Modules TopologicalSpace
open Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer

variable {X : Scheme.{u}} {L : X.Modules} {n : ℕ}

/-- The actual section of the structure sheaf read from a Kummer frame. -/
def kummerFrameRadicand (α : L.tensorPow n ≅ 𝟙_ X.Modules) {U : X.Opens}
    (s : Γ(L, U)) : Γ(X, U) :=
  ofUnitSection U (α.hom.app U (tensorPowSection s n))

theorem kummerFrameRadicand_restrict (α : L.tensorPow n ≅ 𝟙_ X.Modules)
    {U W : X.Opens} (h : W ≤ U) (s : Γ(L, U)) :
    rO h (kummerFrameRadicand α s) =
      kummerFrameRadicand α (L.presheaf.map (homOfLE h).op s) := by
  let j := homOfLE h
  have hNat := ConcreteCategory.congr_hom (α.hom.mapPresheaf.naturality j.op)
    (tensorPowSection s n)
  change α.hom.app W ((L.tensorPow n).presheaf.map j.op (tensorPowSection s n)) =
    (𝟙_ X.Modules).presheaf.map j.op (α.hom.app U (tensorPowSection s n)) at hNat
  change (X.presheaf.map j.op).hom (ofUnitSection U (α.hom.app U (tensorPowSection s n))) =
    ofUnitSection W (α.hom.app W (tensorPowSection (L.presheaf.map j.op s) n))
  rw [← ofUnitSection_map, ← hNat, map_tensorPowSection]

theorem kummerFrameRadicand_smul (α : L.tensorPow n ≅ 𝟙_ X.Modules)
    {U : X.Opens} (b : Γ(X, U)) (s : Γ(L, U)) :
    kummerFrameRadicand α (b • s) = b ^ n * kummerFrameRadicand α s := by
  change ofUnitSection U (α.hom.app U (tensorPowSection (b • s) n)) =
    b ^ n * ofUnitSection U (α.hom.app U (tensorPowSection s n))
  rw [tensorPowSection_smul_monoidalV2, Hom.app_smul, ofUnitSection_smul]

/-- A secondary Kummer frame, for example one coming from a relative
section chart, changes the exact radicand by a unit nth power on the overlap. -/
theorem exists_unit_kummerFrameRadicand_eq_of_overlap
    (α : L.tensorPow n ≅ 𝟙_ X.Modules) {U V W : X.Opens}
    (hU : W ≤ U) (hV : W ≤ V)
    {s : Γ(L, U)} {t : Γ(L, V)} (hs : IsFrameOn s U) (ht : IsFrameOn t V) :
    ∃ b : Γ(X, W)ˣ,
      rO hV (kummerFrameRadicand α t) =
        (b : Γ(X, W)) ^ n * rO hU (kummerFrameRadicand α s) := by
  let sW := L.presheaf.map (homOfLE hU).op s
  let tW := L.presheaf.map (homOfLE hV).op t
  have hsW : IsFrameOn sW W := (hs.map (homOfLE hU)).mono hU
  have htW : IsFrameOn tW W := (ht.map (homOfLE hV)).mono hV
  obtain ⟨b, hb, h⟩ := IsFrameOn.exists_isUnit_smul_eq hsW htW (le_refl W) (le_refl W)
  have hId (z : Γ(L, W)) : L.presheaf.map (homOfLE (le_refl W)).op z = z := by
    rw [Subsingleton.elim (homOfLE (le_refl W)) (𝟙 W), op_id, L.presheaf.map_id]
    rfl
  rw [hId sW, hId tW] at h
  refine ⟨hb.unit, ?_⟩
  rw [hb.unit_spec, kummerFrameRadicand_restrict, kummerFrameRadicand_restrict]
  change kummerFrameRadicand α tW = b ^ n * kummerFrameRadicand α sW
  rw [← h, kummerFrameRadicand_smul]

/-- At the generic point every two nonempty frame charts overlap, and there the
actual equations differ by a unit power. -/
theorem exists_generic_unit_kummerFrameRadicand_eq
    [IsIntegral X] (α : L.tensorPow n ≅ 𝟙_ X.Modules)
    {U V : X.Opens} [Nonempty U] [Nonempty V]
    {s : Γ(L, U)} {t : Γ(L, V)} (hs : IsFrameOn s U) (ht : IsFrameOn t V) :
    ∃ b : X.functionFieldˣ,
      X.germToFunctionField V (kummerFrameRadicand α t) =
        (b : X.functionField) ^ n * X.germToFunctionField U (kummerFrameRadicand α s) := by
  let W := U ⊓ V
  let hU : W ≤ U := inf_le_left
  let hV : W ≤ V := inf_le_right
  let u₀ := Classical.choice (inferInstance : Nonempty U)
  let v₀ := Classical.choice (inferInstance : Nonempty V)
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨u₀.val, Set.mem_univ _, u₀.property⟩
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨v₀.val, Set.mem_univ _, v₀.property⟩
  let g := X.presheaf.germ W (genericPoint X) (show genericPoint X ∈ W from ⟨hηU, hηV⟩)
  obtain ⟨u, hu⟩ := exists_unit_kummerFrameRadicand_eq_of_overlap α hU hV hs ht
  refine ⟨Units.map g.hom.toMonoidHom u, ?_⟩
  have h := congrArg (fun a : Γ(X, W) ↦ g.hom a) hu
  rw [map_mul, map_pow] at h
  change g (X.presheaf.map (homOfLE hV).op (kummerFrameRadicand α t)) =
    g u ^ n * g (X.presheaf.map (homOfLE hU).op (kummerFrameRadicand α s)) at h
  rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at h
  exact h

open Polynomial in
/-- The corresponding native root algebras after any coefficient map out of
the overlap are isomorphic over the new coefficient ring. -/
theorem nonempty_kummerFrameRootIso_of_overlap
    (α : L.tensorPow n ≅ 𝟙_ X.Modules) {U V W : X.Opens}
    (hU : W ≤ U) (hV : W ≤ V)
    {s : Γ(L, U)} {t : Γ(L, V)} (hs : IsFrameOn s U) (ht : IsFrameOn t V)
    {B : Type v} [CommRing B] (f : Γ(X, W) →+* B) :
    let a := f (rO hU (kummerFrameRadicand α s))
    let b := f (rO hV (kummerFrameRadicand α t))
    Nonempty (AdjoinRoot (Polynomial.X ^ n - C b) ≃ₐ[B] AdjoinRoot (Polynomial.X ^ n - C a)) := by
  intro a b
  obtain ⟨u, hu⟩ := exists_unit_kummerFrameRadicand_eq_of_overlap α hU hV hs ht
  exact ⟨kummerChangeFrameAlgEquiv n a b (u.map f.toMonoidHom)
    (kummerFrameCoefficient_map n f _ _ u hu)⟩

end EtaleFundamentalGroups.Kummer
