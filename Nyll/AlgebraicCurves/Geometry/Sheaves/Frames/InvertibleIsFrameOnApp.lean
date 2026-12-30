/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq

/-! # Frames on the complement of the vanishing locus -/

@[expose] public section

universe u
open CategoryTheory MonoidalCategory Opposite
open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq.ZeroSchemeLoc

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

variable {X : Scheme.{u}} {M : X.Modules}

private theorem frameFromCoordinate (s : 𝟙_ X.Modules ⟶ M) {U W : X.Opens}
    (e : M.restrict U.ι ≅ 𝟙_ (U : Scheme.{u}).Modules) (h : W ≤ U)
    (unit : IsUnit (cX s e.hom h)) :
    Function.Bijective fun r : Γ(X, W) => r • s.app W (toUnitSection W 1) := by
  have inj : Function.Injective (tX e.hom h) := (coordinateEquiv e h).injective
  have bij : Function.Bijective fun r : Γ(X, W) => r * cX s e.hom h :=
    (Units.mulRight unit.unit).bijective
  constructor
  · intro a b eq
    apply bij.injective
    simpa only [tX_smul, tX_sApp] using congrArg (tX e.hom h) eq
  · intro m
    obtain ⟨a, ha⟩ := bij.surjective (tX e.hom h m)
    refine ⟨a, inj ?_⟩
    rw [tX_smul, tX_sApp]
    exact ha

theorem isFrameOn_app_of_disjoint_support_zeroSchemeIdeal (hM : IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (V : X.Opens) (hV : Disjoint (V : Set X) (zeroSchemeIdeal s).support) :
    IsFrameOn (s.app ⊤ (toUnitSection ⊤ 1)) V := by
  intro W _ le
  apply bijective_smul_of_forall_exists_bijective_smul
  intro x hx
  obtain ⟨U, mem, _, ⟨e⟩⟩ := hM.exists_restrict_iso (V := V) (x := x) (le hx)
  let a := coeff s U.val e.hom
  have inside : x ∈ X.basicOpen a := by
    by_contra miss
    apply Set.disjoint_left.mp hV (le hx)
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem mem).mpr
    rw [((hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s).2 U e).1,
      Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    rintro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    exact miss
  refine ⟨_, inside, fun B sub => ?_⟩
  have nat := congrArg (fun f => f (toUnitSection ⊤ 1))
    (s.mapPresheaf.naturality (homOfLE (le_top : B ≤ ⊤)).op)
  simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op, ConcreteCategory.comp_apply,
    unit_map_one] at nat
  rw [← nat]
  apply frameFromCoordinate s e (sub.trans (X.basicOpen_le a))
  have invert : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le a)).op a) :=
    RingedSpace.isUnit_res_basicOpen (X := X.toLocallyRingedSpace.toRingedSpace) a
  have hu := invert.map (X.presheaf.map (homOfLE sub).op).hom
  change IsUnit (X.presheaf.map (homOfLE sub).op
    (X.presheaf.map (homOfLE (X.basicOpen_le a)).op (coeff s U.val e.hom))) at hu
  rw [coeff_eq_cX, map_cX, map_cX] at hu
  exact hu

end AlgebraicGeometry.Scheme.Modules.IsInvertible
