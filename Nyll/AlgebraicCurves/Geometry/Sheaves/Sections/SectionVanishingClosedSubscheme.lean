/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionDifferenceIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan
import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
import StacksFrontier.AlgebraicGeometry.Modules.BasisSectionExtension

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Mathlib.AlgebraicGeometry.Properties

/-! # Full closed-subscheme vanishing detected by coefficient ideals -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.eq_zero_of_zeroSchemeIdeal_eq_bot {X : Scheme.{u}} {M : X.Modules}
    (line : IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (hz : zeroSchemeIdeal s = ⊥) : s = 0 := by
  let Charts := {A : X.affineOpens // ∃ v : Γ(M, A.val), IsFrameOn v A.val}
  apply hom_ext
  intro V
  ext m
  rw [Hom.zero_app]
  refine Stacks.Modules.sections_eq_of_basis M (T := V) (W := fun A : Charts => A.val.val)
    ?_ le_rfl _ _ ?_
  · intro W _ x hx
    obtain ⟨A, mem, sub, ⟨e⟩⟩ := line.exists_restrict_iso hx
    exact ⟨⟨A, exists_isFrameOn_of_pullback_iso_unit A.val
      (((restrictFunctorIsoPullback A.val.ι).app M).symm ≪≫ e)⟩, mem, sub⟩
  rintro ⟨A, v, hv⟩ j
  obtain ⟨a, ha, _⟩ := hv.existsUnique le_rfl le_rfl (s.app A.val (unitSection A.val))
  rw [show (homOfLE (le_refl A.val)).op = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id] at ha
  have coord : s.app A.val (unitSection A.val) = a • v := ha.symm
  have span := line.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul v hv s a coord A le_rfl
  rw [hz, Scheme.IdealSheafData.ideal_bot, show (homOfLE (le_refl A.val)).op = 𝟙 _ from
    Subsingleton.elim _ _, CategoryTheory.Functor.map_id] at span
  have zero : a = 0 := Ideal.span_singleton_eq_bot.mp span.symm
  have nat := NatTrans.naturality_apply s.mapPresheaf (homOfLE j).op m
  change M.presheaf.map (homOfLE j).op (s.app V m) = M.presheaf.map (homOfLE j).op 0
  rw [map_zero]
  refine nat.symm.trans ?_
  change s.app A.val ((𝟙_ X.Modules).presheaf.map (homOfLE j).op m) = 0
  obtain ⟨b, hb⟩ := (smul_unitSection_bijective (U := A.val)).2
    ((𝟙_ X.Modules).presheaf.map (homOfLE j).op m)
  rw [← hb, Hom.app_smul, coord, zero, zero_smul, smul_zero]

variable {X Y : Scheme.{u}} {L : X.Modules}

/-- The zero ideal detects the zero section of an invertible module on an
arbitrary scheme, including schemes with nilpotents. -/
theorem IsInvertible.zeroSchemeIdeal_eq_bot_iff
    (hL : Scheme.Modules.IsInvertible L) (s : 𝟙_ X.Modules ⟶ L) :
    zeroSchemeIdeal s = ⊥ ↔ s = 0 := by
  constructor
  · exact hL.eq_zero_of_zeroSchemeIdeal_eq_bot s
  · rintro rfl
    exact zeroSchemeIdeal_zero

/-- Containment in the original kernel ideal is equivalent to vanishing
after pullback; no reducedness assumption is used. -/
theorem IsInvertible.zeroSchemeIdeal_le_ker_iff_pullback_eq_zero
    (hL : Scheme.Modules.IsInvertible L) (i : Y ⟶ X) (s : 𝟙_ X.Modules ⟶ L) :
    zeroSchemeIdeal s ≤ i.ker ↔ pullbackUnitHom i s = 0 := by
  rw [← Scheme.IdealSheafData.map_bot i,
    Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff,
    hL.comap_zeroSchemeIdeal i s]
  exact (hL.pullback i).zeroSchemeIdeal_eq_bot_iff (pullbackUnitHom i s)

/-- Equal restrictions are detected by containment of the coefficient
difference ideal in the full defining ideal of a closed subscheme. -/
theorem IsInvertible.pullbackSection_eq_iff_zeroSchemeIdeal_sub_le
    (hL : Scheme.Modules.IsInvertible L) (I : X.IdealSheafData)
    (s t : 𝟙_ X.Modules ⟶ L) :
    pullbackUnitHom I.subschemeι s = pullbackUnitHom I.subschemeι t ↔
      zeroSchemeIdeal (s - t) ≤ I := by
  have h := hL.zeroSchemeIdeal_le_ker_iff_pullback_eq_zero I.subschemeι (s - t)
  rw [I.ker_subschemeι, pullbackSection_sub, sub_eq_zero] at h
  exact h.symm

/-- A Cartier zero ideal on an integral nonempty scheme cannot come from
the zero section. -/
theorem ne_zero_of_zeroSchemeIdeal_isInvertible [IsIntegral X]
    (s : 𝟙_ X.Modules ⟶ L) (h : (zeroSchemeIdeal s).IsInvertible) : s ≠ 0 := by
  intro hs
  obtain ⟨U, f, hη, g, hg, hideal⟩ := h (genericPoint X)
  have : Nonempty (X.affineBasicOpen f).val := ⟨⟨genericPoint X, hη⟩⟩
  have hz : (zeroSchemeIdeal s).ideal (X.affineBasicOpen f) = ⊥ := by
    rw [hs, zeroSchemeIdeal_zero]
    rfl
  exact (nonZeroDivisors.ne_zero hg)
    (Ideal.span_singleton_eq_bot.mp (hideal.symm.trans hz))

end AlgebraicGeometry.Scheme.Modules
