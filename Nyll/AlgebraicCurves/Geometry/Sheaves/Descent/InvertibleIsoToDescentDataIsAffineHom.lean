/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.CategoryTheory.PseudofunctorDescentDataIsoToDescentDataObj
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleIsoToDescentDataIsAffine
public import Nyll.SchemeTheory.Modules.Descent.IsStackForOpenCover
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleToDescentDataMapBijective

/-! # Recognizing an invertible fpqc descent on the base -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- Rank one is checked on the base only after forming the descended module. -/
theorem reflectLine {Y Y' : Scheme.{u}} (q : Y' ⟶ Y)
    [IsAffineHom q] [Flat q] [Surjective q] (M : Y.Modules) [M.IsQuasicoherent]
    (line : IsInvertible ((pullback q).obj M)) : IsInvertible M := by
  apply (isLocallyFreeOfRank_one_iff_isInvertible M).mp
  apply IsLocallyFreeOfRank.of_forall_exists_opens
  intro y
  obtain ⟨U, aff, hy, _⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := ⊤) trivial
  refine ⟨U, hy, (isLocallyFreeOfRank_one_iff_isInvertible _).mpr ?_⟩
  let a := Limits.pullback.fst q U.ι
  let b := Limits.pullback.snd q U.ι
  have : IsAffine U.toScheme := aff
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom b :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback q U.ι) inferInstance
  have : ((pullback U.ι).obj M).IsQuasicoherent := isQuasicoherent_pullback U.ι M
  apply reflectLineAffine b
  let comparison : (pullback a).obj ((pullback q).obj M) ≅
      (pullback b).obj ((pullback U.ι).obj M) :=
    (pullbackComp a q).app M ≪≫
      pullbackAlongFactorizationIso _ b U.ι (show a ≫ q =
        b ≫ U.ι from Limits.pullback.condition).symm M
  exact transportLine comparison (line.pullback a)

namespace IsInvertible

theorem exists_iso_toDescentData_of_isAffineHom_of_flat_of_surjective
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q]
    (D : ((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).DescentData (fun _ : Unit
      => q))
    (hD : ∀ i, Scheme.Modules.IsInvertible (D.obj i)) :
    ∃ L : Y.Modules, Scheme.Modules.IsInvertible L ∧
      Nonempty ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).obj L ≅ D) := by
  obtain ⟨M, qc, line, e⟩ := descendQuasicoherentLine q D hD
  have : M.IsQuasicoherent := qc
  exact ⟨M, reflectLine q M line, e⟩

end IsInvertible

end AlgebraicGeometry.Scheme.Modules
