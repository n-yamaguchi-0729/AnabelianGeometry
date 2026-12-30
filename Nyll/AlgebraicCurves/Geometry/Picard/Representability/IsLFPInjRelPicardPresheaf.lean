/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoPullbackIsoPullback
public import Nyll.SchemeTheory.Descent.FGSubalgebra
public import Nyll.SchemeTheory.Modules.Quasicoherent.IsoFromTildeGammaPushforward

/-! # Detecting equality in the relative Picard functor at a finite stage -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace AlgebraicGeometry.RelPicard.LFP

open Scheme.TwoAffineOpenCover

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- Inclusion of one finitely generated subalgebra into a larger one. -/
abbrev transition (i j : FGSubalgebra R A) (h : i ≤ j) : ↥i.val →+* ↥j.val :=
  (Subalgebra.inclusion (show i.val ≤ j.val from h)).toRingHom

/-- Inclusion of a stage into the ambient algebra. -/
abbrev inclusionAt (i : FGSubalgebra R A) : ↥i.val →+* A := i.val.val.toRingHom

scoped instance stageSystem : DirectedSystem (fun i : FGSubalgebra R A => ↥i.val)
    (fun i j h => ⇑(transition R A i j h)) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

theorem stagesExhaust : StagePresentation (fun i j h => ⇑(transition R A i j h))
    (fun i => ⇑(inclusionAt R A i)) where
  commutes _ _ _ _ := rfl
  covers x := by
    obtain ⟨i, hi⟩ := FGSubalgebra.exhaustive R A x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  detects i x y eq := ⟨i, le_rfl, Subtype.ext eq⟩

theorem qcqs {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (f : X ⟶ Spec (CommRingCat.of R)) :
    QuasiCompact f ∧ QuasiSeparated f := by
  constructor
  · apply (quasiCompact_iff_compactSpace f).mpr
    apply isCompact_univ_iff.mp
    change IsCompact ((⊤ : X.Opens) : Set X)
    rw [← 𝒱.sup_eq_top, TopologicalSpace.Opens.coe_sup]
    exact 𝒱.isAffineOpen_U0.isCompact.union 𝒱.isAffineOpen_U1.isCompact
  · exact (quasiSeparated_iff_quasiSeparatedSpace f).mpr
      (Scheme.Modules.quasiSeparatedSpace_of_two_affine_opens 𝒱.isAffineOpen_U0
        𝒱.isAffineOpen_U1 𝒱.sup_eq_top 𝒱.isAffineOpen_inf)

theorem transportIso {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ X} {h : Y ⟶ Z}
    (w : g ≫ f = h) {L N : Z.Modules}
    (e : Nonempty ((Scheme.Modules.pullback f).obj L ≅ (Scheme.Modules.pullback f).obj N)) :
    Nonempty ((Scheme.Modules.pullback h).obj L ≅ (Scheme.Modules.pullback h).obj N) := by
  subst h
  obtain ⟨i⟩ := e
  exact ⟨((Scheme.Modules.pullbackComp g f).app L).symm ≪≫
    (Scheme.Modules.pullback g).mapIso i ≪≫ (Scheme.Modules.pullbackComp g f).app N⟩

theorem exists_fg_le_nonempty_iso_pullbackAlong
    (R : Type u) [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec
      (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (A : Type u) [CommRing A] [Algebra R A] (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (M M' : RigidifiedLineBundle c ε (specMap R A₀))
    (h : Nonempty ((M.pullbackAlong (stageHom R A₀.val)).L ≅ (M'.pullbackAlong
      (stageHom R A₀.val)).L)) :
    ∃ (A₁ : Subalgebra R A) (_ : A₁.FG) (hle : A₀ ≤ A₁),
      Nonempty ((M.pullbackAlong (stageHom R (Subalgebra.inclusion hle))).L ≅
        (M'.pullbackAlong (stageHom R (Subalgebra.inclusion hle))).L) := by
  let i : FGSubalgebra R A := ⟨A₀, hA₀⟩
  let p := pullback.snd c (specMap R ↥A₀)
  obtain ⟨hc, hs⟩ := qcqs ↥A₀ (𝒱.pullback c ↥A₀) p
  have e := transportIso (isPullback_baseChangeSnd c (stageHom R A₀.val)).isoPullback_inv_fst
    (L := M.L) (N := M'.L) h
  obtain ⟨j, hij, ej⟩ :=
    Scheme.Modules.exists_nonempty_iso_pullback_of_nonempty_iso_pullback_of_isDirectLimit
      (transition R A) (inclusionAt R A) (stagesExhaust R A) i p M.L M'.L
      M.isInvertible M'.isInvertible e
  have hle : A₀ ≤ j.val := hij
  exact ⟨j.val, j.property, hle, transportIso
    (isPullback_baseChangeSnd c (stageHom R (Subalgebra.inclusion hle))).isoPullback_hom_fst ej⟩

end AlgebraicGeometry.RelPicard.LFP

namespace AlgebraicGeometry.RelPicard

theorem isLFPInj_relPicardPresheaf
    (R : Type u) [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec
      (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    AffineLimit.IsLFPInj (relPicardPresheaf c ε) := by
  intro A _ _ B hB x y h
  obtain ⟨M, rfl⟩ := Quotient.exists_rep x
  obtain ⟨N, rfl⟩ := Quotient.exists_rep y
  obtain ⟨D, hD, hBD, e⟩ := LFP.exists_fg_le_nonempty_iso_pullbackAlong R 𝒱 c ε A B hB M N
    (Quotient.exact (s := RigidifiedLineBundle.setoid (c := c) (ε := ε) _) h)
  exact ⟨D, hD, hBD, Quotient.sound e⟩

end AlgebraicGeometry.RelPicard
