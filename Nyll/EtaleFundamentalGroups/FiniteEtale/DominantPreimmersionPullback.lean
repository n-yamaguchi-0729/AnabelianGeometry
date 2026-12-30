/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.SchemeTheory.FiniteEtale.DensePullback
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Nyll.EtaleFundamentalGroups.GaloisCovers.ConnectedBaseChange
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Irreducible

/-!
# Finite-etale pullback along dominant preimmersions

A dominant quasi-compact preimmersion from a connected scheme into a normal
integral scheme preserves connected finite-etale covers.
For Galois covers, the point stabilizer criterion for a connected pullback
gives the Galois property and identifies the actual deck group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry

universe u

/-- A dominant preimmersion into an irreducible scheme has irreducible
source. -/
theorem irreducibleSpace_of_isPreimmersion_of_isDominant
    {U X : Scheme.{u}} (f : U ⟶ X)
    [IsPreimmersion f] [IsDominant f] [IrreducibleSpace X] :
    IrreducibleSpace U := by
  apply f.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
  apply Subtype.irreducibleSpace
  rw [← isIrreducible_iff_closure, f.denseRange.closure_range]
  exact IrreducibleSpace.isIrreducible_univ X

namespace FiniteEtale

/-- A dominant quasi-compact preimmersion from a connected scheme into a
normal integral base preserves connectedness of connected
finite-etale covers. -/
theorem pullback_obj_isConnected_of_isPreimmersion_of_isDominant
    {U X : Scheme.{u}}
    [IsIntegral X] [IsNormalIntegral X]
    [ConnectedSpace U]
    (j : U ⟶ X) [hjpre : IsPreimmersion j]
    [hjdom : IsDominant j] [hjqc : QuasiCompact j]
    (W : FiniteEtale X) [IsConnected W] :
    IsConnected ((pullback j).obj W) := by
  let : IsIntegral W.left :=
    EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
  let P : FiniteEtale U := (pullback j).obj W
  let iP : P.left ⟶ W.left := Limits.pullback.fst W.hom j
  let : IsPreimmersion iP := by
    dsimp only [iP]
    exact MorphismProperty.of_isPullback
      (P := (@IsPreimmersion : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback W.hom j).flip hjpre
  let hstd : IsSchemeTheoreticallyDominant j :=
    IsSchemeTheoreticallyDominant.of_isDominant j
  let hflat : Flat W.hom :=
    Etale.iff_flat_and_formallyUnramified.mp W.prop.toEtale |>.1
  let : IsSchemeTheoreticallyDominant iP := by
    dsimp only [iP]
    exact @IsSchemeTheoreticallyDominant.pullbackFst _ _ _
      W.hom j hstd hjqc hflat
  let : QuasiCompact iP := by
    dsimp only [iP]
    exact MorphismProperty.of_isPullback
      (P := (@QuasiCompact : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback W.hom j).flip hjqc
  let : IsDominant iP := inferInstance
  let : IrreducibleSpace P.left :=
    irreducibleSpace_of_isPreimmersion_of_isDominant iP
  let : ConnectedSpace P.left := inferInstance
  exact isConnected_of_connectedSpace_left P

/-- Under the same dense-preimmersion hypotheses, pullback preserves
categorical Galois covers. -/
theorem pullback_obj_isGalois_of_isPreimmersion_of_isDominant
    {U X : Scheme.{u}}
    [IsIntegral X] [IsNormalIntegral X]
    [ConnectedSpace U]
    (j : U ⟶ X) [hjpre : IsPreimmersion j]
    [hjdom : IsDominant j] [hjqc : QuasiCompact j]
    (W : FiniteEtale X) (hW : IsGalois W) :
    IsGalois ((pullback j).obj W) := by
  have : IsGalois W := hW
  have : IsConnected ((pullback j).obj W) :=
    pullback_obj_isConnected_of_isPreimmersion_of_isDominant j W
  exact (EtaleFundamentalGroups.isGalois_pullback_and_bijective_mapAut_of_dominant j W).1

/-- A connected abelian Galois cover remains abelian Galois after pullback
along a dominant quasi-compact preimmersion into a normal integral locally
Noetherian scheme. -/
theorem pullback_obj_aut_isMulCommutative_of_isPreimmersion_of_isDominant
    {U X : Scheme.{u}}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [ConnectedSpace U]
    (j : U ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
    (W : FiniteEtale X) (hW : IsGalois W)
    [IsMulCommutative (Aut W)] :
    let P : FiniteEtale U := (pullback j).obj W
    let hP : IsGalois P :=
      pullback_obj_isGalois_of_isPreimmersion_of_isDominant j W hW
    letI : IsGalois P := hP
    IsMulCommutative (Aut P) := by
  dsimp only
  have : IsGalois W := hW
  have : IsConnected ((pullback j).obj W) :=
    pullback_obj_isConnected_of_isPreimmersion_of_isDominant j W
  have surj :=
    (EtaleFundamentalGroups.isGalois_pullback_and_bijective_mapAut_of_dominant j W).2.surjective
  exact IsMulCommutative.of_comm fun σ τ ↦ by
    obtain ⟨σ₀, rfl⟩ := surj σ
    obtain ⟨τ₀, rfl⟩ := surj τ
    simpa only [map_mul] using
      congrArg ((pullback j).mapAut W) (IsMulCommutative.is_comm.comm σ₀ τ₀)

end FiniteEtale

end AlgebraicGeometry

end
