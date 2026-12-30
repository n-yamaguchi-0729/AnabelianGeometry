/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverGeometricComponent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverLabels
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Geometrically connected models of the actual arithmetic cover groups -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open ProCGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

section CoverField

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsGalois k κ]
  (G : OpenSubgroup Gal(κ/k))

/-- The literal common finite constant field corresponding to the arithmetic
image of a chosen section. -/
def arithmeticCoverFixedField : IntermediateField k κ :=
  IntermediateField.fixedField (G : Subgroup Gal(κ/k))

/-- The field retains exactly the original open arithmetic labels. -/
theorem arithmeticCoverFixedField_fixingSubgroup :
    (arithmeticCoverFixedField G).fixingSubgroup = (G : Subgroup Gal(κ/k)) :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨G.toSubgroup, G.isClosed⟩

/-- The constant extension from an open subgroup is finite. -/
instance arithmeticCoverFixedField_finiteDimensional :
    FiniteDimensional k (arithmeticCoverFixedField G) :=
  (InfiniteGalois.isOpen_iff_finite (arithmeticCoverFixedField G)).mp (by
    rw [arithmeticCoverFixedField_fixingSubgroup]
    exact G.isOpen)

end CoverField

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [GeometricallyConnected f] [QuasiCompact f] [QuasiSeparated f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

local notation "bE" => Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "X_E" => Limits.pullback bE f
local notation "aE" => Limits.pullback.snd bE f
local notation "qE" => Limits.pullback.fst bE f
local notation "xE" => arithmeticConstantFieldLift k E κ f x
local notation "π" => arithmeticFundamentalGroupHom k κ f x

/-- The open subgroup with arithmetic image the original fixing group has a
geometrically connected pointed model over precisely that finite field stage. -/
theorem exists_geometricallyConnected_pointedCover_over_constantField
    (U : OpenSubgroup π₁ᵉᵗ(x))
    (hU : U.toSubgroup.map (ContinuousMonoidHom.toMonoidHom π) = E.fixingSubgroup) :
    ∃ (W : FiniteEtale X_E) (_ : ConnectedSpace W.left) (y : Spec (.of Ω) ⟶ W.left)
      (_hy : y ≫ W.hom = xE) (hyX : y ≫ W.hom ≫ aE = x)
      (e : π₁ᵉᵗ(y) ≃ₜ* U.toSubgroup),
      (∀ g : π₁ᵉᵗ(y), (e g).val = pointedFundamentalGroupHom (W.hom ≫ aE) y x hyX g) ∧
      ConnectedSpace ↑(Limits.pullback (Spec.algebraMap E κ) (W.hom ≫ qE)) := by
  let : GeometricallyConnected qE := MorphismProperty.of_isPullback
    (P := @GeometricallyConnected) (IsPullback.of_hasPullback bE f).flip
    ‹GeometricallyConnected f›
  let : ConnectedSpace ↑X_E := GeometricallyConnected.connectedSpace_of_subsingleton qE
  let : QuasiCompact qE := MorphismProperty.of_isPullback
    (P := @QuasiCompact) (IsPullback.of_hasPullback bE f).flip ‹QuasiCompact f›
  let : QuasiSeparated qE := MorphismProperty.of_isPullback
    (P := @QuasiSeparated) (IsPullback.of_hasPullback bE f).flip ‹QuasiSeparated f›
  let : CompactSpace ↑X_E := QuasiCompact.compactSpace_of_compactSpace qE
  let : QuasiSeparatedSpace ↑X_E := quasiSeparatedSpace_of_quasiSeparated qE
  have hle : U.toSubgroup ≤ E.fixingSubgroup.comap (ContinuousMonoidHom.toMonoidHom π) :=
    (Subgroup.map_le_iff_le_comap).mp hU.le
  obtain ⟨W, hW, y, hy, hyX, e, he⟩ := exists_pointed_openCover_over_constantField k κ E f x U hle
  let : ConnectedSpace W.left := hW
  let : IsConnected W := isConnected_of_connectedSpace_left W
  let c := arithmeticConstantFieldComparisonOverE k E κ f x
  have hsurj : Function.Surjective (arithmeticFundamentalGroupHom E κ (W.hom ≫ qE) y) := by
    intro σ
    let σ' : Gal(κ/E) := c⁻¹ * σ * c
    have hσ' : σ'.restrictScalars k ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro t ht
      exact σ'.commutes (⟨t, ht⟩ : E)
    have hπ : σ'.restrictScalars k ∈ U.toSubgroup.map (ContinuousMonoidHom.toMonoidHom π) :=
      hU.symm ▸ hσ'
    obtain ⟨g, hg, hγ⟩ := hπ
    obtain ⟨z, hz⟩ := e.surjective ⟨g, hg⟩
    have hp : pointedFundamentalGroupHom (W.hom ≫ aE) y x hyX z = g :=
      (he z).symm.trans (congrArg (fun t : U.toSubgroup => t.val) hz)
    refine ⟨z, restrictScalars_injective_fixedField k E κ ?_⟩
    change (arithmeticFundamentalGroupHom E κ (W.hom ≫ qE) y z).restrictScalars k =
      σ.restrictScalars k
    have hγ' : π g = σ'.restrictScalars k := hγ
    rw [arithmeticCover_constantField_labels k κ E f x W.hom y hy hyX z, hp, hγ']
    change c.restrictScalars k * ((c.restrictScalars k)⁻¹ * σ.restrictScalars k *
      c.restrictScalars k) * (c.restrictScalars k)⁻¹ = σ.restrictScalars k
    group
  let b := Spec.algebraMap E κ
  let : ConnectedSpace ↑(Limits.pullback b qE) :=
    GeometricallyConnected.geometrically_connectedSpace (f := qE) b
      (Limits.pullback.snd b qE) (Limits.pullback.fst b qE) (IsPullback.of_hasPullback b qE).flip
  obtain ⟨z, hz⟩ := exists_geometricPoint_lift_constant E κ qE xE
  have hy' : y ≫ W.hom = z ≫ Limits.pullback.snd b qE := hy.trans hz.symm
  have hconn := connectedSpace_cover_over_algebraicClosure E κ qE z W y hy' hsurj
  exact ⟨W, hW, y, hy, hyX, e, he, hconn⟩

end AlgebraicGeometry.FiniteEtale
