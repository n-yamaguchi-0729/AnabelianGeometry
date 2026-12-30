/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.FiniteType
public import Nyll.SchemeTheory.Descent.IsProperFgSubalgebraProperPullbackSnd
public import Nyll.SchemeTheory.Morphisms.GeometricallyConnectedDescent
import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FibreConnectedComponents.LocalConstancy

/-! # Geometric connectedness of a smooth proper family on a dense base -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicCurves.Geometry.Curves.Proofs
namespace GeometricallyConnected_exists_fg_subalgebra_of_geometricallyConnected_pullback_snd

lemma GeomConnDesc.iff_of_isPullback {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) : P (pullback.snd f g) ↔ P b :=
  property_pullback_snd_iff sq

end GeometricallyConnected_exists_fg_subalgebra_of_geometricallyConnected_pullback_snd
end AlgebraicCurves.Geometry.Curves.Proofs

namespace AlgebraicGeometry.GeometricallyConnected

private theorem connected_iff_card (T : Type*) [TopologicalSpace T] :
    ConnectedSpace T ↔ Nat.card (ConnectedComponents T) = 1 := by
  rw [Nat.card_eq_one_iff_unique, ConnectedComponents.nonempty_iff_nonempty]
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨unique, ⟨x⟩⟩
  exact connectedSpace_iff_connectedComponent.mpr ⟨x, Set.eq_univ_of_forall fun y =>
    ConnectedComponents.coe_eq_coe'.mp (unique.elim y x)⟩

/-- The singleton component count cuts out a closed locus, including when some
fibres are empty. Local constancy comes from Stacks Tag 0E0N. -/
theorem isClosed_connectedFiberLocus {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [Smooth f] :
    IsClosed {s : S | GeometricallyConnected (f.fiberToSpecResidueField s)} := by
  have lc := isLocallyConstant_numGeometricConnectedComponents f
    (fun _ _ _ s => isReduced_of_smooth_of_isAffine (pullback.snd f s))
  have locus : {s : S | GeometricallyConnected (f.fiberToSpecResidueField s)} =
      {s : S | (ENat.toNat ∘ numGeometricConnectedComponents f) s = 1} := by
    ext s
    let K := SeparableClosure (S.residueField s)
    have test := (geometricallyConnected_iff_baseChange_fieldExtension
      (S.residueField s) K (f.fiberToSpecResidueField s)).trans
        (geometricallyConnected_iff_connectedSpace K _)
    change GeometricallyConnected (f.fiberToSpecResidueField s) ↔
      (ENat.card (_root_.ConnectedComponents (geometricFiber f s K))).toNat = 1
    rw [ENat.toNat_card]
    exact test.trans (connected_iff_card _)
  rw [locus]
  exact (lc.comp ENat.toNat).isClosed_fiber 1

theorem of_dense_base_change {X S T : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f]
    (g : T ⟶ S) (dense : DenseRange g) [gc : GeometricallyConnected (pullback.snd f g)] :
    GeometricallyConnected f := by
  have sub : Set.range g ⊆ {s : S | GeometricallyConnected (f.fiberToSpecResidueField s)} := by
    rintro _ ⟨t, rfl⟩
    change t ∈ g ⁻¹' {s : S | GeometricallyConnected (f.fiberToSpecResidueField s)}
    rw [← geometricallyConnected_fiber_locus_pullback]
    exact (iff_geometricallyConnected_fiber _).mp gc t
  exact (iff_geometricallyConnected_fiber f).mpr fun s =>
    closure_minimal sub (isClosed_connectedFiberLocus f) (dense s)

theorem of_injective_coefficient_baseChange
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (hinj : Function.Injective (algebraMap R A))
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Smooth f]
    [GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A))))] :
    GeometricallyConnected f := by
  exact of_dense_base_change f _ (Scheme.Hom.affineSpecMap_denseRange_of_injective _ hinj)

theorem exists_fg_subalgebra_of_geometricallyConnected_pullback_snd
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [IsProper f] [Smooth f]
    [GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))]
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap A₀ ↥T)))) := by
  let T := Algebra.adjoin A₀ (s : Set A)
  refine ⟨T, Subalgebra.fg_adjoin_finset s, Algebra.subset_adjoin, ?_⟩
  let i := Spec.map (CommRingCat.ofHom (algebraMap A₀ T))
  let j := Spec.map (CommRingCat.ofHom (algebraMap T A))
  have factor : j ≫ i = Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) := by
    unfold j i
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have : MorphismProperty.RespectsIso (@GeometricallyConnected : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : GeometricallyConnected (pullback.snd (pullback.snd f i) j) := by
    have square := (IsPullback.of_hasPullback (pullback.snd f i) j).paste_horiz
      (IsPullback.of_hasPullback f i)
    apply (property_pullback_snd_iff (P := @GeometricallyConnected) square).mp
    rw [factor]
    infer_instance
  exact of_injective_coefficient_baseChange (A := A) (R := T) Subtype.val_injective
    (pullback.snd f i)

end AlgebraicGeometry.GeometricallyConnected
