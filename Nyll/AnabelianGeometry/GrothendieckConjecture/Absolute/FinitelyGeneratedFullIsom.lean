/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.FullSemilinear
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FinitelyGenerated.FullCurveIsom
public import Nyll.SchemeTheory.FunctionFields.GeometricallyConnectedOpen
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Absolute full étale Isom over finitely generated fields of characteristic zero

The field map is recovered from the arithmetic quotient. For each possible
field identification the full relative theorem applies to the same target
curve with its structure map changed. The two geometric points are arbitrary.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.PreGaloisCategory
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.Absolute

variable (k l : Type) [Field k] [Field l] [CharZero k] [CharZero l]
    [Field.FG k] [Field.FG l] {C D X Y : Scheme}
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of l))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k (AlgebraicClosure k) c j) : ℤ))
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

/-- **Absolute full Isom.** The natural map from semilinear curve isomorphisms
to outer isomorphisms of the full étale fundamental groups is a bijection.
It suffices that the source be hyperbolic. The identity immersions give
the proper case, and the once-punctured elliptic case is included. -/
@[expose]
noncomputable def finitelyGeneratedFullIsomEquiv :
    SemilinearIso (j ≫ c) (i ≫ d) ≃ FullOuterEquiv π₁ᵉᵗ(x) π₁ᵉᵗ(y) := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton d
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_open_point j c x
  let : IsIntegral Y := GeometricallyIntegral.isIntegral_of_open_point i d y
  let : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
  let : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
  let : IsNoetherian X := LocallyOfFiniteType.isNoetherian j
  let : IsNoetherian Y := LocallyOfFiniteType.isNoetherian i
  let f := j ≫ c
  let g := i ≫ d
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion j c
  let : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion i d
  let : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
  let : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
  let : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 i d
  refine Equiv.ofBijective _ (fullSemilinear_bijective f g x y ?_)
  intro r
  let d' := changeField r d
  let g' := i ≫ d'
  let : GeometricallyIntegral g' := GeometricallyIntegral.comp_of_isOpenImmersion i d'
  let hg' : GeometricallyConnected g' := GeometricallyIrreducible.geometricallyConnected g'
  exact ⟨g', hg', SeparableClosure X.functionField, SeparableClosure Y.functionField,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fullCurvePoint k c j, fullCurvePoint k d' i, changeField_comp r d i,
    finitelyGeneratedFullIsom_bijective k c d' j i hHyper⟩

/-- The forward map sends the given scheme isomorphism to its usual outer class. -/
@[simp]
theorem finitelyGeneratedFullIsomEquiv_apply (a : SemilinearIso (j ≫ c) (i ≫ d)) :
    finitelyGeneratedFullIsomEquiv k l c d j i hHyper x y a =
      (let _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_open_point j c x
       let _ : IsIntegral Y := GeometricallyIntegral.isIntegral_of_open_point i d y
       FullOuterEquiv.ofSchemeIso x y a.val.2) := rfl

include hHyper in
/-- Every specified continuous isomorphism is realized by a unique pair of
a field isomorphism and a curve isomorphism over it. Choosing a path realizes
the specified representative on every element of the full fundamental group. -/
theorem finitelyGeneratedFullReconstruction (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) :
    ∃! a : SemilinearIso (j ≫ c) (i ≫ d),
      ∃ t : fiber (x ≫ a.val.2.hom) ≅ fiber y,
        ∀ z, e z = continuousConjAut t (fundamentalGroupHom a.val.2.hom x z) := by
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_open_point j c x
  let : IsIntegral Y := GeometricallyIntegral.isIntegral_of_open_point i d y
  let F := finitelyGeneratedFullIsomEquiv k l c d j i hHyper x y
  have h (a : SemilinearIso (j ≫ c) (i ≫ d)) :
      F a = FullOuterEquiv.mk e ↔
        ∃ t : fiber (x ≫ a.val.2.hom) ≅ fiber y,
          ∀ z, e z = continuousConjAut t (fundamentalGroupHom a.val.2.hom x z) :=
    FullOuterEquiv.ofSchemeIso_eq_mk_iff_exists_path x y a.val.2 e
  refine ⟨F.symm (FullOuterEquiv.mk e), (h _).mp (F.apply_symm_apply _), fun a ha ↦ ?_⟩
  exact F.injective (((h a).mpr ha).trans (F.apply_symm_apply _).symm)

end AnabelianGeometry.Absolute
