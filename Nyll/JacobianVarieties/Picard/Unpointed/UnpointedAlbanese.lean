/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.AbelJacobi.UnpointedAbelJacobi
public import Nyll.JacobianVarieties.Albanese.AlbaneseFactorizationField
public import Nyll.JacobianVarieties.Albanese.AbelJacobiPointClassUnique
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic

/-! The actual Albanese factorization for the fixed, unpointed Jacobian. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Picard.Unpointed

theorem exists_unique_abelJacobi_factorization
    {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIrreducible c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    {B : Scheme.{u}} (b : B ⟶ Spec (CommRingCat.of K))
    [Smooth b] [IsProper b] [GeometricallyIntegral b]
    (G : RelativeGroupLaw K b) (q : SchemeHomOver c b)
    (hq : NeronModelInfra.schemeHomOverComp ε q = G.one (𝟙 _)) :
    ∃! φ : SchemeHomOver (toBase K c) b, (abelJacobi c ε).val ≫ φ.val = q.val := by
  have : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
  have : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  have : Smooth (toBase K c) := smooth K c
  have : IsProper (toBase K c) := proper K c
  let M : PointedAbelJacobiData c ε := pointedAbelJacobiData c ε
  let e : Jacobian K c ≅ M.designation.P := abelJacobiComparison c ε
  have he : e.hom ≫ M.designation.toBase = toBase K c :=
    pointedComparison_over c ε M.representation
  have hei : e.inv ≫ toBase K c = M.designation.toBase := by
    rw [← he, e.inv_hom_id_assoc]
  have : Smooth M.designation.toBase := by rw [← hei]; infer_instance
  have : IsProper M.designation.toBase := by rw [← hei]; infer_instance
  obtain ⟨aj, -, hclass, hfactor⟩ :=
    JacobianVarieties.Albanese.exists_abelJacobi_factorization_of_field c ε
      M.designation M.representation
  have haj : aj = M.map := abelJacobi_eq_of_geometric_point_class K c ε
    M.designation M.representation (AlgebraicClosure K) aj M.map
    (hclass (AlgebraicClosure K) _) (M.pointClass (AlgebraicClosure K) _)
  obtain ⟨ψ, hψ⟩ := hfactor B b G q hq
  rw [haj] at hψ
  let φ : SchemeHomOver (toBase K c) b :=
    ⟨e.hom ≫ ψ.val, by rw [Category.assoc, ψ.property, he]⟩
  have hφ : (abelJacobi c ε).val ≫ φ.val = q.val := by
    change (abelJacobi c ε).val ≫ e.hom ≫ ψ.val = q.val
    rw [← Category.assoc, abelJacobi_comp_comparison]
    exact hψ
  have : GeometricallyConnected b := GeometricallyIrreducible.geometricallyConnected b
  let hB : AbelianSchemePropertyBundle K b :=
    ⟨⟨inferInstance, inferInstance, b.isConnected_preimage_singleton⟩, ⟨G⟩⟩
  refine ⟨φ, hφ, ?_⟩
  intro φ' hφ'
  exact abelJacobi_factorization_unique c ε b G hB q hq φ' φ hφ' hφ

/-- Restricting along the Abel–Jacobi map identifies the maps preserving
the two origins with the maps taking the chosen point to the target origin.
Neither side requires the morphism to carry a group homomorphism structure. -/
def pointedRestrictionEquiv
    {K : Type u} [Field K] {C B : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIrreducible c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (b : B ⟶ Spec (CommRingCat.of K)) [Smooth b] [IsProper b]
    [GeometricallyIntegral b] (G : RelativeGroupLaw K b) :
    {φ : SchemeHomOver (toBase K c) b //
      NeronModelInfra.schemeHomOverComp ((groupLaw K c).one (𝟙 _)) φ = G.one (𝟙 _)} ≃
    {q : SchemeHomOver c b // NeronModelInfra.schemeHomOverComp ε q = G.one (𝟙 _)} := by
  let restrict (φ : SchemeHomOver (toBase K c) b) :=
    NeronModelInfra.schemeHomOverComp (abelJacobi c ε) φ
  have origin (φ : SchemeHomOver (toBase K c) b) :
      NeronModelInfra.schemeHomOverComp ε (restrict φ) =
        NeronModelInfra.schemeHomOverComp ((groupLaw K c).one (𝟙 _)) φ := by
    apply Subtype.ext
    change ε.val ≫ (abelJacobi c ε).val ≫ φ.val = ((groupLaw K c).one (𝟙 _)).val ≫ φ.val
    rw [← Category.assoc, abelJacobi_basepoint]
  refine Equiv.ofBijective (fun φ => ⟨restrict φ.val, (origin φ.val).trans φ.property⟩) ⟨?_, ?_⟩
  · intro φ ψ h
    have eq : restrict φ.val = restrict ψ.val := congrArg Subtype.val h
    have unique := exists_unique_abelJacobi_factorization c ε b G (restrict ψ.val)
      ((origin ψ.val).trans ψ.property)
    apply Subtype.ext
    exact unique.unique (congrArg Subtype.val eq) rfl
  · intro q
    obtain ⟨φ, hφ, -⟩ := exists_unique_abelJacobi_factorization c ε b G q.val q.property
    have eq : restrict φ = q.val := Subtype.ext hφ
    refine ⟨⟨φ, ?_⟩, Subtype.ext eq⟩
    rw [← origin, eq]
    exact q.property

end JacobianVarieties.Picard.Unpointed
