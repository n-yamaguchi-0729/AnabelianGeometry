/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldSection
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionGeometricRationalPoints
public import Nyll.SchemeTheory.AlgebraicPoints.ConstantClosureEmbedding
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# The geometric criterion on the actual constant-field cover

The selected constant-cover point determines its function-field embedding.
This embedding reconstructs that exact geometric point. Consequently the
restricted section and original quotient inclusion satisfy the geometric
criterion over the finite constant field, on any proper normal
compactification of this actual cover.

The auxiliary embedding of the constant closure is constructed over the
cover's own structural map. No compatibility of a previously selected
constant-closure embedding with the arithmetic fiber comparison is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups NeronModelInfra

namespace AlgebraicGeometry.FiniteEtale

universe u v

/-- Properties of data indexed by the actual geometric point are preserved
by its literal equality transport. The point family can include pointed
group maps, their quotients, and arithmetic sections. -/
theorem geometricPoint_transport_property
    {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    {B : (Spec (.of Ω) ⟶ X) → Sort v}
    (R : ∀ p, B p → Prop)
    {p p' : Spec (.of Ω) ⟶ X} (h : p = p') (b : B p) (hb : R p b) :
    R p' (h ▸ b) := by
  cases h
  exact hb

end AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v

attribute [local instance] isIntegral_left_of_isConnected_finiteEtale
  isNormalIntegral_left_of_isConnected_finiteEtale isLocallyNoetherian_left_finiteEtale

/-- A constant-field base change of the original geometrically connected scheme
is connected as an actual finite-etale cover. -/
theorem constantCover_isConnected
    (k E : Type u) [Field k] [Field E] [Algebra k E]
    {U : Scheme.{u}} (f : U ⟶ Spec (.of k)) [GeometricallyConnected f]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))] :
    IsConnected ((pullback f).obj (originalConstantFieldCover k E)) := by
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : ConnectedSpace ((pullback f).obj (originalConstantFieldCover k E)).left :=
    GeometricallyConnected.geometrically_connectedSpace
      (Spec.map (CommRingCat.ofHom (algebraMap k E)))
      (Limits.pullback.snd (originalConstantFieldCover k E).hom f)
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom f).flip
  exact isConnected_of_connectedSpace_left _

attribute [local instance] constantCover_isConnected

variable (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f] (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]

/-- The original selected constant-cover point supplies the function-field
embedding into the same geometric generic field. -/
@[instance_reducible]
def constantCoverGenericFieldAlgebra :
    Algebra (((pullback f).obj (originalConstantFieldCover k E)).left.functionField) Ω := by
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let g : Over.mk (U.genericExtensionMorphism Ω) ⟶ W.toComma :=
    Over.homMk (arithmeticConstantFieldLift k E κ f (U.genericExtensionMorphism Ω))
      (arithmeticConstantFieldLift_comp k E κ f (U.genericExtensionMorphism Ω))
  exact (finiteEtaleGenericHomFunctionFieldAlgHom W g).toRingHom.toAlgebra

omit [IsSepClosure k κ] [IsSepClosure U.functionField Ω] in
/-- The actual selected generic lift supplies the original scalar tower
through the constant cover's own function field. -/
theorem constantCover_genericField_isScalarTower :
    let W := (pullback f).obj (originalConstantFieldCover k E)
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    IsScalarTower U.functionField W.left.functionField Ω := by
  intro W instFL instLΩ
  let g : Over.mk (U.genericExtensionMorphism Ω) ⟶ W.toComma :=
    Over.homMk (arithmeticConstantFieldLift k E κ f (U.genericExtensionMorphism Ω))
      (arithmeticConstantFieldLift_comp k E κ f (U.genericExtensionMorphism Ω))
  let β := finiteEtaleGenericHomFunctionFieldAlgHom W g
  exact IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm

omit [IsSepClosure k κ] [IsSepClosure U.functionField Ω] in
/-- The chosen field embedding recovers the actual selected lift, literally. -/
theorem constantCover_genericPoint :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    ((pullback f).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω =
      arithmeticConstantFieldLift k E κ f (U.genericExtensionMorphism Ω) := by
  intro instLΩ
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let g : Over.mk (U.genericExtensionMorphism Ω) ⟶ W.toComma :=
    Over.homMk (arithmeticConstantFieldLift k E κ f (U.genericExtensionMorphism Ω))
      (arithmeticConstantFieldLift_comp k E κ f (U.genericExtensionMorphism Ω))
  exact finiteEtaleGenericHomFunctionFieldAlgHom_spec W g

omit [IsSepClosure k κ] [IsSepClosure U.functionField Ω] in
/-- The reconstructed generic lift retains the original map to `U`. -/
theorem constantCover_genericPoint_comp :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    ((pullback f).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω ≫
        ((pullback f).obj (originalConstantFieldCover k E)).hom =
      U.genericExtensionMorphism Ω := by
  intro instLΩ
  exact (congrArg (fun p => p ≫ ((pullback f).obj (originalConstantFieldCover k E)).hom)
    (constantCover_genericPoint k κ Ω f E)).trans
      (arithmeticConstantFieldLift_comp k E κ f (U.genericExtensionMorphism Ω))

omit [IsSepClosure k κ] [IsSepClosure U.functionField Ω] in
/-- Choose one embedding of the prescribed constant closure extending the
actual finite-field coordinate of the canonical generic lift. Its equality
is with that original point, not with an independently specified inclusion. -/
theorem exists_constantCoverGenericClosureEmbedding
    [Algebra k Ω] [IsSepClosure E κ]
    (hbase : U.genericExtensionMorphism Ω ≫ f = Spec.algebraMap k Ω) :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    ∃ a : κ →ₐ[k] Ω,
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.algebraMap E κ =
        ((pullback f).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω ≫
          Limits.pullback.fst (originalConstantFieldCover k E).hom f := by
  intro instLΩ
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let p : SchemeHomOver (Spec.algebraMap k Ω) (Spec.algebraMap k E) :=
    ⟨W.left.genericExtensionMorphism Ω ≫
        Limits.pullback.fst (originalConstantFieldCover k E).hom f, by
      have hsquare : Limits.pullback.fst (originalConstantFieldCover k E).hom f ≫
          Spec.algebraMap k E = W.hom ≫ f := Limits.pullback.condition
      exact (Category.assoc _ _ _).trans
        ((congrArg (W.left.genericExtensionMorphism Ω ≫ ·) hsquare).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ f) (constantCover_genericPoint_comp k κ Ω f E)).trans hbase)))⟩
  exact SchemeTheory.exists_constantClosureEmbedding_over_point k E κ Ω p

omit [IsSepClosure k κ] in
/-- The same ambient field is a separable closure of the actual covering
function field under the original chosen embedding. -/
theorem constantCover_isSepClosure :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    IsSepClosure (((pullback f).obj (originalConstantFieldCover k E)).left.functionField) Ω := by
  intro instLΩ
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let g : Over.mk (U.genericExtensionMorphism Ω) ⟶ W.toComma :=
    Over.homMk (arithmeticConstantFieldLift k E κ f (U.genericExtensionMorphism Ω))
      (arithmeticConstantFieldLift_comp k E κ f (U.genericExtensionMorphism Ω))
  let β := finiteEtaleGenericHomFunctionFieldAlgHom W g
  have : IsScalarTower U.functionField W.left.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm
  exact ⟨IsSepClosure.sep_closed U.functionField,
    Algebra.isSeparable_tower_top_of_isSeparable U.functionField W.left.functionField Ω⟩

variable [Finite k] [IsAlgClosed κ] [FiniteDimensional k E] [IsSepClosure E κ]
  {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  {π : P →ₜ* Gal(κ/k)} {G : OpenSubgroup Gal(κ/k)}
  (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)
  (hπ : ∀ γ, π (ρ γ) = arithmeticFundamentalGroupHom k κ f
    (U.genericExtensionMorphism Ω) γ)
  (hfix : E.fixingSubgroup = G.toSubgroup)
  (e : G ≃ₜ* Gal(κ/E))
  (he : ∀ (σ : G) (x : κ), e σ x = (σ : Gal(κ/k)) x)
  {C : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (cE : C ⟶ Spec (.of E)) [IsProper cE]
  (jE : ((pullback f).obj (originalConstantFieldCover k E)).left ⟶ C)
  [IsOpenImmersion jE] [QuasiCompact jE] [QuasiSeparated jE]
  (hE : jE ≫ cE = Limits.pullback.fst (originalConstantFieldCover k E).hom f)

include hπ hfix he hE in
/-- A section over the open constant subgroup becomes a full section over
its actual finite fixed field, with unchanged image in the original quotient.
For this actual constant cover, geometricity is equivalent to rational points
over `E` in every compactified covering neighborhood. -/
theorem exists_constantField_geometricCriterion :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    let := constantCover_isSepClosure k κ Ω f E
    ∃ e' : G ≃ₜ* Gal(κ/E),
      ∃ ρE : π₁ᵉᵗ(((pullback f).obj
          (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)
          →ₜ* arithmeticPreimage π G,
        (∀ γ, (ρE γ : P) = ρ (pointedFundamentalGroupHom
          ((pullback f).obj (originalConstantFieldCover k E)).hom
          (((pullback f).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)
          (U.genericExtensionMorphism Ω) (constantCover_genericPoint_comp k κ Ω f E) γ)) ∧
        ((s.reparametrizedSection e').hom.toMonoidHom.range).map
          (arithmeticPreimage π G).toSubgroup.subtype = s.hom.toMonoidHom.range ∧
        ((s.reparametrizedSection e').IsGeometric jE Ω ρE ↔
          ∀ H : (s.reparametrizedSection e').Neighborhood,
            Nonempty (SchemeHomOver (𝟙 (Spec (.of E)))
              (((s.reparametrizedSection e').compactificationDiagram cE jE
                (((pullback f).obj
                  (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)
                ρE).obj H).hom)) := by
  intro instLΩ instSep
  have : Finite E := Module.finite_of_finite k
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let p := W.left.genericExtensionMorphism Ω
  let p' := arithmeticConstantFieldLift k E κ f (U.genericExtensionMorphism Ω)
  have hp : p = p' := constantCover_genericPoint k κ Ω f E
  obtain ⟨e', ρ', hinclude, hρ', hrange⟩ := s.exists_constantCover_section_with_original_image
    k κ E f (U.genericExtensionMorphism Ω) ρ hπ hfix e he
  let ρE : π₁ᵉᵗ(p) →ₜ* arithmeticPreimage π G := hp.symm ▸ ρ'
  have hincludeE : ∀ γ, (ρE γ : P) = ρ (pointedFundamentalGroupHom W.hom p
      (U.genericExtensionMorphism Ω) (constantCover_genericPoint_comp k κ Ω f E) γ) := by
    dsimp only [ρE]
    have ht := geometricPoint_transport_property
      (B := fun p₀ : Spec (.of Ω) ⟶ W.left => π₁ᵉᵗ(p₀) →ₜ* arithmeticPreimage π G)
      (R := fun p₀ r => ∀ hc : p₀ ≫ W.hom = U.genericExtensionMorphism Ω,
        ∀ γ : π₁ᵉᵗ(p₀), (r γ : P) =
          ρ (pointedFundamentalGroupHom W.hom p₀ (U.genericExtensionMorphism Ω) hc γ))
      hp.symm ρ' (fun _ => hinclude)
    exact ht (constantCover_genericPoint_comp k κ Ω f E)
  have hρE : ∀ γ, reparametrizedArithmetic π G e' (ρE γ) =
      arithmeticFundamentalGroupHom E κ (jE ≫ cE) p γ := by
    rw [hE]
    dsimp only [ρE]
    exact geometricPoint_transport_property
      (B := fun p₀ : Spec (.of Ω) ⟶ W.left => π₁ᵉᵗ(p₀) →ₜ* arithmeticPreimage π G)
      (R := fun p₀ r => ∀ γ : π₁ᵉᵗ(p₀),
        reparametrizedArithmetic π G e' (r γ) = arithmeticFundamentalGroupHom E κ
          (Limits.pullback.fst (originalConstantFieldCover k E).hom f) p₀ γ)
      hp.symm ρ' hρ'
  let : Algebra E W.left.functionField := stalkAlgebra (jE ≫ cE) (genericPoint W.left)
  let instEΩ : Algebra E Ω :=
    ((algebraMap W.left.functionField Ω).comp (algebraMap E W.left.functionField)).toAlgebra
  let : SMul E Ω := instEΩ.toSMul
  let : SMul E κ := (inferInstance : Algebra E κ).toSMul
  have : IsScalarTower E W.left.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let a : κ →ₐ[E] Ω := IsSepClosed.lift (K := E) (L := κ) (M := Ω)
  let : Algebra κ Ω := a.toRingHom.toAlgebra
  have : IsScalarTower E κ Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  have : IsAlgClosure E κ := ⟨inferInstance, inferInstance⟩
  have hbase : W.left.fromSpecStalk (genericPoint W.left) ≫ (jE ≫ cE) =
      Spec.map (CommRingCat.ofHom (algebraMap E W.left.functionField)) :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (jE ≫ cE) (genericPoint W.left)
  have : CompactSpace (arithmeticPreimage π G) :=
    isCompact_iff_compactSpace.mp (arithmeticPreimage π G).isClosed.isCompact
  have : IsTopologicalGroup (arithmeticPreimage π G) :=
    inferInstanceAs (IsTopologicalGroup (arithmeticPreimage π G).toSubgroup)
  refine ⟨e', ρE, hincludeE, hrange, ?_⟩
  exact (s.reparametrizedSection e').isGeometric_iff_neighborhood_rationalPoints
    cE jE κ Ω hbase ρE hρE

end AnabelianGeometry.FiniteField.ArithmeticSection
