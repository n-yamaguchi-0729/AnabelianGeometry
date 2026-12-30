module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsoComposition
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroHyperbolicCurve

/-! # Injectivity of the full outer map for hyperbolic genus-zero curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale ProCGroups
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

local instance compactFullOuterArithmeticKernel
    {G Γ : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : G →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The full outer class of an isomorphism over the base field has a
representative preserving the original arithmetic quotient. -/
theorem GenusZeroHyperbolicCurve.exists_markedRepresentative_of_schemeIso
    {k : Type} [Field k] [CharZero k] (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme)
    (I : X.toScheme ≅ Y.toScheme) (hI : I.hom ≫ Y.toBase = X.toBase) :
    let qX := arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x
    let qY := arithmeticFundamentalGroupHom k (AlgebraicClosure k) Y.toBase y
    ∃ e : OverQuotientEquiv qX.toMonoidHom qY.toMonoidHom,
      FullOuterEquiv.mk e.val = FullOuterEquiv.ofSchemeIso x y I := by
  intro qX qY
  obtain ⟨e, ⟨t, ht⟩, hlabel⟩ :=
    exists_arithmetic_groupEquiv_of_schemeIso k (AlgebraicClosure k)
      X.toBase Y.toBase I hI x y
  refine ⟨⟨e, hlabel⟩, ?_⟩
  exact (fullOuterOfSchemeIso_eq_of_fiberComparison x y I e t ht).symm

/-- Two isomorphisms over a finitely generated characteristic-zero field that
induce the same full outer class on the actual arithmetic fundamental groups
are equal. A marked representative of that class determines their common
geometrically pro-2 metabelian realization. -/
theorem GenusZeroHyperbolicCurve.fullOuterOfSchemeIso_injective
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X.toScheme) (y : Spec (.of Λ) ⟶ Y.toScheme) :
    Function.Injective (fun I : {I : X.toScheme ≅ Y.toScheme //
        I.hom ≫ Y.toBase = X.toBase} => FullOuterEquiv.ofSchemeIso x y I.val) := by
  intro I J hIJ
  let qX := arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x
  let qY := arithmeticFundamentalGroupHom k (AlgebraicClosure k) Y.toBase y
  obtain ⟨eMarked, hI⟩ :=
    X.exists_markedRepresentative_of_schemeIso Y x y I.val I.property
  have hJ : FullOuterEquiv.mk eMarked.val = FullOuterEquiv.ofSchemeIso x y J.val :=
    hI.trans hIJ
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CompactSpace qX.toMonoidHom.ker := compactFullOuterArithmeticKernel qX
  let : CompactSpace qY.toMonoidHom.ker := compactFullOuterArithmeticKernel qY
  let e₂ : OverQuotientEquiv (X.metabelianMarking x 2).toMonoidHom
      (Y.metabelianMarking y 2).toMonoidHom := eMarked.proPMetabelian 2 qX qY
  have hRealizesI : X.Realizes Y x y 2 I.val e₂ :=
    ⟨I.property, proPMetabelianOuterOfSchemeIso_eq_mk_of_fullClass k X.toBase Y.toBase
      I.val I.property x y 2 inferInstance eMarked hI⟩
  have hRealizesJ : X.Realizes Y x y 2 J.val e₂ :=
    ⟨J.property, proPMetabelianOuterOfSchemeIso_eq_mk_of_fullClass k X.toBase Y.toBase
      J.val J.property x y 2 inferInstance eMarked hJ⟩
  exact Subtype.ext (X.eq_of_realizes Y x y 2 hRealizesI hRealizesJ)

end AnabelianGeometry.WeightFiltration
