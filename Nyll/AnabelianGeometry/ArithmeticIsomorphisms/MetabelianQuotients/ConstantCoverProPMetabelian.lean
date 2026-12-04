module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ArithmeticProPMetabelianPreimage
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology

/-!
# The pro-p metabelian quotient of the actual finite constant cover

The actual pointed inclusion identifies the finite constant-cover group
with the inverse image of the field's fixing group. The already computed
comparison conjugator accounts for its arithmetic marking over the finite
field. Both quotient operations preserve the corrected inclusion on the
original representatives.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.FiniteField.ArithmeticSection

namespace ProCGroups.ProC

universe u v w

variable (p : ℕ) [Fact p.Prime]
  {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {Λ : Type w} [Group Λ] [TopologicalSpace Λ]
  (e : P ≃ₜ* Q) (qP : P →ₜ* Γ) (qQ : Q →ₜ* Λ)
  (i : Γ →ₜ* Λ) (hi : Function.Injective i)
  (he : ∀ x, qQ (e x) = i (qP x))

variable [CompactSpace qP.toMonoidHom.ker] [CompactSpace qQ.toMonoidHom.ker]

include hi he in
/-- The geometric residual kernel is preserved under a marked equivalence with
an injective change of arithmetic labels. -/
theorem arithmeticProPKernel_map_eq_of_baseEmbedding :
    (arithmeticProPKernel p qP.toMonoidHom.ker).map e.toMonoidHom =
      arithmeticProPKernel p qQ.toMonoidHom.ker := by
  have hker : (i.comp qP).toMonoidHom.ker = qP.toMonoidHom.ker :=
    MonoidHom.ker_comp_of_injective qP.toMonoidHom i.toMonoidHom hi
  let d : qP.toMonoidHom.ker ≃ₜ* qQ.toMonoidHom.ker :=
    (subgroupCongrContinuous hker.symm).trans
      (kernelContinuousMulEquiv e (i.comp qP).toMonoidHom qQ.toMonoidHom he)
  let f := ContinuousMonoidHom.toContinuousMonoidHom d
  let g := ContinuousMonoidHom.toContinuousMonoidHom d.symm
  apply le_antisymm
  · rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨d z, map_proCResidualCore_le_of_continuousMonoidHom
      (FiniteGroupClass.pGroup_hereditary p) f ⟨z, hz, rfl⟩, rfl⟩
  · rintro y ⟨z, hz, rfl⟩
    refine ⟨(d.symm z).val, ⟨d.symm z,
      map_proCResidualCore_le_of_continuousMonoidHom
        (FiniteGroupClass.pGroup_hereditary p) g ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
    exact congrArg Subtype.val (d.apply_symm_apply z)

/-- An equivalence respecting arithmetic labels through an injective base map
preserves the geometric pro-p metabelian quotients. -/
noncomputable def arithmeticProPMetabelianCongrOfBaseEmbedding :
    ArithmeticProPMetabelianQuotient p qP ≃ₜ* ArithmeticProPMetabelianQuotient p qQ := by
  let e₀ := QuotientGroup.congrₜ
    (arithmeticProPKernel p qP.toMonoidHom.ker) (arithmeticProPKernel p qQ.toMonoidHom.ker)
    e (arithmeticProPKernel_map_eq_of_baseEmbedding p e qP qQ i hi he)
  let q₀ := arithmeticProPProjection p qP
  let q₁ := arithmeticProPProjection p qQ
  have h₀ (x : ArithmeticProPQuotient p qP.toMonoidHom.ker) :
      q₁ (e₀ x) = (i.comp q₀) x := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticProPKernel p qP.toMonoidHom.ker) x
    exact he z
  exact (arithmeticMetabelianBaseEmbeddingEquiv q₀ i hi).trans
    (arithmeticMetabelianCongr e₀ (i.comp q₀) q₁ h₀)

/-- On quotient classes the equivalence evaluates on the original representative. -/
theorem arithmeticProPMetabelianCongrOfBaseEmbedding_apply_mk (x : P) :
    arithmeticProPMetabelianCongrOfBaseEmbedding p e qP qQ i hi he
        (arithmeticProPMetabelianMk p qP x) =
      arithmeticProPMetabelianMk p qQ (e x) := rfl

/-- The induced equivalence changes the arithmetic label by the specified embedding. -/
theorem arithmeticProPMetabelianCongrOfBaseEmbedding_projection
    (z : ArithmeticProPMetabelianQuotient p qP) :
    arithmeticProPMetabelianProjection p qQ
        (arithmeticProPMetabelianCongrOfBaseEmbedding p e qP qQ i hi he z) =
      i (arithmeticProPMetabelianProjection p qP z) := by
  have hsurj : Function.Surjective (arithmeticProPMetabelianMk p qP) :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  obtain ⟨x, rfl⟩ := hsurj z
  rw [arithmeticProPMetabelianCongrOfBaseEmbedding_apply_mk]
  exact he x

section Cover

local instance compactCoverProjectionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

local instance compactCoverOpenSubgroup
    {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] (H : OpenSubgroup A) : CompactSpace (H : Subgroup A) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- A full covering-group comparison induces the corresponding two-stage
comparison on original representatives and on their arithmetic labels. -/
theorem exists_arithmeticProPMetabelianBasePreimageEquiv_of_cover
    (p : ℕ) [Fact p.Prime]
    {P V : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    {Γ Δ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
    (q : P →ₜ* Γ) (qV : V →ₜ* Δ) (G : OpenSubgroup Γ)
    (r : Δ →ₜ* Γ) (hr : Function.Injective r)
    (e : V ≃ₜ* (G : Subgroup Γ).comap q.toMonoidHom)
    (he : ∀ x, q (e x).val = r (qV x)) :
    ∃ b : ArithmeticProPMetabelianQuotient p qV ≃ₜ*
        (G : Subgroup Γ).comap (arithmeticProPMetabelianProjection p q).toMonoidHom,
      (∀ x, (b (arithmeticProPMetabelianMk p qV x)).val =
        arithmeticProPMetabelianMk p q (e x).val) ∧
      ∀ z, arithmeticProPMetabelianProjection p q (b z).val =
        r (arithmeticProPMetabelianProjection p qV z) := by
  let H := arithmeticProPBasePreimage p q G
  let U := arithmeticProPCoverPreimage p q H
  have hU : (G : Subgroup Γ).comap q.toMonoidHom = U.toSubgroup := by
    ext x
    rfl
  let qU := arithmeticProPCoverBase p q H
  let e₀ : V ≃ₜ* (U : Subgroup P) := e.trans (subgroupCongrContinuous hU)
  have he₀ (x : V) : qU (e₀ x) = r (qV x) := he x
  let b₀ := arithmeticProPMetabelianCongrOfBaseEmbedding p e₀ qV qU r hr he₀
  let b := b₀.trans (arithmeticProPMetabelianBasePreimageEquiv p q G)
  have hmk (x : V) : (b (arithmeticProPMetabelianMk p qV x)).val =
      arithmeticProPMetabelianMk p q (e x).val := by
    change (arithmeticProPMetabelianBasePreimageEquiv p q G
      (b₀ (arithmeticProPMetabelianMk p qV x))).val = _
    rw [show b₀ (arithmeticProPMetabelianMk p qV x) =
      arithmeticProPMetabelianMk p qU (e₀ x) from
      arithmeticProPMetabelianCongrOfBaseEmbedding_apply_mk p e₀ qV qU r hr he₀ x]
    exact arithmeticProPMetabelianBasePreimageEquiv_apply_mk p q G (e₀ x)
  refine ⟨b, hmk, ?_⟩
  intro z
  have hsurj : Function.Surjective (arithmeticProPMetabelianMk p qV) :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  obtain ⟨x, rfl⟩ := hsurj z
  rw [hmk]
  exact he x

end Cover

end ProCGroups.ProC

namespace ProCGroups

/-- Transport a marked comparison of two literal preimages through their
given identifications. The resulting equivalence has the strict induced
marking and retains the original comparison on all ambient elements. -/
theorem exists_markedArithmeticEquiv_of_preimageEquivs
    {P Q A B Γ Δ : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] [Group Γ] [Group Δ]
    (Φ : P ≃ₜ* Q) (qP : P →* Γ) (qQ : Q →* Γ)
    (hΦ : ∀ x, qQ (Φ x) = qP x) (H : Subgroup Γ)
    (b₁ : A ≃ₜ* H.comap qP) (b₂ : B ≃ₜ* H.comap qQ)
    (f : A →* Δ) (g : B →* Δ) (i : Δ → Γ) (hi : Function.Injective i)
    (hf : ∀ x, qP (b₁ x).val = i (f x)) (hg : ∀ y, qQ (b₂ y).val = i (g y)) :
    ∃ Φ₀ : A ≃ₜ* B, (∀ x, g (Φ₀ x) = f x) ∧
      ∀ x y, Φ₀ x = y ↔ Φ (b₁ x).val = (b₂ y).val := by
  let r := markedArithmeticPreimageEquiv Φ qP qQ hΦ H
  let Φ₀ := b₁.trans (r.trans b₂.symm)
  have hΦ₀ (x : A) : (b₂ (Φ₀ x)).val = Φ (b₁ x).val :=
    congrArg Subtype.val (b₂.apply_symm_apply (r (b₁ x)))
  refine ⟨Φ₀, ?_, ?_⟩
  · intro x
    apply hi
    rw [← hg, hΦ₀, hΦ, hf]
  · intro x y
    constructor
    · intro h
      exact (hΦ₀ x).symm.trans (congrArg (fun y => (b₂ y).val) h)
    · intro h
      apply b₂.injective
      apply Subtype.ext
      exact (hΦ₀ x).trans h

end ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u v

local instance compactConstantCoverKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The corrected full-group comparison and the induced retained comparison
on the same finite constant cover. -/
structure ConstantCoverProPMetabelianData
    {P V Γ Δ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
    (p : ℕ) [Fact p.Prime] (q : P →ₜ* Γ) (qV : V →ₜ* Δ) (G : OpenSubgroup Γ)
    (I : V ≃ₜ* arithmeticPreimage q G) (a : G ≃ₜ* Δ) (d : Δ) (r : Δ →ₜ* Γ) where
  /-- The comparison before taking quotients. -/
  full : CorrectedConstantCoverGroupData q qV G I a d r
  /-- The native quotient as the literal original retained preimage. -/
  equiv : ArithmeticProPMetabelianQuotient p qV ≃ₜ*
    (G : Subgroup Γ).comap (arithmeticProPMetabelianProjection p q).toMonoidHom
  /-- The actual original representative of the compared element. -/
  onRepresentatives : ∀ x, (equiv (arithmeticProPMetabelianMk p qV x)).val =
    arithmeticProPMetabelianMk p q (full.correction * I x * full.correction⁻¹).val
  /-- The finite-constant arithmetic label embedded in the original base. -/
  strictLabel : ∀ z, arithmeticProPMetabelianProjection p q (equiv z).val =
    r (arithmeticProPMetabelianProjection p qV z)

/-- A corrected comparison of the full covering groups induces retained pro-p metabelian
comparison data. -/
theorem nonempty_constantCoverProPMetabelianData_of_group
    {P V : Type u} {Γ Δ : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
    (p : ℕ) [Fact p.Prime] (q : P →ₜ* Γ) (qV : V →ₜ* Δ) (G : OpenSubgroup Γ)
    (I : V ≃ₜ* arithmeticPreimage q G) (a : G ≃ₜ* Δ) (d : Δ) (r : Δ →ₜ* Γ)
    (hr : Function.Injective r) (C : CorrectedConstantCoverGroupData q qV G I a d r) :
    Nonempty (ConstantCoverProPMetabelianData p q qV G I a d r) := by
  let e : V ≃ₜ* (G : Subgroup Γ).comap q.toMonoidHom :=
    innerCorrectedGroupEquiv I C.correction
  have he (x : V) : q (e x).val = r (qV x) := C.strictLabel x
  obtain ⟨b, hmk, hlabel⟩ :=
    exists_arithmeticProPMetabelianBasePreimageEquiv_of_cover p q qV G r hr e he
  exact ⟨⟨C, b, hmk, hlabel⟩⟩

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E] [hSepE : IsSepClosure E κ]
  [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (p : ℕ) [Fact p.Prime]
  {X : Scheme.{u}} [hX : ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)

local notation "q" => arithmeticFundamentalGroupHom k κ f xi
local notation "qE" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)
  (arithmeticConstantFieldLift k E κ f xi)
local notation "fixGroup" => nativeConstantCoverFixingGroup k κ E
local notation "aE" => KummerTheory.fixingSubgroupContinuousEquiv E
local notation "restrictGalois" => nativeConstantCoverRestriction k κ E

/-- The native arithmetic pro-p metabelian quotient over the finite constants
identifies with the literal preimage in the original marked quotient. -/
noncomputable def nativeConstantCoverProPMetabelianData :
    ConstantCoverProPMetabelianData p q qE fixGroup
      (constantCoverGroupEquivArithmeticPreimage k κ E f xi fixGroup rfl)
      aE (arithmeticConstantFieldComparisonOverE k E κ f xi) restrictGalois := by
  let I := constantCoverGroupEquivArithmeticPreimage k κ E f xi fixGroup rfl
  let d := arithmeticConstantFieldComparisonOverE k E κ f xi
  have hC : Nonempty (CorrectedConstantCoverGroupData q qE fixGroup I aE d restrictGalois) :=
    nonempty_nativeConstantCoverCorrectedGroupData k κ E f xi
      (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom)
  exact Classical.choice (nonempty_constantCoverProPMetabelianData_of_group
    p q qE fixGroup I aE d restrictGalois (nativeConstantCoverRestriction_injective k κ E)
    (Classical.choice hC))

end AnabelianGeometry.ArithmeticIsomorphisms
