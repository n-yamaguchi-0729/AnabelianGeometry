/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.FiniteConstantFieldIso
public import Nyll.GaloisCohomology.FieldTheory.AlgebraicConstantGeneration
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Empty
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.EssentialFiniteness

/-! # Semilinear comparisons of finite constant composita -/

public section

noncomputable section

namespace FieldTheory

private theorem finiteConstantCompositum_mono
    {k κ F L : Type*} [Field k] [Field κ] [Field F] [Field L]
    [Algebra k κ] [Algebra κ L] [Algebra F L]
    {E E' : IntermediateField k κ} (hEE' : E ≤ E') :
    IntermediateField.adjoin F
        (Set.range ((algebraMap κ L).comp (algebraMap E κ))) ≤
      IntermediateField.adjoin F
        (Set.range ((algebraMap κ L).comp (algebraMap E' κ))) := by
  apply IntermediateField.adjoin.mono
  rintro _ ⟨a, rfl⟩
  exact ⟨IntermediateField.inclusion hEE' a, rfl⟩

/-- A homomorphism from a finitely generated field over finite constants
lands in one actual finite constant compositum. The prescribed finite
constants are retained; no linearity of the homomorphism is required. -/
theorem exists_finiteConstantCompositum_of_ringHom
    {k κ K F L : Type*} [Field k] [Finite k] [Field κ]
    [Field K] [Field F] [Field L] [Algebra k κ] [Algebra.IsAlgebraic k κ]
    [Algebra k K] [Algebra.EssFiniteType k K] [Algebra κ L] [Algebra F L]
    (hgen : IntermediateField.adjoin F (Set.range (algebraMap κ L)) = ⊤)
    (D : IntermediateField k κ) [FiniteDimensional k D] (φ : K →+* L) :
    ∃ E : IntermediateField k κ, FiniteDimensional k E ∧ D ≤ E ∧
      φ.fieldRange ≤ (IntermediateField.adjoin F
        (Set.range ((algebraMap κ L).comp (algebraMap E κ)))).toSubfield := by
  classical
  let C := fun E : IntermediateField k κ => IntermediateField.adjoin F
    (Set.range ((algebraMap κ L).comp (algebraMap E κ)))
  have hcollect (s : Finset K) :
      ∃ E : IntermediateField k κ, FiniteDimensional k E ∧ D ≤ E ∧
        ∀ x ∈ s, φ x ∈ C E := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨D, inferInstance, le_rfl, fun x hx => (Finset.notMem_empty x hx).elim⟩
    | @insert x s hx ih =>
        obtain ⟨E, hE, hDE, hs⟩ := ih
        have : FiniteDimensional k E := hE
        obtain ⟨E', hE', hEE', hφx⟩ :=
          Algebra.exists_finite_constants_of_adjoin_eq_top hgen E (φ x)
        refine ⟨E', hE', hDE.trans hEE', fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hφx
        · exact finiteConstantCompositum_mono hEE' (hs y hy)
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k K
  obtain ⟨E, hE, hDE, hφs⟩ := hcollect s
  have hbase (a : k) : φ (algebraMap k K a) ∈ C E := by
    let i : k →+* L := (algebraMap κ L).comp (algebraMap k κ)
    have hrange : (φ.comp (algebraMap k K)).range = i.range :=
      finiteFieldEmbedding_range_eq_of_natCard_eq (φ.comp (algebraMap k K)) i rfl
    have hmem : φ (algebraMap k K a) ∈ i.range :=
      hrange ▸ (show φ (algebraMap k K a) ∈
        (φ.comp (algebraMap k K)).range from ⟨a, rfl⟩)
    obtain ⟨b, hb⟩ := hmem
    rw [← hb]
    exact IntermediateField.subset_adjoin F _
      ⟨⟨algebraMap k κ b, E.algebraMap_mem b⟩, rfl⟩
  let T : IntermediateField k K :=
    { (C E).toSubfield.comap φ with algebraMap_mem' := hbase }
  have hle : IntermediateField.adjoin k (s : Set K) ≤ T :=
    IntermediateField.adjoin_le_iff.mpr hφs
  refine ⟨E, hE, hDE, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hle (hs.symm ▸ (show x ∈ (⊤ : IntermediateField k K) from trivial))

private theorem finiteConstantCompositum_map_le
    {k κ F₁ F₂ L₁ L₂ : Type*} [Field k] [Field κ]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Algebra k κ] [Algebra κ L₁] [Algebra κ L₂]
    [Algebra F₁ L₁] [Algebra F₂ L₂]
    (E : IntermediateField k κ) [Finite E]
    (σ : κ →+* κ) (φ : L₁ →+* L₂)
    (hcoeff : ∀ a, φ (algebraMap κ L₁ a) = algebraMap κ L₂ (σ a))
    (hbase : (φ.comp (algebraMap F₁ L₁)).fieldRange ≤
      (IntermediateField.adjoin F₂
        (Set.range ((algebraMap κ L₂).comp (algebraMap E κ)))).toSubfield) :
    ((IntermediateField.adjoin F₁
        (Set.range ((algebraMap κ L₁).comp (algebraMap E κ)))).toSubfield.map φ) ≤
      (IntermediateField.adjoin F₂
        (Set.range ((algebraMap κ L₂).comp (algebraMap E κ)))).toSubfield := by
  let C₂ := IntermediateField.adjoin F₂
    (Set.range ((algebraMap κ L₂).comp (algebraMap E κ)))
  let T : IntermediateField F₁ L₁ :=
    { C₂.toSubfield.comap φ with
      algebraMap_mem' := fun a => hbase ⟨a, rfl⟩ }
  apply Subfield.map_le_iff_le_comap.mpr
  change IntermediateField.adjoin F₁
    (Set.range ((algebraMap κ L₁).comp (algebraMap E κ))) ≤ T
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a, rfl⟩
  change φ (algebraMap κ L₁ (algebraMap E κ a)) ∈ C₂
  rw [hcoeff]
  have hrange : (σ.comp (algebraMap E κ)).range = (algebraMap E κ).range :=
    finiteFieldEmbedding_range_eq_of_natCard_eq (σ.comp (algebraMap E κ))
      (algebraMap E κ) rfl
  have hmem : σ (algebraMap E κ a) ∈ (algebraMap E κ).range :=
    hrange ▸ (show σ (algebraMap E κ a) ∈
      (σ.comp (algebraMap E κ)).range from ⟨a, rfl⟩)
  obtain ⟨b, hb⟩ := hmem
  rw [← hb]
  exact IntermediateField.subset_adjoin F₂ _ ⟨b, rfl⟩

/-- A semilinear isomorphism of geometric function fields restricts to
isomorphisms of the literal finite constant composita on one cofinal tail.
The coefficient automorphism may act nontrivially on the finite ground field. -/
theorem exists_cofinal_finiteConstantComposita_map_eq
    {k κ F₁ F₂ L₁ L₂ : Type*} [Field k] [Finite k] [Field κ]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Algebra k κ] [Algebra.IsAlgebraic k κ]
    [Algebra k F₁] [Algebra.EssFiniteType k F₁]
    [Algebra k F₂] [Algebra.EssFiniteType k F₂]
    [Algebra κ L₁] [Algebra κ L₂] [Algebra F₁ L₁] [Algebra F₂ L₂]
    (hgen₁ : IntermediateField.adjoin F₁ (Set.range (algebraMap κ L₁)) = ⊤)
    (hgen₂ : IntermediateField.adjoin F₂ (Set.range (algebraMap κ L₂)) = ⊤)
    (σ : κ ≃+* κ) (φ : L₁ ≃+* L₂)
    (hcoeff : ∀ a, φ (algebraMap κ L₁ a) = algebraMap κ L₂ (σ a))
    (D : IntermediateField k κ) [FiniteDimensional k D] :
    ∃ E₀ : IntermediateField k κ, FiniteDimensional k E₀ ∧ D ≤ E₀ ∧
      ∀ (E : IntermediateField k κ) [FiniteDimensional k E], E₀ ≤ E →
        ((IntermediateField.adjoin F₁
          (Set.range ((algebraMap κ L₁).comp (algebraMap E κ)))).toSubfield.map
            φ.toRingHom) =
          (IntermediateField.adjoin F₂
            (Set.range ((algebraMap κ L₂).comp (algebraMap E κ)))).toSubfield := by
  obtain ⟨E₁, hE₁, hDE₁, hforward⟩ := exists_finiteConstantCompositum_of_ringHom
    hgen₂ D (φ.toRingHom.comp (algebraMap F₁ L₁))
  have : FiniteDimensional k E₁ := hE₁
  obtain ⟨E₂, hE₂, hE₁E₂, hbackward⟩ := exists_finiteConstantCompositum_of_ringHom
    hgen₁ E₁ (φ.symm.toRingHom.comp (algebraMap F₂ L₂))
  refine ⟨E₂, hE₂, hDE₁.trans hE₁E₂, ?_⟩
  intro E finiteE hE₂E
  have : Finite E := Module.finite_of_finite k
  have hcoeffInv (a : κ) :
      φ.symm (algebraMap κ L₂ a) = algebraMap κ L₁ (σ.symm a) := by
    apply φ.injective
    rw [RingEquiv.apply_symm_apply, hcoeff, RingEquiv.apply_symm_apply]
  have hf := finiteConstantCompositum_map_le E σ.toRingHom φ.toRingHom hcoeff
    (fun _ hx ↦ finiteConstantCompositum_mono (F := F₂) (L := L₂) (hE₁E₂.trans hE₂E) (hforward hx))
  have hg := finiteConstantCompositum_map_le E σ.symm.toRingHom φ.symm.toRingHom
    hcoeffInv (fun _ hx ↦ finiteConstantCompositum_mono (F := F₁) (L := L₁) hE₂E (hbackward hx))
  apply le_antisymm hf
  intro x hx
  exact ⟨φ.symm x, hg ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩

/-- Equality of the actual embedded ranges descends a field isomorphism
uniquely, retaining the literal commutative square of field embeddings. -/
theorem existsUnique_ringEquiv_of_fieldRange_map_eq
    {F₁ F₂ L₁ L₂ : Type*} [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    (i₁ : F₁ →+* L₁) (i₂ : F₂ →+* L₂) (φ : L₁ ≃+* L₂)
    (hrange : i₁.fieldRange.map φ.toRingHom = i₂.fieldRange) :
    ∃! e : F₁ ≃+* F₂, ∀ x, i₂ (e x) = φ (i₁ x) := by
  have hmem (x : F₁) : φ (i₁ x) ∈ i₂.fieldRange :=
    hrange ▸ (show φ (i₁ x) ∈ i₁.fieldRange.map φ.toRingHom from
      ⟨i₁ x, ⟨x, rfl⟩, rfl⟩)
  let f : F₁ →+* i₂.fieldRange :=
    (φ.toRingHom.comp i₁).codRestrict i₂.fieldRange hmem
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y.val ∈ i₁.fieldRange.map φ.toRingHom := hrange.symm ▸ y.property
    obtain ⟨z, ⟨x, rfl⟩, hz⟩ := hy
    exact ⟨x, Subtype.ext hz⟩
  let e : F₁ ≃+* F₂ :=
    (RingEquiv.ofBijective f ⟨f.injective, hsurj⟩).trans i₂.rangeRestrictFieldEquiv.symm
  have he (x : F₁) : i₂ (e x) = φ (i₁ x) :=
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply i₂ (f x)
  refine ⟨e, he, fun e' he' => ?_⟩
  apply RingEquiv.ext
  intro x
  exact i₂.injective ((he' x).trans (he x).symm)


/-- A semilinear isomorphism extending an actual original field isomorphism
preserves every literal finite constant compositum. The finite coefficient
field is normalized, without requiring it to be fixed pointwise. -/
theorem finiteConstantCompositum_map_eq_of_baseEquiv
    {k κ F₁ F₂ L₁ L₂ : Type*} [Field k] [Field κ]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Algebra k κ] [Algebra κ L₁] [Algebra κ L₂]
    [Algebra F₁ L₁] [Algebra F₂ L₂]
    (E : IntermediateField k κ) [Finite E]
    (σ : κ ≃+* κ) (φ : L₁ ≃+* L₂)
    (hcoeff : ∀ a, φ (algebraMap κ L₁ a) = algebraMap κ L₂ (σ a))
    (e : F₁ ≃+* F₂)
    (he : ∀ a, φ (algebraMap F₁ L₁ a) = algebraMap F₂ L₂ (e a)) :
    ((IntermediateField.adjoin F₁
        (Set.range ((algebraMap κ L₁).comp (algebraMap E κ)))).toSubfield.map
          φ.toRingHom) =
      (IntermediateField.adjoin F₂
        (Set.range ((algebraMap κ L₂).comp (algebraMap E κ)))).toSubfield := by
  have hbase : (φ.toRingHom.comp (algebraMap F₁ L₁)).fieldRange ≤
      (IntermediateField.adjoin F₂
        (Set.range ((algebraMap κ L₂).comp (algebraMap E κ)))).toSubfield := by
    rintro _ ⟨a, rfl⟩
    change φ (algebraMap F₁ L₁ a) ∈ _
    rw [he]
    exact IntermediateField.algebraMap_mem _ _
  have hbaseInv : (φ.symm.toRingHom.comp (algebraMap F₂ L₂)).fieldRange ≤
      (IntermediateField.adjoin F₁
        (Set.range ((algebraMap κ L₁).comp (algebraMap E κ)))).toSubfield := by
    rintro _ ⟨a, rfl⟩
    have h : φ.symm (algebraMap F₂ L₂ a) = algebraMap F₁ L₁ (e.symm a) := by
      apply φ.injective
      rw [φ.apply_symm_apply, he, e.apply_symm_apply]
    change φ.symm (algebraMap F₂ L₂ a) ∈ _
    rw [h]
    exact IntermediateField.algebraMap_mem _ _
  have hcoeffInv (a : κ) :
      φ.symm (algebraMap κ L₂ a) = algebraMap κ L₁ (σ.symm a) := by
    apply φ.injective
    rw [φ.apply_symm_apply, hcoeff, σ.apply_symm_apply]
  have hforward := finiteConstantCompositum_map_le E σ.toRingHom φ.toRingHom hcoeff hbase
  have hbackward := finiteConstantCompositum_map_le E σ.symm.toRingHom φ.symm.toRingHom
    hcoeffInv hbaseInv
  apply le_antisymm hforward
  intro x hx
  exact ⟨φ.symm x, hbackward ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩


end FieldTheory
