/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.IntegralClosure.Normalization
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Data.ZMod.QuotientGroup

/-! # Normal affine models preserved by a periodic automorphism -/

public section

universe u v

open IntermediateField

namespace FieldTheory

variable {k : Type u} {E : Type v} [Field k] [Field E] [Algebra k E]
    {n : ℕ} (g : Gal(E/k))

private theorem stable_generators (hn : 0 < n) (hg : g ^ n = 1)
    (s : Set E) (hs : s.Finite) :
    ∃ t : Set E, t.Finite ∧ s ⊆ t ∧
      ∀ σ ∈ Subgroup.zpowers g, ∀ x ∈ Algebra.adjoin k t, σ x ∈ Algebra.adjoin k t := by
  let G := Subgroup.zpowers g
  have : Finite G := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hg⟩).finite_zpowers
  let t := ⋃ σ : G, σ.val '' s
  refine ⟨t, Set.finite_iUnion fun σ ↦ hs.image σ.val, fun x hx ↦ ?_, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨1, x, hx, rfl⟩
  intro σ hσ x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨τ, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨(⟨σ, hσ⟩ : G) * τ, y, hy, rfl⟩)
  | algebraMap c => rw [σ.commutes]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private theorem integral_stable (B : Subalgebra k E) (h : ∀ x ∈ B, g x ∈ B)
    (x : E) (hx : x ∈ integralClosure B E) : g x ∈ integralClosure B E := by
  let f := (g.toRingHom.comp (algebraMap B E)).codRestrict B.toSubring
    (fun b ↦ h b b.property)
  exact IsIntegral.map_of_comp_eq f g.toRingHom rfl (show IsIntegral B x from hx)

private theorem restrict_model (C : Subalgebra k E) (hg : g ^ n = 1)
    (h : ∀ x ∈ C, g x ∈ C) (h' : ∀ x ∈ C, g.symm x ∈ C) :
    ∃ σ : C ≃ₐ[k] C, σ ^ n = 1 ∧ ∀ x : C, (σ x : E) = g x := by
  let σ : C ≃ₐ[k] C := {
    toFun x := ⟨g x, h x x.property⟩
    invFun x := ⟨g.symm x, h' x x.property⟩
    left_inv x := Subtype.ext (g.symm_apply_apply x)
    right_inv x := Subtype.ext (g.apply_symm_apply x)
    map_add' x y := Subtype.ext (map_add g (x : E) (y : E))
    map_mul' x y := Subtype.ext (map_mul g (x : E) (y : E))
    map_smul' c x := Subtype.ext (map_smul g c (x : E)) }
  have hp (x : C) (m : ℕ) : ((σ ^ m) x : E) = (g ^ m) x := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ih]
      rfl
  refine ⟨σ, AlgEquiv.ext fun x ↦ Subtype.ext ?_, fun _ ↦ rfl⟩
  rw [hp, hg]
  rfl

/-- A finite-order automorphism of a finitely generated field has an invariant
normal affine model in which a prescribed finite set consists of regular functions. -/
theorem exists_invariant_affine_model [Algebra.EssFiniteType k E]
    (hn : 0 < n) (hg : g ^ n = 1) (s : Set E) (hs : s.Finite) :
    ∃ C : Subalgebra k E, Algebra.FiniteType k C ∧ IsFractionRing C E ∧
      IsIntegrallyClosed C ∧ s ⊆ C ∧
      ∃ σ : C ≃ₐ[k] C, σ ^ n = 1 ∧ ∀ x : C, (σ x : E) = g x := by
  obtain ⟨a, ha, he⟩ := fg_def.mp (fg_top_iff.mpr
    (inferInstance : Algebra.EssFiniteType k E))
  obtain ⟨t, ht, hi, h⟩ := stable_generators g hn hg (s ∪ a) (hs.union ha)
  let B := Algebra.adjoin k t
  have : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite ht
  have : IsFractionRing B E := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ adjoin k t := by
      apply adjoin.mono k a t (Set.subset_union_right.trans hi)
      rw [he]
      exact mem_top
    obtain ⟨x, hx, y, hy, eq⟩ := mem_adjoin_iff_div.mp hz
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, eq⟩
  let C := (integralClosure B E).restrictScalars k
  have : Module.Finite B (integralClosure B E) :=
    IsIntegralClosure.finite_of_finiteType k B E E (integralClosure B E)
  have hc : Algebra.FiniteType k (integralClosure B E) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  refine ⟨C, hc, integralClosure.isFractionRing_of_finite_extension E E,
    integralClosure.isIntegrallyClosedOfFiniteExtension E, ?_, restrict_model g C hg ?_ ?_⟩
  · intro x hx
    have hb : x ∈ B := Algebra.subset_adjoin (hi (Or.inl hx))
    exact isIntegral_algebraMap (R := B) (A := E) (x := ⟨x, hb⟩)
  · exact integral_stable g B (h _ (Subgroup.mem_zpowers g))
  · exact integral_stable g.symm B (h _ ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)))

end FieldTheory
