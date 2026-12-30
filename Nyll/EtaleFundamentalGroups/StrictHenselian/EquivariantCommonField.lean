/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Compatible automorphisms on a common algebraically closed field -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.StrictHenselian

universe u v w

private theorem ringEquiv_symm_comp_algebraMap
    {k K : Type*} [Field k] [Field K] [Algebra k K] (e : k ≃+* k) (a : K ≃+* K)
    (ha : a.toRingHom.comp (algebraMap k K) = (algebraMap k K).comp e.toRingHom) :
    a.symm.toRingHom.comp (algebraMap k K) = (algebraMap k K).comp e.symm.toRingHom := by
  apply RingHom.ext
  intro x
  apply a.injective
  change a (a.symm (algebraMap k K x)) = a (algebraMap k K (e.symm x))
  rw [a.apply_symm_apply]
  exact ((RingHom.congr_fun ha (e.symm x)).trans
    (congrArg (algebraMap k K) (e.apply_symm_apply x))).symm

/-- When the tensor product of the two field extensions is a domain,
compatible original automorphisms act on a common algebraically closed
field, with both field embeddings and the original base square retained. -/
theorem exists_equivariantAlgebraicallyClosedFieldSquare
    {k : Type u} {K : Type v} {L : Type w} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsDomain (K ⊗[k] L)]
    (e : k ≃+* k) (a : K ≃+* K) (b : L ≃+* L)
    (ha : a.toRingHom.comp (algebraMap k K) = (algebraMap k K).comp e.toRingHom)
    (hb : b.toRingHom.comp (algebraMap k L) = (algebraMap k L).comp e.toRingHom) :
    ∃ (Ω : Type (max v w)) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (i : K →+* Ω) (j : L →+* Ω) (d : Ω ≃+* Ω),
      i.comp (algebraMap k K) = j.comp (algebraMap k L) ∧
      d.toRingHom.comp i = i.comp a.toRingHom ∧
      d.toRingHom.comp j = j.comp b.toRingHom := by
  let T := K ⊗[k] L
  let f := Algebra.TensorProduct.mapRingHom e.toRingHom a.toRingHom b.toRingHom ha hb
  let g := Algebra.TensorProduct.mapRingHom e.symm.toRingHom a.symm.toRingHom b.symm.toRingHom
    (ringEquiv_symm_comp_algebraMap e a ha) (ringEquiv_symm_comp_algebraMap e b hb)
  have hfg : f.comp g = RingHom.id T := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply RingHom.ext
      intro x
      change f (g (x ⊗ₜ[k] (1 : L))) = x ⊗ₜ[k] (1 : L)
      simp only [f, g, Algebra.TensorProduct.mapRingHom_tmul, map_one]
      exact congrArg (fun t : K => t ⊗ₜ[k] (1 : L)) (a.apply_symm_apply x)
    · apply RingHom.ext
      intro x
      change f (g ((1 : K) ⊗ₜ[k] x)) = (1 : K) ⊗ₜ[k] x
      simp only [f, g, Algebra.TensorProduct.mapRingHom_tmul, map_one]
      exact congrArg (fun t : L => (1 : K) ⊗ₜ[k] t) (b.apply_symm_apply x)
  have hgf : g.comp f = RingHom.id T := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply RingHom.ext
      intro x
      change g (f (x ⊗ₜ[k] (1 : L))) = x ⊗ₜ[k] (1 : L)
      simp only [f, g, Algebra.TensorProduct.mapRingHom_tmul, map_one]
      exact congrArg (fun t : K => t ⊗ₜ[k] (1 : L)) (a.symm_apply_apply x)
    · apply RingHom.ext
      intro x
      change g (f ((1 : K) ⊗ₜ[k] x)) = (1 : K) ⊗ₜ[k] x
      simp only [f, g, Algebra.TensorProduct.mapRingHom_tmul, map_one]
      exact congrArg (fun t : L => (1 : K) ⊗ₜ[k] t) (b.symm_apply_apply x)
  let A := FractionRing T
  let eT := RingEquiv.ofRingHom f g hfg hgf
  let eA : A ≃+* A := IsFractionRing.ringEquivOfRingEquiv eT
  let Ω := AlgebraicClosure A
  let q := (algebraMap A Ω).comp (algebraMap T A)
  let d := IsAlgClosure.equivOfEquiv Ω Ω eA
  let l : K →+* T := Algebra.TensorProduct.includeLeftRingHom
  let r : L →+* T := Algebra.TensorProduct.includeRight.toRingHom
  have hq (x : T) : d (q x) = q (eT x) := by
    exact (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω eA (algebraMap T A x)).trans
      (congrArg (algebraMap A Ω) (IsFractionRing.ringEquivOfRingEquiv_algebraMap eT x))
  refine ⟨Ω, inferInstance, inferInstance, q.comp l, q.comp r, d, ?_, ?_, ?_⟩
  · rw [RingHom.comp_assoc, RingHom.comp_assoc]
    exact congrArg (fun h : k →+* T => q.comp h)
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := k) (A := K) (B := L))
  · apply RingHom.ext
    intro x
    change d (q (l x)) = q (l (a x))
    exact (hq (l x)).trans (congrArg q
      (RingHom.congr_fun (Algebra.TensorProduct.mapRingHom_comp_includeLeftRingHom
        e.toRingHom a.toRingHom b.toRingHom ha hb) x))
  · apply RingHom.ext
    intro x
    change d (q (r x)) = q (r (b x))
    exact (hq (r x)).trans (congrArg q
      (RingHom.congr_fun (Algebra.TensorProduct.mapRingHom_comp_includeRight
        e.toRingHom a.toRingHom b.toRingHom ha hb) x))

/-- A common algebraically closed field for the two coefficient actions
can be restricted to the closure of the local generic field, retaining
the embedded original global algebraic coefficients. -/
theorem exists_equivariantAlgebraicClosureComparison
    {F E L Ω : Type} [Field F] [Field E] [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra F L] [Algebra.IsAlgebraic F L]
    (b : F →+* E) (f : E →+* Ω) (g : L →+* Ω)
    (t : E ≃+* E) (s : L ≃+* L) (a : Ω ≃+* Ω)
    (hfg : f.comp b = g.comp (algebraMap F L))
    (ht : a.toRingHom.comp f = f.comp t.toRingHom)
    (hs : a.toRingHom.comp g = g.comp s.toRingHom) :
    let _ : Algebra E Ω := f.toAlgebra
    let C := algebraicClosure E Ω
    ∃ (g' : L →+* C) (a' : C ≃+* C),
      (algebraMap E C).comp b = g'.comp (algebraMap F L) ∧
      a'.toRingHom.comp (algebraMap E C) = (algebraMap E C).comp t.toRingHom ∧
      a'.toRingHom.comp g' = g'.comp s.toRingHom := by
  intro hE C
  let _ : Algebra F E := b.toAlgebra
  let _ : Algebra F Ω := (g.comp (algebraMap F L)).toAlgebra
  let _ : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun x =>
    (RingHom.congr_fun hfg x).symm
  let G : L →ₐ[F] Ω := { g with commutes' := fun _ => rfl }
  let g' : L →+* C := g.codRestrict C.toSubring fun x =>
    mem_algebraicClosure_iff.mpr (IsAlgebraic.tower_top E
      ((Algebra.IsAlgebraic.isAlgebraic x).algHom G))
  have hinv (x : Ω) : a x ∈ C.toSubring ↔ x ∈ C.toSubring := by
    change a x ∈ algebraicClosure E Ω ↔ x ∈ algebraicClosure E Ω
    rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]
    exact isAlgebraic_ringHom_iff_of_comp_eq t a.toRingHom a.injective ht.symm
  let a' : C ≃+* C := RingEquiv.restrict a C.toSubring C.toSubring (fun x => (hinv x).symm)
  refine ⟨g', a', ?_, ?_, ?_⟩
  · ext x
    exact RingHom.congr_fun hfg x
  · ext x
    exact RingHom.congr_fun ht x
  · ext x
    exact RingHom.congr_fun hs x

end EtaleFundamentalGroups.StrictHenselian
