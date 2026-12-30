/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Submodule.Union
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.SchemeTheory.Modules.Invertible.UnitAutomorphisms

/-! # Avoiding a closed subset with a tuple of sections -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Set Order Topology
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.EmptyIdealSupportIntersection.P2mAvoid

variable {X : Scheme.{u}} {M : X.Modules}

theorem zeroSchemeIdeal_zero : zeroSchemeIdeal (0 : 𝟙_ X.Modules ⟶ M) = ⊥ := by
  apply le_bot_iff.mp
  apply sInf_le
  intro U φ
  have z : restrictSection (0 : 𝟙_ X.Modules ⟶ M) U.val = 0 := rfl
  unfold coeff
  rw [z, map_zero, show ofUnitSection (⊤ : U.val.toScheme.Opens) 0 = 0 from rfl, map_zero]
  exact Ideal.zero_mem _

noncomputable section

variable {k : Type u} [Field k] (π : X ⟶ Spec (.of k))

/-- Scalar endomorphism of the unit induced by a base field element. -/
def act (a : k) : End (𝟙_ X.Modules) :=
  (unitEndEquivSections X).symm (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a))

/-- Vector space of sections over the base field. -/
@[instance_reducible]
def sectionSpace (π : X ⟶ Spec (.of k)) (M : X.Modules) : Module k (𝟙_ X.Modules ⟶ M) where
  smul a s := (act π a).asHom ≫ s
  one_smul s := by
    change (act π 1).asHom ≫ s = s
    simp only [act, map_one]
    exact Category.id_comp _
  mul_smul a b s := by
    change (act π (a * b)).asHom ≫ s = (act π a).asHom ≫ (act π b).asHom ≫ s
    rw [mul_comm a b]
    simp only [act, map_mul]
    exact Category.assoc _ _ _
  smul_zero a := Limits.comp_zero
  smul_add a s t := by
    change (act π a).asHom ≫ (s + t) = (act π a).asHom ≫ s + (act π a).asHom ≫ t
    rw [Preadditive.comp_add]
  add_smul a b s := by
    have eq : act π (a + b) = act π a + act π b := by
      apply (unitEndEquivSections X).injective
      change _ = unitEndEquivSections X (act π a) + unitEndEquivSections X (act π b)
      simp only [act, MulEquiv.apply_symm_apply, map_add]
    change (act π (a + b)).asHom ≫ s = (act π a).asHom ≫ s + (act π b).asHom ≫ s
    rw [eq]
    exact Preadditive.add_comp _ _ _ _ _ _
  zero_smul s := by
    have eq : act π 0 = 0 := by
      apply (unitEndEquivSections X).injective
      change _ = (0 : Γ(X, ⊤))
      simp only [act, map_zero]
    change (act π 0).asHom ≫ s = 0
    rw [eq]
    exact Limits.zero_comp

include π in
theorem avoid [Infinite k] (line : IsInvertible M)
    (free : ∀ x : X, ∃ s : 𝟙_ X.Modules ⟶ M, x ∉ (zeroSchemeIdeal s).support)
    {ι : Type u} [Finite ι] (x : ι → X) :
    ∃ s : 𝟙_ X.Modules ⟶ M, ∀ i, x i ∉ (zeroSchemeIdeal s).support := by
  let : Module k (𝟙_ X.Modules ⟶ M) := sectionSpace π M
  let C (i : ι) : Closeds X := ⟨closure {x i}, isClosed_closure⟩
  let I (i : ι) := Scheme.IdealSheafData.vanishingIdeal (C i)
  let F (i : ι) := Scheme.Modules.pullback (I i).subschemeι
  let W (i : ι) : Submodule k (𝟙_ X.Modules ⟶ M) :=
    { carrier := {s | (F i).map s = 0}
      zero_mem' := (F i).map_zero _ _
      add_mem' := by
        intro s t hs ht
        change (F i).map (s + t) = 0
        rw [Functor.map_add, show (F i).map s = 0 from hs, show (F i).map t = 0 from ht, add_zero]
      smul_mem' := by
        intro a s hs
        change (F i).map ((act π a).asHom ≫ s) = 0
        rw [Functor.map_comp, show (F i).map s = 0 from hs, Limits.comp_zero] }
  have test (i : ι) (s : 𝟙_ X.Modules ⟶ M) :
      s ∈ W i ↔ x i ∈ (zeroSchemeIdeal s).support := by
    change (Scheme.Modules.pullback (I i).subschemeι).map s = 0 ↔ _
    rw [← line.zeroIdeal_le_ker_iff, Scheme.IdealSheafData.ker_subschemeι]
    change zeroSchemeIdeal s ≤ Scheme.IdealSheafData.vanishingIdeal (C i) ↔ _
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    exact ((zeroSchemeIdeal s).support.isClosed.closure_subset_iff).trans singleton_subset_iff
  have proper (i : ι) : W i ≠ ⊤ := by
    obtain ⟨s, hs⟩ := free (x i)
    exact fun eq => hs ((test i s).mp (by rw [eq]; exact Submodule.mem_top))
  obtain ⟨s, good⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W proper
  exact ⟨s, fun i h => good i ((test i s).mpr h)⟩

end

end AlgebraicCurves.Geometry.Sheaves.Proofs.EmptyIdealSupportIntersection.P2mAvoid

namespace AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs.EmptyIdealSupportIntersection.P2mAvoid

private theorem cut {V : Type u} [TopologicalSpace V] [NoetherianSpace V]
    {A : Type u} (support : A → Closeds V)
    (good : ∀ {ι : Type u} [Finite ι] (x : ι → V), ∃ a, ∀ i, x i ∉ support a)
    (B : Set V) {n : ℕ} (dim : topologicalKrullDim B < (n + 1 : ℕ)) :
    ∃ a, topologicalKrullDim ↥(B ∩ (support a : Set V)) < n := by
  classical
  obtain ⟨T, fin, closed, irr, cover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_univ : IsClosed (univ : Set B))
  let : Fintype T := fin.fintype
  choose point mem using fun i : T => (irr i.val i.property).nonempty
  obtain ⟨a, outside⟩ := good (fun i => (point i).val)
  refine ⟨a, ?_⟩
  have sub : B ∩ (support a : Set V) ⊆ B := inter_subset_left
  let j := inclusion sub
  let φ := IrreducibleCloseds.map j (continuous_inclusion sub)
  have mono : StrictMono φ :=
    IrreducibleCloseds.map_strictMono_of_isInducing (IsEmbedding.inclusion sub).isInducing
  have extend (D : IrreducibleCloseds ↥(B ∩ (support a : Set V))) : ∃ E, φ D < E := by
    have inside : (φ D : Set B) ⊆ Subtype.val ⁻¹' (support a : Set V) := by
      rw [show φ D = IrreducibleCloseds.map j (continuous_inclusion sub) D from rfl,
        IrreducibleCloseds.coe_map]
      apply ((support a).isClosed.preimage continuous_subtypeVal).closure_subset_iff.mpr
      rintro _ ⟨y, _, rfl⟩
      exact y.property.2
    obtain ⟨t, ht, sub⟩ := isIrreducible_iff_sUnion_isClosed.mp (φ D).isIrreducible
      fin.toFinset (fun t h => closed t (fin.mem_toFinset.mp h))
      (by rw [fin.coe_toFinset, ← cover]; exact subset_univ _)
    let i : T := ⟨t, fin.mem_toFinset.mp ht⟩
    exact ⟨⟨t, irr t i.property, closed t i.property⟩,
      lt_of_le_not_ge sub (fun back => outside i (inside (back (mem i))))⟩
  apply krullDim_lt_coe_iff.mpr
  intro chain
  obtain ⟨E, hE⟩ := extend chain.last
  have bound := (LTSeries.length_le_krullDim
    ((chain.map φ mono).snoc E (by rw [LTSeries.last_map]; exact hE))).trans_lt dim
  simp only [RelSeries.snoc_length, LTSeries.map_length] at bound
  exact Nat.lt_of_succ_lt_succ (by exact_mod_cast bound)

theorem exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt
    {k : Type u} [Field k] [Infinite k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [NoetherianSpace V]
    {n : ℕ} (N : Fin n → V.Modules) (hN : ∀ i, Scheme.Modules.IsInvertible (N i))
    (hbpf : ∀ (i : Fin n) (x : V), ∃ s : 𝟙_ V.Modules ⟶ N i, x ∉ (Scheme.Modules.zeroSchemeIdeal
      s).support)
    (B : Set V) (hB : IsClosed B) (hdim : topologicalKrullDim B < n) :
    ∃ s : ∀ i : Fin n, (𝟙_ V.Modules ⟶ N i),
      B ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅ :=
  by
    induction n generalizing B with
    | zero =>
      refine ⟨fun i => Fin.elim0 i, eq_empty_of_forall_notMem ?_⟩
      rintro x ⟨hx, _⟩
      let : Nonempty (IrreducibleCloseds B) :=
        ⟨⟨closure {(⟨x, hx⟩ : B)}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact (not_lt_of_ge krullDim_nonneg) (by simpa only [Nat.cast_zero] using! hdim)
    | succ n ih =>
      obtain ⟨s, lower⟩ := cut (fun s : 𝟙_ V.Modules ⟶ N 0 => (zeroSchemeIdeal s).support)
        (fun x => avoid π (hN 0) (hbpf 0) x) B hdim
      obtain ⟨t, empty⟩ := ih (fun i => N i.succ) (fun i => hN i.succ)
        (fun i => hbpf i.succ) _ (hB.inter (zeroSchemeIdeal s).support.isClosed) lower
      refine ⟨Fin.cons (α := fun i => 𝟙_ V.Modules ⟶ N i) s t, ?_⟩
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, all⟩
      have each := mem_iInter.mp all
      apply Set.eq_empty_iff_forall_notMem.mp empty x
      exact ⟨⟨hx, by simpa only [Fin.cons_zero] using each 0⟩,
        mem_iInter.mpr fun i => by simpa only [Fin.cons_succ] using each i.succ⟩

end AlgebraicGeometry.Scheme.Modules
