/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedModel
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.FiniteType

/-! # A common ring containing the coefficient images -/

public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

/-- Finitely many affine coefficient images lie in one finite-type
enlargement with the same fraction field. -/
theorem exists_fg_coefficientRing_containing_algebraImages
    (K : Type) [Field K] (T : Subalgebra ℤ K) (hT : T.FG) [IsFractionRing T K]
    {I : Type} [Finite I] (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra T (B i)]
    [∀ i, Algebra.FiniteType T (B i)] (f : ∀ i, B i →ₐ[T] K) :
    ∃ (S : Subalgebra ℤ K) (hTS : T ≤ S), S.FG ∧ IsFractionRing S K ∧
      let : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
      ∃ e : ∀ i, B i →ₐ[T] S, ∀ i x, ((e i x : S) : K) = f i x := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let f₀ (i : I) : B i →ₐ[ℤ] K := (f i).restrictScalars ℤ
  let A (i : I) := (f₀ i).range
  have hA (i : I) : (A i).FG := by
    let : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
    let : Algebra.FiniteType ℤ (B i) :=
      Algebra.FiniteType.trans (R := ℤ) (S := T) (A := B i) inferInstance inferInstance
    exact (A i).fg_iff_finiteType.mpr
      (Algebra.FiniteType.of_surjective (f₀ i).rangeRestrict (f₀ i).rangeRestrict_surjective)
  have hSup (F : Finset I) : (F.sup A).FG := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (Subalgebra.fg_bot : (⊥ : Subalgebra ℤ K).FG)
    | insert i F hi h =>
      rw [Finset.sup_insert]
      exact (hA i).sup h
  let T₀ := T ⊔ Finset.univ.sup A
  have hT₀ : T₀.FG := hT.sup (hSup Finset.univ)
  have hTS : T ≤ T₀ := le_sup_left
  have hAS (i : I) : A i ≤ T₀ :=
    (Finset.le_sup (f := A) (Finset.mem_univ i)).trans le_sup_right
  have hFrac : IsFractionRing T₀ K := by
    apply IsFractionRing.of_field T₀ K
    intro z
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective T z
    exact ⟨⟨a.val, hTS a.property⟩, ⟨b.val, hTS b.property⟩, hab.symm⟩
  refine ⟨T₀, hTS, hT₀, hFrac, ?_⟩
  intro algTS
  let h (i : I) : B i →+* T₀ :=
    ((Subalgebra.inclusion (hAS i)).comp (f₀ i).rangeRestrict).toRingHom
  let e (i : I) : B i →ₐ[T] T₀ :=
    { toRingHom := h i
      commutes' := fun x => Subtype.ext ((f i).commutes x) }
  exact ⟨e, fun _ _ => rfl⟩

end AnabelianGeometry.WeightFiltration
