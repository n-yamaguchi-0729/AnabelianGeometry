/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import StacksFrontier.RingTheory.Henselian.FiniteType.Basic.ProductOfLocalRings

/-! # Complete orthogonal idempotents in local ring quotients -/

@[expose] public section

open IsLocalRing

universe u v

namespace HenselianLocalRing

/-- A finite algebra over a henselian local ring has one orthogonal idempotent
for each maximal ideal, with a local quotient at each idempotent. -/
theorem exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] :
    ∃ (_ : Fintype (MaximalSpectrum S)) (e : MaximalSpectrum S → S),
      CompleteOrthogonalIdempotents e ∧
      (∀ m : MaximalSpectrum S, e m ∉ m.asIdeal) ∧
      (∀ m m' : MaximalSpectrum S, m ≠ m' → e m ∈ m'.asIdeal) ∧
      (∀ m : MaximalSpectrum S, IsLocalRing (S ⧸ Ideal.span {1 - e m})) := by
  classical
  let : Module.Finite R (ULift.{u} S) := Module.Finite.equiv (ULift.moduleEquiv (R := R)).symm
  obtain ⟨n, e', he', hlocal'⟩ := exists_completeOrthogonalIdempotents_lift.{u, v} R (ULift.{u} S)
  let lift : S ≃+* ULift.{u} S := ULift.ringEquiv.symm
  let e : Fin n → S := lift.symm ∘ e'
  have he : CompleteOrthogonalIdempotents e := he'.map lift.symm.toRingHom
  let I (i : Fin n) : Ideal S := Ideal.span {1 - e i}
  let localCorner (i : Fin n) : IsLocalRing (S ⧸ I i) := by
    let J : Ideal (ULift.{u} S) := Ideal.span {1 - e' i}
    let : IsLocalRing (ULift.{u} S ⧸ J) := hlocal' i
    have hJ : J = (I i).map lift.toRingHom := by
      simp only [I, J, Ideal.map_span, Set.image_singleton, map_sub, map_one,
        e, Function.comp_apply]
      rfl
    exact (Ideal.quotientEquiv (I i) J lift hJ).symm.isLocalRing
  let toMaximal (i : Fin n) : MaximalSpectrum S := by
    let : IsLocalRing (S ⧸ I i) := localCorner i
    exact ⟨(maximalIdeal (S ⧸ I i)).comap (Ideal.Quotient.mk (I i)),
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective⟩
  have complementMem (i : Fin n) : 1 - e i ∈ (toMaximal i).asIdeal := by
    let : IsLocalRing (S ⧸ I i) := localCorner i
    change Ideal.Quotient.mk (I i) (1 - e i) ∈ maximalIdeal (S ⧸ I i)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact Ideal.zero_mem _
  have notMem (i : Fin n) : e i ∉ (toMaximal i).asIdeal := by
    intro hi
    exact (toMaximal i).isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa only [sub_add_cancel] using (toMaximal i).asIdeal.add_mem (complementMem i) hi))
  have memOther (i j : Fin n) (hij : i ≠ j) : e i ∈ (toMaximal j).asIdeal := by
    have h := (toMaximal j).asIdeal.mul_mem_right (e i) (complementMem j)
    rwa [sub_mul, one_mul, he.ortho hij.symm, sub_zero] at h
  have hinjective : Function.Injective toMaximal := by
    intro i j hij
    by_contra hne
    exact notMem i (hij.symm ▸ memOther i j hne)
  have hsurjective : Function.Surjective toMaximal := by
    intro m
    have hex : ∃ i, e i ∉ m.asIdeal := by
      by_contra! hall
      have hsum : (∑ i, e i) ∈ m.asIdeal := m.asIdeal.sum_mem fun i _ => hall i
      exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (he.complete ▸ hsum))
    obtain ⟨i, hi⟩ := hex
    let : m.asIdeal.IsMaximal := m.isMaximal
    have hOne : Ideal.Quotient.mk m.asIdeal (e i) = 1 :=
      ((he.idem i).map (Ideal.Quotient.mk m.asIdeal)).eq_zero_or_one.resolve_left
        (fun h => hi (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have hI : I i ≤ m.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hOne, sub_self]))
    let : IsLocalRing (S ⧸ I i) := localCorner i
    let q := Ideal.Quotient.mk (I i)
    have hcomap : (m.asIdeal.map q).comap q = m.asIdeal := by
      rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
        Ideal.mk_ker, sup_eq_left.mpr hI]
    have hmax : (m.asIdeal.map q).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective
          m.isMaximal with htop | hmax
      · exact False.elim (m.isMaximal.ne_top (by
          simpa only [htop, Ideal.comap_top] using hcomap.symm))
      · exact hmax
    refine ⟨i, MaximalSpectrum.ext ?_⟩
    change (maximalIdeal (S ⧸ I i)).comap q = m.asIdeal
    rw [← eq_maximalIdeal hmax]
    exact hcomap
  let index : Fin n ≃ MaximalSpectrum S := Equiv.ofBijective toMaximal ⟨hinjective, hsurjective⟩
  let : Fintype (MaximalSpectrum S) := Fintype.ofEquiv (Fin n) index
  refine ⟨inferInstance, e ∘ index.symm, (CompleteOrthogonalIdempotents.equiv index.symm).mpr he,
    ?_, ?_, fun m => localCorner (index.symm m)⟩
  · intro m
    have h := notMem (index.symm m)
    change e (index.symm m) ∉ (index (index.symm m)).asIdeal at h
    simpa only [Function.comp_apply, index.apply_symm_apply] using h
  · intro m m' hne
    have h := memOther (index.symm m) (index.symm m') (fun h => hne (index.symm.injective h))
    change e (index.symm m) ∈ (index (index.symm m')).asIdeal at h
    simpa only [Function.comp_apply, index.apply_symm_apply] using h

end HenselianLocalRing
