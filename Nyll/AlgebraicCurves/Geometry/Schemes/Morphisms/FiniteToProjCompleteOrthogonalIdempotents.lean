/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.Choose
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.FiniteCoproduct
import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Basic
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Finite
import StacksFrontier.AlgebraicGeometry.Limits.CoproductUniversal

/-! # Combining finite morphisms into projective spectra

The coordinate evaluations on a finite product of graded rings are surjective.
Stacks 01N0 embeds all the projective spectra as closed subschemes of one
projective spectrum. We need no description of the intersections of these
closed subschemes. On the source, the idempotents give a coproduct diagram.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DirectSum

universe u

namespace AlgebraicGeometry

namespace CommonProj

variable {I : Type} (A : I → Type u) [∀ i, CommRing (A i)]
  {σ : I → Type u} [∀ i, SetLike (σ i) (A i)] [∀ i, AddSubgroupClass (σ i) (A i)]
  (B : ∀ i, ℕ → σ i)

private def part (n : ℕ) : AddSubgroup (∀ i, A i) where
  carrier := {x | ∀ i, x i ∈ B i n}
  zero_mem' := fun i => zero_mem (B i n)
  neg_mem' := fun h i => neg_mem (h i)
  add_mem' := fun hx hy i => add_mem (hx i) (hy i)

private def component (i : I) (n : ℕ) : part A B n →+ B i n where
  toFun x := ⟨x.val i, x.property i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable [∀ i, GradedRing (B i)]

private theorem unique : Function.Injective (DirectSum.coeAddMonoidHom (part A B)) := by
  have natural (i : I) : (DirectSum.coeAddMonoidHom (B i)).comp (DirectSum.map (component A B i)) =
      (Pi.evalAddMonoidHom A i).comp (DirectSum.coeAddMonoidHom (part A B)) := by
    refine DirectSum.addHom_ext fun n x => ?_
    rw [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    rfl
  intro x y h
  apply DirectSum.ext
  intro n
  apply Subtype.ext
  funext i
  have e : DirectSum.map (component A B i) x = DirectSum.map (component A B i) y := by
    have bij : Function.Bijective (DirectSum.coeAddMonoidHom (B i)) :=
      Decomposition.isInternal (B i)
    apply bij.injective
    exact (DFunLike.congr_fun (natural i) x).trans
      ((congrArg (Pi.evalAddMonoidHom A i) h).trans (DFunLike.congr_fun (natural i) y).symm)
  have hni := congrArg (fun z : ⨁ n, B i n => z n) e
  simp only [DirectSum.map_apply] at hni
  exact congrArg Subtype.val hni

private theorem spanning [Finite I] :
    Function.Surjective (DirectSum.coeAddMonoidHom (part A B)) := by
  classical
  let _ := Fintype.ofFinite I
  let add := DirectSum.coeAddMonoidHom (part A B)
  have each (i : I) (a : A i) : Pi.single i a ∈ add.range := by
    refine Decomposition.inductionOn (B i) (motive := fun b => Pi.single i b ∈ add.range)
      ?_ ?_ ?_ a
    · rw [Pi.single_zero]
      exact add.range.zero_mem
    · intro n b
      have mem : Pi.single i (b : A i) ∈ part A B n := by
        intro j
        by_cases e : j = i
        · subst j
          rw [Pi.single_eq_same]
          exact b.property
        rw [Pi.single_eq_of_ne e]
        exact zero_mem _
      exact ⟨DirectSum.of _ n ⟨_, mem⟩, DirectSum.coeAddMonoidHom_of (part A B) _ _⟩
    · intro b c hb hc
      rw [Pi.single_add]
      exact add.range.add_mem hb hc
  intro x
  change x ∈ add.range
  exact (Finset.univ_sum_single x) ▸
    add.range.sum_mem (fun i _ => each i (x i))

@[instance_reducible] private def productGrading [Fintype I] : GradedRing (part A B) where
  one_mem := fun i => SetLike.one_mem_graded (B i)
  mul_mem _ _ _ _ ha hb i := SetLike.mul_mem_graded (ha i) (hb i)
  toDecomposition := DirectSum.IsInternal.chooseDecomposition (part A B)
    ⟨unique A B, spanning A B⟩

private theorem closed [Fintype I] (i : I) :
    let : GradedRing (part A B) := productGrading A B
    ∃ j : Proj (B i) ⟶ Proj (part A B), IsClosedImmersion j := by
  classical
  intro _
  let ev : part A B →+*ᵍ B i :=
    { Pi.evalRingHom A i with map_mem := fun hx => hx i }
  have onto : Function.Surjective ev := fun x => ⟨Pi.single i x, Pi.single_eq_same i x⟩
  have pos : HomogeneousIdeal.irrelevant (B i) ≤
      (HomogeneousIdeal.irrelevant (part A B)).map ev := by
    rw [HomogeneousIdeal.irrelevant_le]
    intro n hn x hx
    obtain ⟨b, hb, rfl⟩ := ev.exists_mem_of_surjective onto (show x ∈ B i n from hx)
    change ev b ∈ ((HomogeneousIdeal.irrelevant (part A B)).map ev).toIdeal
    rw [HomogeneousIdeal.toIdeal_map]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (part A B) hn hb)
  exact ⟨Proj.map ev pos, Proj.isClosedImmersion_map_of_surjective pos onto⟩

private theorem coproduct {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [Fintype I] (e : I → R) (he : CompleteOrthogonalIdempotents e) :
    IsIso (Sigma.desc fun i => pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (e i)))))) := by
  let j (i : I) := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (e i))))
  let q (i : I) := pullback.fst f (j i)
  have mem (i : I) (x : X) : x ∈ (q i).opensRange ↔ e i ∉ (f x).asIdeal := by
    change x ∈ Set.range (pullback.fst f (j i)) ↔ _
    rw [IsOpenImmersion.range_pullbackFst, Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange]
    have eq : Set.range (j i) = (PrimeSpectrum.basicOpen (e i) : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away (e i)) (e i)
    rw [eq]
    rfl
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk X q)).mp
  refine nonempty_isColimit_cofanMk_of q ?_ ?_
  · apply top_unique
    intro x _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    by_contra h
    have all (i : I) : e i ∈ (f x).asIdeal :=
      Classical.byContradiction fun hi => h ⟨i, (mem i x).mpr hi⟩
    have sum : (∑ i, e i) ∈ (f x).asIdeal := Ideal.sum_mem _ fun i _ => all i
    rw [he.complete] at sum
    exact (f x).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr sum)
  · intro i k ne
    apply TopologicalSpace.Opens.coe_disjoint.mp
    apply Set.disjoint_left.mpr
    intro x hi hk
    have zero : e i * e k ∈ (f x).asIdeal := (he.ortho ne).symm ▸ Ideal.zero_mem _
    exact ((f x).isPrime.mem_or_mem zero).elim ((mem i x).mp hi) ((mem k x).mp hk)

end CommonProj

theorem exists_isFinite_to_proj_of_completeOrthogonalIdempotents
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) {m : ℕ} (e : Fin m → R)
    (he : CompleteOrthogonalIdempotents e)
    (hfin : ∀ i : Fin m, ∃ (A σ : Type u) (_ : CommRing A) (_ : SetLike σ A) (_ : AddSubgroupClass
      σ A) (𝒜 : ℕ → σ)
      (_ : GradedRing 𝒜)
      (ι : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (e i))))) ⟶
        Proj 𝒜),
      IsFinite ι) :
    ∃ (A σ : Type u) (_ : CommRing A) (_ : SetLike σ A) (_ : AddSubgroupClass σ A) (𝒜 : ℕ → σ)
      (_ : GradedRing 𝒜) (ι : X ⟶ Proj 𝒜), IsFinite ι := by
  classical
  choose A σ rings sets subgroups B graded q finite using hfin
  let : ∀ i, CommRing (A i) := rings
  let : ∀ i, SetLike (σ i) (A i) := sets
  let : ∀ i, AddSubgroupClass (σ i) (A i) := subgroups
  let : ∀ i, GradedRing (B i) := graded
  let G := CommonProj.part A B
  let : GradedRing G := CommonProj.productGrading A B
  have embeddings (i : Fin m) : ∃ j : Proj (B i) ⟶ Proj G, IsClosedImmersion j :=
    CommonProj.closed A B i
  choose j hj using embeddings
  let leg (i : Fin m) := q i ≫ j i
  let p (i : Fin m) := pullback.fst f
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (e i)))))
  have : IsIso (Sigma.desc p) := CommonProj.coproduct f e he
  have : ∀ i, IsFinite (leg i) := by
    intro i
    have : IsClosedImmersion (j i) := hj i
    have : IsFinite (q i) := finite i
    exact inferInstanceAs (IsFinite (q i ≫ j i))
  refine ⟨∀ i, A i, AddSubgroup (∀ i, A i), inferInstance, inferInstance, inferInstance, G,
    inferInstance, inv (Sigma.desc p) ≫ Sigma.desc leg, ?_⟩
  infer_instance

end AlgebraicGeometry

end
