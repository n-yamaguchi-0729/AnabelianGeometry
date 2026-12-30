/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Function fields of dominant morphisms

A morphism with dense image between integral schemes sends the generic point
to the generic point.  Its map on local rings therefore gives the canonical
embedding of function fields.
An integral base change along an injective map into a field meets every nonempty open of the
original integral scheme at its generic point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A dense morphism between irreducible schemes sends the generic point to
the generic point. -/
theorem map_genericPoint_of_denseRange
    (f : Y ⟶ X) [IrreducibleSpace X] [IrreducibleSpace Y]
    (hf : DenseRange f) :
    f (genericPoint Y) = genericPoint X := by
  have : IsDominant f := ⟨hf⟩
  exact AlgebraicGeometry.map_genericPoint_of_isDominant f

/-- A morphism between irreducible schemes is dense exactly when it preserves generic points. -/
theorem denseRange_iff_map_genericPoint_eq
    (f : Y ⟶ X) [IrreducibleSpace X] [IrreducibleSpace Y] :
    DenseRange f ↔ f (genericPoint Y) = genericPoint X := by
  refine ⟨f.map_genericPoint_of_denseRange, fun h => ?_⟩
  rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← genericPoint_closure X]
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint Y, h⟩)

/-- The canonical map on function fields induced by a dense morphism of
integral schemes. -/
noncomputable abbrev denseFieldMap
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y] (hf : DenseRange f) :
    X.functionField →+* Y.functionField :=
  let : IsDominant f := ⟨hf⟩
  AlgebraicGeometry.functionFieldMap f

/-- Equal dense morphisms induce the same map of function fields
independently of the witnesses of density. -/
theorem functionFieldMap_congr [IsIntegral X] [IsIntegral Y]
    (f g : Y ⟶ X) (h : f = g) (hf : DenseRange f) (hg : DenseRange g) :
    f.denseFieldMap hf = g.denseFieldMap hg := by
  subst g
  rfl

/-- Pulling back an open section and taking its germ computes the canonical function-field map. -/
theorem functionFieldMap_germ
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y]
    (hf : DenseRange f) (U : X.Opens)
    (hU : genericPoint X ∈ U) (hU' : genericPoint Y ∈ f ⁻¹ᵁ U) (a : Γ(X, U)) :
    f.denseFieldMap hf ((X.presheaf.germ U (genericPoint X) hU).hom a) =
      (Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y) hU').hom ((f.app U).hom a) := by
  let : IsDominant f := ⟨hf⟩
  have h := f.germ_functionFieldMap (V := f ⁻¹ᵁ U) le_rfl hU hU'
  rw [Scheme.Hom.appLE_eq_app] at h
  exact ConcreteCategory.congr_hom h a

/-- On global sections, the function-field map of a dense morphism is the
map obtained by first pulling back the section and then taking its germ at
the generic point. -/
theorem functionFieldMap_comp_germToFunctionField_top
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y]
    (hf : DenseRange f) :
    let _ : Nonempty (⊤ : X.Opens) :=
      ⟨⟨Classical.choice (inferInstance : Nonempty X), by trivial⟩⟩
    let _ : Nonempty (⊤ : Y.Opens) :=
      ⟨⟨Classical.choice (inferInstance : Nonempty Y), by trivial⟩⟩
    (denseFieldMap f hf).comp (X.germToFunctionField ⊤).hom =
      (Y.germToFunctionField ⊤).hom.comp f.appTop.hom := by
  intro nonemptyX nonemptyY
  apply RingHom.ext
  intro a
  exact f.functionFieldMap_germ hf ⊤ (by trivial) (by trivial) a

/-- The algebra structure on the target function field induced by a dense
morphism of integral schemes. -/
@[reducible] noncomputable def functionFieldAlgebraOfDenseRange
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y]
    (hf : DenseRange f) :
    Algebra X.functionField Y.functionField :=
  (denseFieldMap f hf).toAlgebra

end Scheme.Hom

/-- The generic point after an injective base change to a field lies above every nonempty open. -/
theorem genericPoint_mem_preimage_comp_pullback_fst_of_injective_algebraMap
    {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsIntegral X]
    {Y : Scheme.{u}} [IsIntegral Y]
    (e₀ : Y ⟶ pullback c (Spec.map (CommRingCat.ofHom (algebraMap R K)))) [IsIso e₀]
    (U : X.Opens) (hU : (U : Set X).Nonempty) :
    genericPoint Y ∈ (e₀ ≫ pullback.fst c (Spec.map (CommRingCat.ofHom
      (algebraMap R K)))) ⁻¹ᵁ U := by
  let i : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let p := pullback.fst c i
  let : IsDomain R := hinj.isDomain (algebraMap R K)
  have hi : DenseRange i := by
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  let η := genericPoint (Spec (.of R))
  have hiη : Set.range i = {η} := by
    apply Set.range_eq_singleton
    intro x
    rw [Subsingleton.elim x (genericPoint (Spec (.of K)))]
    exact i.map_genericPoint_of_denseRange hi
  let s : ↥(pullback c i) := e₀ (genericPoint Y)
  have hs : (p ≫ c) s ∈ Set.range c ∩ ({η} : Set ↥(Spec (.of R))) := by
    rw [← hiη, ← Scheme.Pullback.range_fst_comp c i]
    exact ⟨s, rfl⟩
  have hη : η ∈ Set.range c := (Set.mem_singleton_iff.mp hs.2) ▸ hs.1
  have hc : DenseRange c := by
    rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← genericPoint_closure (Spec (.of R))]
    exact closure_mono (Set.singleton_subset_iff.mpr hη)
  have hp : genericPoint X ∈ Set.range p := by
    change genericPoint X ∈ Set.range (pullback.fst c i)
    rw [Scheme.Pullback.range_fst, hiη]
    exact Set.mem_singleton_iff.mpr (c.map_genericPoint_of_denseRange hc)
  obtain ⟨z, hz⟩ := hp
  obtain ⟨y, hy⟩ := e₀.homeomorph.surjective z
  change e₀ y = z at hy
  have hyU : y ∈ (e₀ ≫ p) ⁻¹ᵁ U := by
    change p (e₀ y) ∈ U
    rw [hy, hz]
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa only [Set.univ_inter] using hU)
  exact ((genericPoint_spec Y).mem_open_set_iff ((e₀ ≫ p) ⁻¹ᵁ U).isOpen).mpr
    ⟨y, Set.mem_univ _, hyU⟩

end AlgebraicGeometry
