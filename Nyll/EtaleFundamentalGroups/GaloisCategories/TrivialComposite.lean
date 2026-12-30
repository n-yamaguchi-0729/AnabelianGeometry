/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Galois.Decomposition
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.TrivialComposite
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.InducedHomTrivialComposite
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.FiberFunctor
import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness

/-!
# Trivial composites of functors of Galois categories

The composite homomorphism on automorphism groups induced by two composable
functors is trivial exactly when every object in the image of the composite
functor is a finite coproduct of terminal objects.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ x₁ x₂ w

noncomputable section

open CategoryTheory Limits
open scoped FintypeCatDiscrete

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable {C' : Type v₁} [Category.{v₂} C'] [GaloisCategory C']
variable {C'' : Type x₁} [Category.{x₂} C''] [GaloisCategory C'']
variable {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
variable {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F']
variable {F'' : C'' ⥤ FintypeCat.{w}} [FiberFunctor F'']
variable (H : C ⥤ C') (H' : C' ⥤ C'')

/-- Convert the finite ordinal presentation in Stacks into an isomorphism
from a coproduct indexed by any finite type, and conversely. -/
theorem terminal_coproduct_iff_iso (Z : C'') :
    IsFiniteCoproductOfTerminal Z ↔
      ∃ (ι : Type) (_ : Finite ι), Nonempty ((∐ fun _ : ι => ⊤_ C'') ≅ Z) := by
  classical
  constructor
  · rintro ⟨n, A, i, terminal, ⟨colim⟩⟩
    let component (j : Fin n) : ⊤_ C'' ≅ A j :=
      terminalIsTerminal.uniqueUpToIso (terminal j).some
    let total : (∐ A) ≅ Z := colimit.isoColimitCocone ⟨Cofan.mk Z i, colim⟩
    exact ⟨Fin n, inferInstance, ⟨Sigma.mapIso component ≪≫ total⟩⟩
  · rintro ⟨ι, finite, ⟨e⟩⟩
    let : Fintype ι := Fintype.ofFinite ι
    let A := fun _ : Fin (Fintype.card ι) => ⊤_ C''
    let total : (∐ A) ≅ Z :=
      Sigma.reindex (Fintype.equivFin ι).symm (fun _ => ⊤_ C'') ≪≫ e
    let i := fun j => Sigma.ι A j ≫ total.hom
    refine ⟨Fintype.card ι, A, i, fun _ => ⟨terminalIsTerminal⟩, ?_⟩
    have original : IsColimit (Cofan.mk (∐ A) (Sigma.ι A)) :=
      colimit.isColimit (Discrete.functor A)
    exact ⟨IsColimit.ofIsoColimit original (Cofan.ext total (fun _ => rfl))⟩

/-- Forgetting continuity detects equality with the trivial homomorphism. -/
theorem comp_eq_one_iff_monoidHom
    {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G₃]
    (h : G₂ →ₜ* G₃) (g : G₁ →ₜ* G₂) :
    h.comp g = 1 ↔ h.toMonoidHom.comp g.toMonoidHom = 1 := by
  constructor
  · exact fun eq => congrArg (fun f : G₁ →ₜ* G₃ => f.toMonoidHom) eq
  · exact fun eq => ContinuousMonoidHom.ext fun x => DFunLike.congr_fun eq x

private theorem fixed_smul_decomposition
    (Z : C'')
    (hfixed : ∀ (a : Aut F'') (x : F''.obj Z), a • x = x) :
    ∃ (ι : Type) (_ : Finite ι),
      Nonempty ((∐ fun _ : ι => ⊤_ C'') ≅ Z) := by
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F'') :=
    FiberFunctor.isGaloisCategory_incl F''
  obtain ⟨ι, hfin, f, e, hf⟩ :=
    has_decomp_connected_components' Z
  have hterm (i : ι) : IsTerminal (f i) := by
    let : IsConnected (f i) := hf i
    let q : f i ⟶ Z := Sigma.ι f i ≫ e.hom
    have : Mono q := mono_comp _ _
    have hqinj : Function.Injective (F''.map q) :=
      (CategoryTheory.IsGaloisCategory.mono_iff_injective
        (setValuedFiberFunctor F'') q).mp inferInstance
    have hsub : Subsingleton (F''.obj (f i)) := ⟨by
      intro y z
      obtain ⟨a, ha⟩ :=
        (inferInstance :
          MulAction.IsPretransitive (Aut F'') (F''.obj (f i))).exists_smul_eq
            y z
      apply hqinj
      rw [← ha, ← mulAction_naturality F'' a q y]
      exact (hfixed a (F''.map q y)).symm⟩
    let u : Unique (F''.obj (f i)) := uniqueOfSubsingleton (Classical.arbitrary _)
    exact ((CategoryTheory.isTerminal_iff_unique_fiber (setValuedFiberFunctor F'') (f i)).mpr
      ⟨u⟩).some
  exact ⟨ι, hfin,
    ⟨Sigma.mapIso
      (fun i => terminalIsTerminal.uniqueUpToIso (hterm i)) ≪≫ e⟩⟩

private theorem coproduct_terminal_smul_eq
    {ι : Type} [Finite ι]
    (a : Aut F'') (x : F''.obj (∐ fun _ : ι => ⊤_ C'')) :
    a • x = x := by
  let f : ι → C'' := fun _ => ⊤_ C''
  let c : Cofan f := Cofan.mk (∐ f) (Sigma.ι f)
  have hc : IsColimit c := colimit.isColimit (Discrete.functor f)
  let s : Cocone (Discrete.functor f ⋙ F'') := F''.mapCocone c
  have hs : IsColimit s := isColimitOfPreserves F'' hc
  obtain ⟨⟨i⟩, y, hy⟩ := Concrete.isColimit_exists_rep _ hs x
  change F''.map (Sigma.ι (fun _ : ι => ⊤_ C'') i) y = x at hy
  subst x
  rw [mulAction_naturality]
  congr 1
  have hterm : IsTerminal (F''.obj (⊤_ C'')) :=
    terminalIsTerminal.isTerminalObj F'' (⊤_ C'')
  let : Unique (F''.obj (⊤_ C'')) :=
    Concrete.uniqueOfTerminalOfPreserves (F''.obj (⊤_ C'')) hterm
  exact Subsingleton.elim _ _

private theorem terminal_coproduct_iso_smul_eq
    {Z : C''}
    (hZ : ∃ (ι : Type) (_ : Finite ι),
      Nonempty ((∐ fun _ : ι => ⊤_ C'') ≅ Z))
    (a : Aut F'') (x : F''.obj Z) :
    a • x = x := by
  obtain ⟨ι, hfin, ⟨e⟩⟩ := hZ
  let y : F''.obj (∐ fun _ : ι => ⊤_ C'') := (F''.mapIso e).inv x
  have hy : a • y = y :=
    coproduct_terminal_smul_eq (F'' := F'') a y
  have hmap : F''.map e.hom y = x :=
    FintypeCat.inv_hom_id_apply (F''.mapIso e) x
  calc
    a • x = a • F''.map e.hom y := congrArg (a • ·) hmap.symm
    _ = F''.map e.hom (a • y) := mulAction_naturality F'' a e.hom y
    _ = F''.map e.hom y := congrArg (F''.map e.hom) hy
    _ = x := hmap

/--
An object of a Galois category is a finite coproduct of terminal objects
exactly when every automorphism of a fiber functor fixes every point of its
fiber.
-/
theorem exists_iso_finite_coproduct_terminal_iff_fixed
    (Z : C'') :
    (∃ (ι : Type) (_ : Finite ι),
      Nonempty ((∐ fun _ : ι => ⊤_ C'') ≅ Z)) ↔
      ∀ (a : Aut F'') (x : F''.obj Z), a • x = x :=
  ⟨fun hZ ↦ terminal_coproduct_iso_smul_eq (F'' := F'') hZ,
    fixed_smul_decomposition (F'' := F'') Z⟩

/--
The composite homomorphism on automorphism groups is trivial exactly when
every object in the image of the composite functor is a finite coproduct of
terminal objects.
-/
@[stacks 0BS8]
theorem autHomOfCompIso_comp_eq_one_iff
    (t : H ⋙ F' ≅ F) (t' : H' ⋙ F'' ≅ F') :
    (autHomOfCompIso H t).comp (autHomOfCompIso H' t') = 1 ↔
      ∀ X : C, ∃ (ι : Type) (_ : Finite ι),
        Nonempty ((∐ fun _ : ι => ⊤_ C'') ≅ (H ⋙ H').obj X) := by
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F) :=
    FiberFunctor.isGaloisCategory_incl F
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F') :=
    FiberFunctor.isGaloisCategory_incl F'
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F'') :=
    FiberFunctor.isGaloisCategory_incl F''
  rw [comp_eq_one_iff_monoidHom]
  exact (inducedHom_comp_eq_one_iff_forall_isFiniteCoproductOfTerminal
    F F' F'' H H' t t').trans (forall_congr' fun _ => terminal_coproduct_iff_iso _)

end CategoryTheory.PreGaloisCategory
