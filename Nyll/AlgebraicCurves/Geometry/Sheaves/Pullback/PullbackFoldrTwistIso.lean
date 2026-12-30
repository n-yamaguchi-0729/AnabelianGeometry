/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow

/-! # Multiplicative restriction of ideal twists -/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

namespace TwistComparison

/-- The two modules are identified after pullback along the given map. -/
def Correspond (L : Y.Modules) (M : X.Modules) :=
  Nonempty ((pullback f).obj L ≅ M)

theorem pair {A B : Y.Modules} {C D : X.Modules}
    (a : Correspond f A C) (b : Correspond f B D) : Correspond f (A ⊗ B) (C ⊗ D) := by
  obtain ⟨e⟩ := a
  obtain ⟨g⟩ := b
  exact ⟨pullbackTensorObjIso f A B ≪≫ (e ⊗ᵢ g)⟩

theorem both {I : Y.IdealSheafData} {J : X.IdealSheafData}
    (a : I.IsInvertible) (b : J.IsInvertible) (e : I.comap f = J) :
    Correspond f I.invModule J.invModule ∧ Correspond f I.module J.module := by
  subst J
  have iso := IdealSheafData.IsInvertible.isIso_pullbackModuleComparison f a b
  exact ⟨IdealSheafData.IsInvertible.nonempty_pullback_invModule_iso f a b,
    ⟨@asIso _ _ _ _ _ iso⟩⟩

theorem foldCorrespond {ι : Type*} (l : List ι)
    (g : ι → Y.Modules → Y.Modules) (h : ι → X.Modules → X.Modules)
    {A : Y.Modules} {B : X.Modules} (base : Correspond f A B)
    (step : ∀ i L M, Correspond f L M → Correspond f (g i L) (h i M)) :
    Correspond f (l.foldr g A) (l.foldr h B) := by
  induction l with
  | nil => exact base
  | cons i l ih => exact step i _ _ ih

end TwistComparison

open TwistComparison in
theorem nonempty_pullback_foldr_twist_iso
    {X Y : Scheme.{u}} (f : X ⟶ Y) {m : ℕ} (K : Fin m → Y.IdealSheafData) (pos neg : Fin m → ℕ)
    {ι : Type*} [Fintype ι] (C : ι → Y.IdealSheafData) (aplus aminus : ι → ℕ)
    (hK : ∀ j, (K j).IsInvertible) (hC : ∀ F, (C F).IsInvertible)
    (hK' : ∀ j, ((K j).comap f).IsInvertible) (hC' : ∀ F, ((C F).comap f).IsInvertible) :
    Nonempty ((Scheme.Modules.pullback f).obj
        ((List.finRange m).foldr (fun j N => (K j ^ pos j).invModule ⊗ (K j ^ neg j).module ⊗ N)
          ((∏ F, C F ^ aplus F).invModule ⊗ (∏ F, C F ^ aminus F).module)) ≅
      (List.finRange m).foldr (fun j N => ((K j).comap f ^ pos j).invModule ⊗ ((K j).comap f ^ neg
        j).module ⊗ N)
        ((∏ F, (C F).comap f ^ aplus F).invModule ⊗ (∏ F, (C F).comap f ^ aminus F).module)) := by
  have products (a : ι → ℕ) := both f
    (I := ∏ i, C i ^ a i) (J := ∏ i, (C i).comap f ^ a i)
    (show (∏ i, C i ^ a i).IsInvertible from
      (IdealSheafData.invertibleSubmonoid Y).prod_mem fun i _ => (hC i).pow (a i))
    (show (∏ i, (C i).comap f ^ a i).IsInvertible from
      (IdealSheafData.invertibleSubmonoid X).prod_mem fun i _ => (hC' i).pow (a i))
    (by
      rw [Stacks.IdealSheaf.comap_finset_prod]
      exact Finset.prod_congr rfl fun i _ => Stacks.IdealSheaf.comap_pow (C i) f (a i))
  refine foldCorrespond f (List.finRange m)
    (fun j N => (K j ^ pos j).invModule ⊗ (K j ^ neg j).module ⊗ N)
    (fun j N => ((K j).comap f ^ pos j).invModule ⊗ ((K j).comap f ^ neg j).module ⊗ N)
    (pair f (products aplus).1 (products aminus).2) ?_
  intro j L M tail
  have atPower (n : ℕ) :=
    both f ((hK j).pow n) ((hK' j).pow n) (Stacks.IdealSheaf.comap_pow (K j) f n)
  exact pair f (atPower (pos j)).1 (pair f (atPower (neg j)).2 tail)

end AlgebraicGeometry.Scheme.Modules
