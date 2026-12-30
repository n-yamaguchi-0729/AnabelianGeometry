/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleDegreeZero
import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0

/-!
# Global sections as ordered Čech zero-cocycles

The native augmentation identifies a global section with its ordered
Čech zero-cocycle by restricting to the original charts.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- A degree-zero cochain is a cocycle exactly when it comes from a unique global section. -/
theorem d_zero_ofModules_eq_zero_iff_existsUnique
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (M : V.Modules)
    (K : V.OrderedAffineCover) (c : (toOModulePresheaf π M).cochain K 0) :
    (toOModulePresheaf π M).d K 0 c = 0 ↔
      ∃! x : Γ(M, ⊤), ∀ s : K.Idx 0,
        c s = M.presheaf.map (homOfLE (le_top : K.inter s ≤ ⊤)).op x := by
  let F := toOModulePresheaf π M
  let a := Scheme.Modules.globalSectionsCechH0Equiv π M K
  constructor
  · intro hc
    let z : F.H0 K := ⟨c, LinearMap.mem_ker.mpr hc⟩
    have hcompare (x : Γ(M, ⊤)) :
        a x = z ↔ ∀ s : K.Idx 0, c s = (a x).val s := by
      constructor
      · intro hx s
        exact (congrArg (fun t : F.H0 K => t.val s) hx).symm
      · intro hx
        exact Subtype.ext (funext hx).symm
    exact (existsUnique_congr hcompare).mp (a.bijective.existsUnique z)
  · rintro ⟨x, hx, _⟩
    rw [show c = (a x).val from funext hx]
    exact LinearMap.mem_ker.mp (a x).property

end AlgebraicGeometry.OModulePresheaf
