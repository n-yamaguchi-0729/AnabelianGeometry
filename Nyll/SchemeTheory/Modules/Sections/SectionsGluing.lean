/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Recovering sections from restriction data

Evaluation at the largest open identifies compatible families with global
sections. For a cover of any open the analogous restriction map is a
bijection onto families agreeing on the pairwise intersections.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-- Compatible local sections on a covering family, with no choice of gluing data. -/
noncomputable def sectionsOnCoverEquiv
    {X : Scheme.{u}} (M : X.Modules) {ι : Type v} (U : ι → X.Opens) (V : X.Opens)
    (hUV : ∀ i, U i ≤ V) (hV : V ≤ ⨆ i, U i) :
    Γ(M, V) ≃ {s : ∀ i, Γ(M, U i) // TopCat.Presheaf.IsCompatible M.presheaf U s} := by
  let r (x : Γ(M, V)) (i : ι) := M.presheaf.map (homOfLE (hUV i)).op x
  have overlap (x : Γ(M, V)) : TopCat.Presheaf.IsCompatible M.presheaf U (r x) := by
    intro i j
    exact (PresheafOfModules.map_comp_apply M.val (homOfLE (hUV i)).op
      (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op x).symm.trans
      (PresheafOfModules.map_comp_apply M.val (homOfLE (hUV j)).op
        (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op x)
  refine Equiv.ofBijective (fun x => ⟨r x, overlap x⟩)
    ((Function.bijective_iff_existsUnique _).mpr ?_)
  intro s
  let F : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩
  obtain ⟨x, hx, unique⟩ := F.existsUnique_gluing' U V (fun i => homOfLE (hUV i))
    hV s.val s.property
  exact ⟨x, Subtype.ext (funext hx), fun y hy => unique y (congrFun (congrArg Subtype.val hy))⟩

theorem eq_of_forall_map_homOfLE_eq_and_exists_of_compatible
    {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (U : ι → X.Opens) (V : X.Opens)
    (hUV : ∀ i, U i ≤ V) (hV : V ≤ ⨆ i, U i) :
    (∀ s t : Γ(M, V),
        (∀ i, M.presheaf.map (homOfLE (hUV i)).op s =
          M.presheaf.map (homOfLE (hUV i)).op t) → s = t) ∧
      (∀ v : ∀ i, Γ(M, U i),
        (∀ i j, M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (v i) =
            M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (v j)) →
          ∃ s : Γ(M, V), ∀ i, M.presheaf.map (homOfLE (hUV i)).op s = v i) := by
  let E := sectionsOnCoverEquiv M U V hUV hV
  refine ⟨fun _ _ agree => E.injective (Subtype.ext (funext agree)), ?_⟩
  intro v hv
  let family : {s : ∀ i, Γ(M, U i) // TopCat.Presheaf.IsCompatible M.presheaf U s} := ⟨v, hv⟩
  exact ⟨E.symm family, congrFun (congrArg Subtype.val (E.apply_symm_apply family))⟩

end AlgebraicGeometry.Scheme.Modules
