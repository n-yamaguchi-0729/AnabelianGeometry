/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal

import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.BasicOpenUnionSections

/-! # Detecting bases on affine subopens

Represent a tuple of sections by the linear map synthesizing a section
from coefficients. Its inverse on affine charts gives compatible
coefficients even when the intersections are nonaffine.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_forall_exists_basis_map_eq_of_forall_isAffineOpen

namespace AlgebraicGeometry

export _root_.AlgebraicGeometry (Scheme IsAffineOpen Scheme.Modules)

namespace Scheme

export _root_.AlgebraicGeometry.Scheme (mk Γ isBasis_affineOpens Modules Opens Modules.map_smul)

namespace Modules

export _root_.AlgebraicGeometry.Scheme.Modules (presheaf isSheaf map_smul)

namespace RGlue

open _root_.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry


variable {X : Scheme.{u}} (M : X.Modules)

theorem res_sum_smul {U W : X.Opens} (h : W ≤ U) {d : ℕ} (c : Fin d → Γ(X, U)) (v : Fin d → Γ(M,
  U)) :
    M.presheaf.map (homOfLE h).op (∑ i, c i • v i) =
      ∑ i, X.presheaf.map (homOfLE h).op (c i) • M.presheaf.map (homOfLE h).op (v i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => M.map_smul (homOfLE h) (c i) (v i)

variable {V : X.Opens} {d : ℕ} (e : Fin d → Γ(M, V))
  (he : ∀ (W : X.Opens) (hW : W ≤ V), IsAffineOpen W →
    ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i))

/-- The type of affine open subsets contained in the given open subset. -/
abbrev ι (W : X.Opens) : Type u := { W' : X.Opens // W' ≤ W ∧ IsAffineOpen W' }

theorem cover (W : X.Opens) : W ≤ ⨆ i : ι W, i.val := by
  intro x hx
  obtain ⟨A, ⟨B, affine, rfl⟩, member, sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨B, sub, affine⟩, member⟩

private noncomputable def synthesis {W : X.Opens} (h : W ≤ V) :
    (Fin d → Γ(X, W)) →ₗ[Γ(X, W)] Γ(M, W) :=
  Fintype.linearCombination Γ(X, W) (fun i => M.presheaf.map (homOfLE h).op (e i))

private theorem restrict_synthesis {W A : X.Opens} (h : W ≤ V) (k : A ≤ W)
    (c : Fin d → Γ(X, W)) :
    synthesis M e (k.trans h) (fun i => X.presheaf.map (homOfLE k).op (c i)) =
      M.presheaf.map (homOfLE k).op (synthesis M e h c) := by
  simp only [synthesis, Fintype.linearCombination_apply, res_sum_smul,
    Stacks.AlgebraicGeometry.BasicOpenUnion.res_res]

include he in
private theorem affineBijective {W : X.Opens} (h : W ≤ V) (ha : IsAffineOpen W) :
    Function.Bijective (synthesis M e h) := by
  obtain ⟨b, hb⟩ := he W h ha
  have eq : synthesis M e h = b.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro c
    change synthesis M e h c = b.equivFun.symm c
    simp only [Module.Basis.equivFun_symm_apply, hb, synthesis, Fintype.linearCombination_apply]
  rw [eq]
  exact b.equivFun.symm.bijective

include he in
private theorem uniqueCoords {W : X.Opens} (h : W ≤ V) :
    Function.Injective (synthesis M e h) := by
  intro a b eq
  funext i
  apply (sectionsOnCoverEquiv (𝟙_ X.Modules) (fun j : ι W => j.val) W
    (fun j => j.property.1) (cover W)).injective
  apply Subtype.ext
  funext j
  have same := (affineBijective M e he (j.property.1.trans h) j.property.2).injective
    ((restrict_synthesis M e h j.property.1 a).trans
      ((congrArg (M.presheaf.map (homOfLE j.property.1).op) eq).trans
        (restrict_synthesis M e h j.property.1 b).symm))
  exact congrFun same i

include he in
theorem exists_coords (W : X.Opens) (hW : W ≤ V) (s : Γ(M, W)) :
    ∃ c : Fin d → Γ(X, W), ∑ i, c i • M.presheaf.map (homOfLE hW).op (e i) = s := by
  let A (j : ι W) := j.val
  let r (j : ι W) := j.property.1
  choose c hc using fun j : ι W => (affineBijective M e he ((r j).trans hW) j.property.2).surjective
    (M.presheaf.map (homOfLE (r j)).op s)
  have evalAt (j : ι W) (B : X.Opens) (k : B ≤ A j) :
      synthesis M e ((k.trans (r j)).trans hW) (fun i => X.presheaf.map (homOfLE k).op (c j i)) =
        M.presheaf.map (homOfLE (k.trans (r j))).op s :=
    (restrict_synthesis M e ((r j).trans hW) k (c j)).trans
      ((congrArg (M.presheaf.map (homOfLE k).op) (hc j)).trans
        (Stacks.AlgebraicGeometry.BasicOpenUnion.res_res M (r j) k s))
  let O : X.Modules := 𝟙_ X.Modules
  let E := sectionsOnCoverEquiv O A W r (cover W)
  have compatible (i : Fin d) : TopCat.Presheaf.IsCompatible O.presheaf A (fun j => c j i) := by
    intro j k
    have both := (evalAt j (A j ⊓ A k) inf_le_left).trans
      (evalAt k (A j ⊓ A k) inf_le_right).symm
    exact congrFun (uniqueCoords M e he (((inf_le_left : A j ⊓ A k ≤
      A j).trans (r j)).trans hW) both) i
  let family (i : Fin d) : {x : ∀ j, Γ(O, A j) // TopCat.Presheaf.IsCompatible O.presheaf A x} :=
    ⟨fun j => c j i, compatible i⟩
  let a (i : Fin d) : Γ(X, W) := E.symm (family i)
  have recover (j : ι W) : (fun i => X.presheaf.map (homOfLE (r j)).op (a i)) = c j :=
    funext fun i => congrFun (congrArg Subtype.val (E.apply_symm_apply (family i))) j
  refine ⟨a, ?_⟩
  change synthesis M e hW a = s
  apply (sectionsOnCoverEquiv M A W r (cover W)).injective
  apply Subtype.ext
  funext j
  exact (restrict_synthesis M e hW (r j) a).symm.trans
    ((congrArg (synthesis M e ((r j).trans hW)) (recover j)).trans (hc j))

include he in
theorem main (W : X.Opens) (hW : W ≤ V) :
    ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i,
      b i = M.presheaf.map (homOfLE hW).op (e i) := by
  have bij : Function.Bijective (synthesis M e hW) :=
    ⟨uniqueCoords M e he hW, exists_coords M e he W hW⟩
  let coords := (LinearEquiv.ofBijective (synthesis M e hW) bij).symm
  refine ⟨Module.Basis.ofEquivFun coords, fun i => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  change Fintype.linearCombination Γ(X, W) (fun j => M.presheaf.map (homOfLE hW).op (e j))
    (Pi.single i 1) = _
  rw [Fintype.linearCombination_apply_single, one_smul]

end AlgebraicGeometry.Scheme.Modules.RGlue

theorem _root_.AlgebraicGeometry.Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen
    {X : Scheme.{u}} (M : X.Modules) {V : X.Opens} {d : ℕ} (e : Fin d → Γ(M, V))
    (he : ∀ (W : X.Opens) (hW : W ≤ V), IsAffineOpen W →
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    ∀ (W : X.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i) :=
  fun W hW => AlgebraicGeometry.Scheme.Modules.RGlue.main M e he W hW
end Scheme_Modules_forall_exists_basis_map_eq_of_forall_isAffineOpen
end AlgebraicCurves.Geometry.Sheaves.Proofs
