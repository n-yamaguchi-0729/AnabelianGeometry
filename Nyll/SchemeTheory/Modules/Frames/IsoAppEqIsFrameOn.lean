/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnUniqueIhomEvalEq
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality

/-! # Gluing an isomorphism from paired frames

Use the cover indexed by all admissible pairs, including different
pairs on the same open. Thus the gluing equations already specify the
value on every pair. Compatibility follows by evaluating on a frame.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.FrameIso
namespace AlgebraicGeometry

export _root_.AlgebraicGeometry (Scheme Scheme.Modules Scheme.Modules.IsFrameOn)

namespace FrameTorsorGlue

variable {X : Scheme.{u}} {P Q : X.Modules}

theorem map_le_refl {M : X.Modules} {W : X.Opens} (t : Γ(M, W)) :
    M.presheaf.map (homOfLE (le_refl W)).op t = t := by
  change M.presheaf.map (𝟙 (op W)) t = t
  rw [M.presheaf.map_id]
  rfl

theorem isUnit_of_isFrameOn_smul {M : X.Modules} {W : X.Opens} {p : Γ(M, W)} {u : Γ(X, W)}
    (hp : IsFrameOn p W) (hp' : IsFrameOn (u • p) W) : IsUnit u := by
  obtain ⟨v, hv, coord⟩ := hp.exists_isUnit_smul_eq hp' (le_refl W) le_rfl
  rw [← (hp le_rfl le_rfl).1 (show v • M.presheaf.map (homOfLE (le_refl W)).op p =
      u • M.presheaf.map (homOfLE (le_refl W)).op p by
    simpa only [map_le_refl] using coord)]
  exact hv

/-- Evaluation at a frame is bijective by the Stacks basis calculation. -/
noncomputable def frameEval {W : X.Opens} (p : Γ(P, W)) (hp : IsFrameOn p W) (Q : X.Modules) :
    Γ((ihom P).obj Q, W) ≃ Γ(Q, W) :=
  Equiv.ofBijective (ihomEval P Q W p) <|
    (Function.bijective_iff_existsUnique _).mpr (fun y => hp.existsUnique_ihomEval_eq y)

/-- The morphism carrying the chosen frame to the prescribed section. -/
noncomputable def theta {W : X.Opens} (p : Γ(P, W)) (hp : IsFrameOn p W) (q : Γ(Q, W)) :
    Γ((ihom P).obj Q, W) := (frameEval p hp Q).symm q

theorem ihomEval_theta {W : X.Opens} (p : Γ(P, W)) (hp : IsFrameOn p W) (q : Γ(Q, W)) :
    ihomEval P Q W p (theta p hp q) = q :=
  (frameEval p hp Q).apply_symm_apply q

theorem eq_theta {W : X.Opens} (p : Γ(P, W)) (hp : IsFrameOn p W) (q : Γ(Q, W))
    {θ : Γ((ihom P).obj Q, W)} (h : ihomEval P Q W p θ = q) : θ = theta p hp q :=
  (frameEval p hp Q).injective (h.trans (ihomEval_theta p hp q).symm)

theorem map_theta {W W' : X.Opens} (h : W' ≤ W) (p : Γ(P, W)) (hp : IsFrameOn p W) (q : Γ(Q, W))
    (hp' : IsFrameOn (P.presheaf.map (homOfLE h).op p) W') :
    ((ihom P).obj Q).presheaf.map (homOfLE h).op (theta p hp q) =
      theta (P.presheaf.map (homOfLE h).op p) hp' (Q.presheaf.map (homOfLE h).op q) := by
  exact eq_theta _ _ _ ((map_ihomEval (homOfLE h) p (theta p hp q)).symm.trans
    (congrArg (Q.presheaf.map (homOfLE h).op) (ihomEval_theta p hp q)))

theorem theta_indep {W : X.Opens} (p : Γ(P, W)) (hp : IsFrameOn p W) (q : Γ(Q, W))
    (u : Γ(X, W)) (hp' : IsFrameOn (u • p) W) :
    theta (u • p) hp' (u • q) = theta p hp q := by
  symm
  apply eq_theta
  rw [ihomEval_smul_left, ihomEval_theta]

theorem main (S : ∀ W : X.Opens, Set (Γ(P, W) × Γ(Q, W)))
    (hframe : ∀ (W : X.Opens) (pq : Γ(P, W) × Γ(Q, W)), pq ∈ S W →
      IsFrameOn pq.1 W ∧ IsFrameOn pq.2 W)
    (hcov : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ (S W).Nonempty)
    (hres : ∀ (W W' : X.Opens) (h : W' ≤ W) (pq : Γ(P, W) × Γ(Q, W)), pq ∈ S W →
      (P.presheaf.map (homOfLE h).op pq.1, Q.presheaf.map (homOfLE h).op pq.2) ∈ S W')
    (hunit : ∀ (W : X.Opens) (pq pq' : Γ(P, W) × Γ(Q, W)), pq ∈ S W → pq' ∈ S W →
      ∃ u : Γ(X, W), pq'.1 = u • pq.1 ∧ pq'.2 = u • pq.2) :
    ∃ e : P ≅ Q, ∀ (W : X.Opens) (pq : Γ(P, W) × Γ(Q, W)), pq ∈ S W → e.hom.app W pq.1 = pq.2 := by
  let I := Σ W : X.Opens, ↥(S W)
  let W : I → X.Opens := Sigma.fst
  let p (i : I) : Γ(P, W i) := i.2.val.1
  let q (i : I) : Γ(Q, W i) := i.2.val.2
  have hp (i : I) : IsFrameOn (p i) (W i) := (hframe _ _ i.2.property).1
  have hq (i : I) : IsFrameOn (q i) (W i) := (hframe _ _ i.2.property).2
  have cover : ⊤ ≤ ⨆ i, W i := by
    intro x _
    obtain ⟨V, hx, pair, member⟩ := hcov x
    exact Opens.mem_iSup.mpr ⟨⟨V, pair, member⟩, hx⟩
  let H := (ihom P).obj Q
  let sectionAt (i : I) : Γ(H, W i) := theta (p i) (hp i) (q i)
  have value (i : I) (V : X.Opens) (h : V ≤ W i) :
      ihomEval P Q V (P.presheaf.map (homOfLE h).op (p i))
        (H.presheaf.map (homOfLE h).op (sectionAt i)) =
        Q.presheaf.map (homOfLE h).op (q i) :=
    (map_ihomEval (homOfLE h) (p i) (sectionAt i)).symm.trans
      (congrArg (Q.presheaf.map (homOfLE h).op) (ihomEval_theta (p i) (hp i) (q i)))
  have compatible : TopCat.Presheaf.IsCompatible H.presheaf W sectionAt := by
    intro i j
    let V := W i ⊓ W j
    let a := homOfLE (inf_le_left : V ≤ W i)
    let b := homOfLE (inf_le_right : V ≤ W j)
    obtain ⟨u, hu, hv⟩ := hunit V _ _ (hres _ V a.le _ i.2.property)
      (hres _ V b.le _ j.2.property)
    change P.presheaf.map b.op (p j) = u • P.presheaf.map a.op (p i) at hu
    change Q.presheaf.map b.op (q j) = u • Q.presheaf.map a.op (q i) at hv
    apply (frameEval _ (((hp j).map b).mono b.le) Q).injective
    change ihomEval P Q V (P.presheaf.map b.op (p j)) (H.presheaf.map a.op (sectionAt i)) =
      ihomEval P Q V (P.presheaf.map b.op (p j)) (H.presheaf.map b.op (sectionAt j))
    rw [value j V b.le, hu, ihomEval_smul_left, value i V a.le, hv]
  let F : TopCat.Sheaf Ab X.carrier := ⟨H.presheaf, H.isSheaf⟩
  obtain ⟨t, ht, _⟩ := F.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top)
    cover sectionAt compatible
  let f := ihomGlobalSectionsEquiv P Q t
  have acts (i : I) : f.app (W i) (p i) = q i := by
    have eq : H.presheaf.map (homOfLE le_top).op t = sectionAt i := ht i
    exact (ihomGlobalSectionsEquiv_app_apply (M := P) (N := Q) t (W i) (p i)).trans
      ((congrArg (ihomEval P Q (W i) (p i)) eq).trans (ihomEval_theta (p i) (hp i) (q i)))
  have : IsIso f := isIso_of_isFrameOn_of_iSup_eq_top f W (top_unique cover) p q hp hq acts
  exact ⟨asIso f, fun V pair member => acts ⟨V, pair, member⟩⟩

end AlgebraicGeometry.FrameTorsorGlue

open _root_.AlgebraicGeometry
  _root_.AlgebraicCurves.Geometry.Sheaves.Proofs.FrameIso.AlgebraicGeometry in
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_iso_app_eq_of_isFrameOn_of_eq_smul
    {X : Scheme.{u}} {P Q : X.Modules} (S : ∀ W : X.Opens, Set (Γ(P, W) × Γ(Q, W)))
    (hframe : ∀ (W : X.Opens) (pq : Γ(P, W) × Γ(Q, W)), pq ∈ S W →
      Scheme.Modules.IsFrameOn pq.1 W ∧ Scheme.Modules.IsFrameOn pq.2 W)
    (hcov : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ (S W).Nonempty)
    (hres : ∀ (W W' : X.Opens) (h : W' ≤ W) (pq : Γ(P, W) × Γ(Q, W)), pq ∈ S W →
      (P.presheaf.map (homOfLE h).op pq.1, Q.presheaf.map (homOfLE h).op pq.2) ∈ S W')
    (hunit : ∀ (W : X.Opens) (pq pq' : Γ(P, W) × Γ(Q, W)), pq ∈ S W → pq' ∈ S W →
      ∃ u : Γ(X, W), pq'.1 = u • pq.1 ∧ pq'.2 = u • pq.2) :
    ∃ e : P ≅ Q, ∀ (W : X.Opens) (pq : Γ(P, W) × Γ(Q, W)), pq ∈ S W → e.hom.app W pq.1 = pq.2 := by
  exact FrameTorsorGlue.main S hframe hcov hres hunit
end AlgebraicCurves.Geometry.Sheaves.Proofs.FrameIso

attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom
  SheafOfModules.ihomSectionsEquivFamily_unit
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left
  AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply
  SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply
