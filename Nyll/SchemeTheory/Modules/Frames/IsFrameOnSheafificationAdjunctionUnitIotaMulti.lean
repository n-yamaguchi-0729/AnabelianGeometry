/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
import Nyll.SchemeTheory.Modules.Sections.SectionsGluing
import Mathlib.Tactic.Choose
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerTopBasis

/-! # The wedge of a basis generates the determinant

A map of section families which is locally injective and locally surjective
is bijective. For determinants the Stacks top exterior equivalence supplies
coordinates before sheafification, so both local tests follow from the unit.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.SheafifiedExteriorFrame
namespace AlgebraicGeometry.Scheme.Modules.Ws31H1

noncomputable section

variable {X : Scheme.{u}}

/-- Restriction of a section along an inclusion of opens. -/
abbrev res (M : X.Modules) {V W : X.Opens} (h : V ≤ W) : Γ(M, W) → Γ(M, V) :=
  M.presheaf.map (homOfLE h).op

lemma res_res (M : X.Modules) {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂)
    (s : Γ(M, W₁)) : res M h₃₂ (res M h₂₁ s) = res M (h₃₂.trans h₂₁) s :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE h₂₁).op (homOfLE h₃₂).op s).symm

private theorem localCriterion {P Q : X.Modules} {U : X.Opens}
    (F : ∀ V : X.Opens, V ≤ U → Γ(P, V) → Γ(Q, V))
    (nat : ∀ {W V} (h : W ≤ U) (k : V ≤ W) (a : Γ(P, W)),
      F V (k.trans h) (res P k a) = res Q k (F W h a))
    (separate : ∀ W (h : W ≤ U) (a b : Γ(P, W)), F W h a = F W h b →
      ∀ x ∈ W, ∃ V : X.Opens, ∃ k : V ≤ W, x ∈ V ∧ res P k a = res P k b)
    (lift : ∀ W (h : W ≤ U) (z : Γ(Q, W)), ∀ x ∈ W,
      ∃ V : X.Opens, ∃ k : V ≤ W, x ∈ V ∧ ∃ a : Γ(P, V), F V (k.trans h) a = res Q k z)
    (W : X.Opens) (h : W ≤ U) : Function.Bijective (F W h) := by
  have mono (A : X.Opens) (ha : A ≤ U) : Function.Injective (F A ha) := by
    intro a b hab
    choose V k mem agree using fun x : {z // z ∈ A} => separate A ha a b hab x.val x.property
    have cover : A ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, mem ⟨x, hx⟩⟩
    exact (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible P V A k cover).1 a b agree
  refine ⟨mono W h, fun z => ?_⟩
  choose V k mem a ha using fun x : {z // z ∈ W} => lift W h z x.val x.property
  have cover : W ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, mem ⟨x, hx⟩⟩
  have compat (x : {z // z ∈ W}) {B : X.Opens} (j : B ≤ V x) :
      F B (j.trans ((k x).trans h)) (res P j (a x)) = res Q (j.trans (k x)) z :=
    (nat ((k x).trans h) j (a x)).trans ((congrArg (res Q j) (ha x)).trans (res_res Q _ j z))
  obtain ⟨b, hb⟩ := (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible P V W k cover).2 a
    (fun x y => mono _ (inf_le_left.trans ((k x).trans h))
      ((compat x inf_le_left).trans (compat y inf_le_right).symm))
  refine ⟨b, (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible Q V W k cover).1 _ _ ?_⟩
  intro x
  exact (nat h (k x) b).symm.trans ((congrArg (F _ ((k x).trans h)) (hb x)).trans (ha x))

lemma exists_eq_smul_ιMulti {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] {n : ℕ} (b : Module.Basis (Fin n) A M) (x : ⋀[A]^n M) :
    ∃ r : A, x = r • exteriorPower.ιMulti A n b := by
  obtain ⟨r, rfl⟩ := (Stacks.ExteriorPower.topEquiv b).surjective x
  exact ⟨r, Stacks.ExteriorPower.topEquiv_apply b r⟩

variable (n : ℕ)

/-- The presheaf exterior power before sheafification. -/
abbrev pre (M : X.Modules) : X.PresheafOfModules := (presheafExteriorPower X n).obj M.val

/-- Send an exterior product to its associated sheaf section. -/
def toSh (M : X.Modules) (W : X.Opens) :
    (⋀[Γ(X, W)]^n Γ(M, W)) → Γ(det n M, W) := exteriorToSections n M W

/-- Restrict exterior products in the presheaf. -/
abbrev preMap (M : X.Modules) {W W' : X.Opens} (j : W' ⟶ W) :
    (⋀[Γ(X, W)]^n Γ(M, W)) → ⋀[Γ(X, W')]^n Γ(M, W') :=
  (pre n M).map j.op

lemma preMap_ιMulti (M : X.Modules) {W W' : X.Opens} (j : W' ⟶ W) (m : Fin n → Γ(M, W)) :
    preMap n M j (exteriorPower.ιMulti _ n m) =
      exteriorPower.ιMulti _ n (fun k => (M.presheaf.map j.op : Γ(M, W) ⟶ _) (m k)) :=
  PresheafOfModules.exteriorPower_map_ιMulti n M.val j.op m

lemma res_toSh (M : X.Modules) {W' W : X.Opens} (h : W' ≤ W) (w : ⋀[Γ(X, W)]^n Γ(M, W)) :
    res (det n M) h (toSh n M W w) = toSh n M W' (preMap n M (homOfLE h) w) :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre n M))
    (homOfLE h).op (show (pre n M).obj (op W) from w)).symm

variable {n}

theorem isFrameOn_toSh_ιMulti {M : X.Modules} {U : X.Opens} (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U), ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    IsFrameOn (M := det n M) (toSh n M U (exteriorPower.ιMulti _ n e)) U := by
  let d := exteriorPower.ιMulti Γ(X, U) n e
  let w (V : X.Opens) (h : V ≤ U) := preMap n M (homOfLE h) d
  have chart (V : X.Opens) (h : V ≤ U) :
      Function.Bijective fun r : Γ(X, V) => r • w V h := by
    obtain ⟨b, hb⟩ := he V h
    have coord : (fun r : Γ(X, V) => r • w V h) = ⇑(Stacks.ExteriorPower.topEquiv b) := by
      funext r
      unfold w d
      rw [preMap_ιMulti, Stacks.ExteriorPower.topEquiv_apply, funext hb]
    rw [coord]
    exact (Stacks.ExteriorPower.topEquiv b).bijective
  let F (V : X.Opens) (h : V ≤ U) (a : Γ(X, V)) := a • res (det n M) h (toSh n M U d)
  have express (V : X.Opens) (h : V ≤ U) (a : Γ(X, V)) :
      F V h a = toSh n M V (a • w V h) := by
    unfold F
    rw [res_toSh]
    exact ((exteriorToSections n M V).map_smul a (w V h)).symm
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (pre n M).presheaf
  intro W hW _
  refine localCriterion (P := 𝟙_ X.Modules) (Q := det n M) (U := U) F ?_ ?_ ?_ W hW
  · intro A B h k a
    exact ((Modules.map_smul (det n M) (homOfLE k) (show Γ(X, A) from a)
      (res (det n M) h (toSh n M U d))).trans
        (congrArg (fun z : Γ(det n M, B) => X.presheaf.map (homOfLE k).op a • z)
          (res_res _ h k _))).symm
  · intro A h a b hab x hx
    erw [express, express] at hab
    have eq := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) η (X := op A)
      (show (pre n M).presheaf.obj (op A) from (show Γ(X, A) from a) • w A h)
      (show (pre n M).presheaf.obj (op A) from (show Γ(X, A) from b) • w A h) hab
    obtain ⟨B, j, agree, mem⟩ := eq x hx
    refine ⟨B, j.le, mem, (chart B (j.le.trans h)).1 ?_⟩
    have restrict (r : Γ(X, A)) :
        preMap n M j (r • w A h) = X.presheaf.map j.op r • w B (j.le.trans h) := by
      refine ((pre n M).map_smul j.op r (w A h)).trans ?_
      exact congrArg (fun z : ⋀[Γ(X, B)]^n Γ(M, B) => X.presheaf.map j.op r • z)
        ((pre n M).map_comp_apply (homOfLE h).op j.op d).symm
    have localEq : preMap n M j ((show Γ(X, A) from a) • w A h) =
        preMap n M j ((show Γ(X, A) from b) • w A h) := agree
    exact (restrict a).symm.trans (localEq.trans (restrict b))
  · intro A h z x hx
    have surj : TopCat.Presheaf.IsLocallySurjective η :=
      (inferInstance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) η)
    obtain ⟨B, k, ⟨v, hv⟩, mem⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp surj A z x hx
    obtain ⟨r, hr⟩ := (chart B (k.trans h)).2 (show ⋀[Γ(X, B)]^n Γ(M, B) from v)
    exact ⟨B, k, mem, r, (express B (k.trans h) r).trans ((congrArg (toSh n M B) hr).trans hv)⟩

end

end AlgebraicGeometry.Scheme.Modules.Ws31H1

theorem _root_.AlgebraicGeometry.Scheme.Modules.isFrameOn_sheafificationAdjunction_unit_iotaMulti
    {X : Scheme.{u}} {n : ℕ} {M : X.Modules} {U : X.Opens} (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U), ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    Scheme.Modules.IsFrameOn (M := Scheme.Modules.det n M)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          ((Scheme.Modules.presheafExteriorPower X n).obj M.val)).app (op U)
        (show ((Scheme.Modules.presheafExteriorPower X n).obj M.val).obj (op U) from
          exteriorPower.ιMulti (M := Γ(M, U)) Γ(X, U) n e))
      U :=
  AlgebraicGeometry.Scheme.Modules.Ws31H1.isFrameOn_toSh_ιMulti e he
end AlgebraicCurves.Geometry.Sheaves.Proofs.SheafifiedExteriorFrame
