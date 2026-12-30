/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import StacksFrontier.AlgebraicGeometry.SheafDescent.Basic

/-! # Evaluation on a local basis -/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {P Q : X.Modules} {V : X.Opens}

/-- Multiply each restriction of q by the Stacks coordinate of the input. -/
private noncomputable def familyFromBasis
    (t : Stacks.SheafDescent.Trivialization X.presheaf P.val V) (q : Γ(Q, V)) :
    PresheafOfModules.InternalHom.naturalFamilies ((toPMod X).obj P) ((toPMod X).obj Q) (op V) := by
  let F : PresheafOfModules.InternalHom.PiFamily ((toPMod X).obj P) ((toPMod X).obj Q) (op V) :=
    fun Y f =>
      (LinearMap.toSpanSingleton Γ(X, Y.unop) Γ(Q, Y.unop) (Q.presheaf.map f q)).comp
        (t.θ Y.unop f.unop).toLinearMap
  refine ⟨F, ?_⟩
  intro A B f g x
  change Q.presheaf.map g.unop.op
      ((show Γ(X, A.unop) from t.θ A.unop f.unop x) • (show Γ(Q, A.unop) from Q.presheaf.map f q)) =
    (show Γ(X, B.unop) from t.θ B.unop (g.unop ≫ f.unop) (P.val.map g.unop.op x)) •
        (show Γ(Q, B.unop) from Q.presheaf.map (f ≫ g) q)
  rw [Q.map_smul, t.θ_naturality f.unop g.unop x]
  exact congrArg (fun y : Γ(Q, B.unop) =>
    (show Γ(X, B.unop) from X.presheaf.map g (t.θ A.unop f.unop x)) • y)
    (PresheafOfModules.map_comp_apply Q.val f g q).symm

/-- A Stacks trivialization identifies internal hom sections by their value on the basis. -/
theorem existsUnique_ihomEval_basis
    (t : Stacks.SheafDescent.Trivialization X.presheaf P.val V) (q : Γ(Q, V)) :
    ∃! θ : Γ((ihom P).obj Q, V), ihomEval P Q V t.basis θ = q := by
  let E := SheafOfModules.ihomSectionsEquivFamily X.sheaf.obj X.ringCatSheaf.property P Q (op V)
  let θ := E.symm (familyFromBasis t q)
  have value : ihomEval P Q V t.basis θ = q := by
    change (E θ).val (𝟙 (op V)) t.basis = q
    have eval : E θ = familyFromBasis t q := E.apply_symm_apply _
    rw [eval]
    change (show Γ(X, V) from t.θ V (𝟙 V) t.basis) •
      (show Γ(Q, V) from Q.presheaf.map (𝟙 (op V)) q) = q
    have coord : (show Γ(X, V) from t.θ V (𝟙 V) t.basis) = 1 := t.θ_basis
    rw [coord, one_smul, Q.presheaf.map_id]
    rfl
  refine ⟨θ, value, ?_⟩
  intro φ hφ
  apply ihom_sections_ext
  intro W i x
  have splitAt : x = (show Γ(X, W) from t.θ W i x) •
      (show Γ(P, W) from P.presheaf.map i.op t.basis) :=
    t.eq_smul_basisAt i x
  erw [splitAt, ihomEval_smul_left, ihomEval_smul_left, ← map_ihomEval, ← map_ihomEval, hφ, value]

theorem IsFrameOn.existsUnique_ihomEval_eq {p : Γ(P, V)}
    (hp : IsFrameOn p V) (q : Γ(Q, V)) :
    ∃! θ : Γ((ihom P).obj Q, V), ihomEval P Q V p θ = q := by
  let t := hp.toTrivialization (W := V) le_rfl le_rfl
  have basis : (t.basis : Γ(P, V)) = p := by
    change (1 : Γ(X, V)) • P.presheaf.map (𝟙 (op V)) p = p
    rw [one_smul, P.presheaf.map_id]
    rfl
  have result := existsUnique_ihomEval_basis (P := P) t q
  rw [basis] at result
  exact result

/-- A local map that takes a frame to a frame generates the internal hom.
Evaluation on each restriction identifies its scalar multiples with those
of the target frame. -/
theorem IsFrameOn.ihom_of_eval {p : Γ(P, V)} {θ : Γ((ihom P).obj Q, V)}
    (hp : IsFrameOn p V) (hq : IsFrameOn (ihomEval P Q V p θ) V) :
    IsFrameOn θ V := by
  intro W i j
  let f := homOfLE i
  let ev := ihomEval P Q W (P.presheaf.map f.op p)
  have hf : Function.Bijective ev :=
    (Function.bijective_iff_existsUnique _).mpr fun q =>
      ((hp.map f).mono i).existsUnique_ihomEval_eq q
  apply (Function.Bijective.of_comp_iff' hf
    (fun a : Γ(X, W) => a • ((ihom P).obj Q).presheaf.map f.op θ)).mp
  have eq : ev ∘ (fun a : Γ(X, W) => a • ((ihom P).obj Q).presheaf.map f.op θ) =
      (fun a : Γ(X, W) => a • Q.presheaf.map f.op (ihomEval P Q V p θ)) := by
    funext a
    exact (ihomEval_smul_right W a (P.presheaf.map f.op p)
      (((ihom P).obj Q).presheaf.map f.op θ)).trans
      (congrArg (fun y : Γ(Q, W) => a • y) (map_ihomEval f p θ).symm)
  rw [eq]
  exact hq i j

end AlgebraicGeometry.Scheme.Modules
