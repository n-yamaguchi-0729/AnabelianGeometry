/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.Modules.Norm.NormFrames
public import Nyll.SchemeTheory.Modules.ExteriorPower.SheafificationAdjunctionUnitIotaMultiEqDetSmul
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnSheafificationAdjunctionUnitIotaMulti
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ExteriorPowerDeterminants

/-! # Transition law for determinant norms

The top exterior power of the coefficient algebra is a line. On an
overlap, express the second wedge as a multiple of the first. The dual
pairing moves that multiple into the dual factor of the norm, leaving
only the norm of the change of generator.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite
open AlgebraicCurves.Geometry.Sheaves.Proofs
open SheafifiedExteriorFrame.AlgebraicGeometry.Scheme.Modules.Ws31H1

namespace AlgebraicGeometry
namespace Scheme.Modules.NormTransition

variable {X Y : Scheme.{u}} (π : Y ⟶ X) {d : ℕ} {U W : X.Opens} {L : Y.Modules}

/-- Direct image of the structure sheaf. -/
abbrev E := (pushforward π).obj (𝟙_ Y.Modules)
/-- Direct image of the given module. -/
abbrev P (L : Y.Modules) := (pushforward π).obj L

theorem map_wedge (M : X.Modules) (h : W ≤ U) (e : Fin d → Γ(M, U)) :
    (det d M).presheaf.map (homOfLE h).op (localWedge (M := M) (V := U) e) =
      localWedge (M := M) (V := W) (fun i => M.presheaf.map (homOfLE h).op (e i)) :=
  (res_toSh d M h (_root_.exteriorPower.ιMulti Γ(X, U) d e)).trans
    (congrArg (toSh d M W) (preMap_ιMulti d M (homOfLE h) e))

/-- Multiplication by a section, viewed over the base. -/
def times (s : Γ(L, π ⁻¹ᵁ W)) : Γ(E π, W) →ₗ[Γ(X, W)] Γ(P π L, W) :=
  ((ModuleCat.restrictScalars (π.app W).hom).map
    (ModuleCat.ofHom (X := ModuleCat.of Γ(Y, π ⁻¹ᵁ W) Γ(Y, π ⁻¹ᵁ W))
      (Y := ModuleCat.of Γ(Y, π ⁻¹ᵁ W) Γ(L, π ⁻¹ᵁ W))
      (LinearMap.toSpanSingleton Γ(Y, π ⁻¹ᵁ W) Γ(L, π ⁻¹ᵁ W) s))).hom

/-- Map on top exterior powers induced by multiplication by a section. -/
def volume (s : Γ(L, π ⁻¹ᵁ W)) :
    (⋀[Γ(X, W)]^d Γ(E π, W)) →ₗ[Γ(X, W)] Γ(det d (P π L), W) :=
  (exteriorToSections d (P π L) W).comp
    (_root_.exteriorPower.map d (times π (W := W) (L := L) s))

theorem volume_apply (s : Γ(L, π ⁻¹ᵁ W)) (e : Fin d → Γ(E π, W)) :
    volume π (W := W) (L := L) (d := d) s (_root_.exteriorPower.ιMulti Γ(X, W) d e) =
      localWedge (M := P π L) (V := W) (times π (W := W) (L := L) s ∘ e) := by
  rw [volume, LinearMap.comp_apply, _root_.exteriorPower.map_apply_ιMulti]; rfl

theorem volume_scale (b : Module.Basis (Fin d) Γ(X, W) Γ(E π, W))
    (s : Γ(L, π ⁻¹ᵁ W)) (u : Γ(Y, π ⁻¹ᵁ W)) (x : ⋀[Γ(X, W)]^d Γ(E π, W)) :
    let : Algebra Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := (π.app W).hom.toAlgebra
    volume π (W := W) (L := L) (d := d) (u • s) x =
      Algebra.norm Γ(X, W) u • volume π (W := W) (L := L) (d := d) s x := by
  intro alg
  let b' : Module.Basis (Fin d) Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := b
  let m : Γ(E π, W) →ₗ[Γ(X, W)] Γ(E π, W) := LinearMap.mulLeft Γ(X, W) u
  let T := times π (W := W) (L := L) s
  have comp : times π (W := W) (L := L) (u • s) = T.comp m := by
    ext a : 1
    change (show Γ(Y, π ⁻¹ᵁ W) from a) • u • s =
      (u * (show Γ(Y, π ⁻¹ᵁ W) from a)) • s
    rw [smul_smul, mul_comm]
  have norm : _root_.exteriorPower.map d m x = Algebra.norm Γ(X, W) u • x :=
    _root_.exteriorPower.map_mulLeft_apply_eq_norm_smul b' (Fintype.card_fin d) u x
  unfold volume
  rw [comp, LinearMap.comp_apply, _root_.exteriorPower.map_comp, LinearMap.comp_apply, norm,
    _root_.map_smul, _root_.map_smul]; rfl

/-- Local coordinates and the dual volume form of a norm chart. -/
structure Chart (d : ℕ) (L : Y.Modules) (U : X.Opens) where
  /-- Chosen local basis sections. -/
  e : Fin d → Γ(E π, U)
  /-- The coordinates remain a basis on every smaller open. -/
  basis : ∀ W : X.Opens, ∀ h : W ≤ U, ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(E π, W),
    ∀ i, b i = (E π).presheaf.map (homOfLE h).op (e i)
  /-- Section over the inverse image of the chart. -/
  s : Γ(L, π ⁻¹ᵁ U)
  /-- Dual determinant section. -/
  q : Γ(tensorDual (det d (E π)), U)
  /-- The dual determinant section evaluates to one on the chosen basis. -/
  pairing : ihomEval (det d (E π)) (𝟙_ X.Modules) U (localWedge (M := E π) (V := U) e) q =
    unitSection U

variable {π}

namespace Chart

/-- Local norm section in these coordinates. -/
def sectionOn (c : Chart π d L U) : Γ(normModule π d L, U) :=
  tensorSections (localWedge (M := P π L) (V := U)
    (times π (L := L) (W := U) c.s ∘ c.e)) c.q

/-- Restriction of the chart section. -/
def generator (c : Chart π d L U) (h : W ≤ U) : Γ(L, π ⁻¹ᵁ W) :=
  L.presheaf.map (homOfLE (π.preimage_mono h)).op c.s

/-- Restricted basis sections. -/
def coords (c : Chart π d L U) (h : W ≤ U) : Fin d → Γ(E π, W) :=
  fun i => (E π).presheaf.map (homOfLE h).op (c.e i)

/-- Top exterior product of the restricted coordinates. -/
def forms (c : Chart π d L U) (h : W ≤ U) : ⋀[Γ(X, W)]^d Γ(E π, W) :=
  _root_.exteriorPower.ιMulti Γ(X, W) d (c.coords h)

/-- Restricted dual volume form. -/
def functional (c : Chart π d L U) (h : W ≤ U) : Γ(tensorDual (det d (E π)), W) :=
  (tensorDual (det d (E π))).presheaf.map (homOfLE h).op c.q

theorem pair (c : Chart π d L U) (h : W ≤ U) :
    ihomEval (det d (E π)) (𝟙_ X.Modules) W
      (exteriorToSections d (E π) W (c.forms h)) (c.functional h) = unitSection W := by
  change ihomEval (det d (E π)) (𝟙_ X.Modules) W
    (localWedge (M := E π) (V := W) (fun i => (E π).presheaf.map (homOfLE h).op (c.e i)))
    ((tensorDual (det d (E π))).presheaf.map (homOfLE h).op c.q) = _
  rw [← map_wedge (E π) h c.e, ← map_ihomEval, c.pairing, map_unitSection]

theorem restrict_sectionOn (c : Chart π d L U) (h : W ≤ U) :
    (normModule π d L).presheaf.map (homOfLE h).op c.sectionOn =
      tensorSections (volume π (L := L) (W := W) (d := d) (c.generator h) (c.forms h))
        (c.functional h) := by
  unfold sectionOn forms functional
  erw [map_homOfLE_tensorSections, map_wedge, volume_apply]
  apply congrArg (fun z : Fin d → Γ(P π L, W) =>
    tensorSections (localWedge (M := P π L) (V := W) z) (c.functional h))
  funext i
  exact L.map_smul (homOfLE (π.preimage_mono h))
    (show Γ(Y, π ⁻¹ᵁ U) from c.e i) c.s

theorem transition {V : X.Opens} (a : Chart π d L U) (b : Chart π d L V)
    (i : W ≤ U) (j : W ≤ V) (u : Γ(Y, π ⁻¹ᵁ W)) (hu : b.generator j = u • a.generator i) :
    let : Algebra Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := (π.app W).hom.toAlgebra
    (normModule π d L).presheaf.map (homOfLE j).op b.sectionOn =
      Algebra.norm Γ(X, W) u • (normModule π d L).presheaf.map (homOfLE i).op a.sectionOn := by
  intro alg
  obtain ⟨B, hB⟩ := a.basis W i
  obtain ⟨r, hr⟩ := exists_eq_smul_ιMulti B (b.forms j)
  have ratio : b.forms j = r • a.forms i := by
    rw [hr, forms, show a.coords i = ⇑B from (funext hB).symm]
  have first : IsFrameOn (localWedge (M := E π) (V := U) a.e) U :=
    isFrameOn_sheafificationAdjunction_unit_iotaMulti (M := E π) a.e a.basis
  have dualRatio : a.functional i = r • b.functional j := by
    apply (first.mono i).dual_eq_of_ihomEval_eq i
    rw [map_wedge, ihomEval_smul_right]
    have eq := b.pair j
    rw [ratio, _root_.map_smul, ihomEval_smul_left] at eq
    exact (a.pair i).trans eq.symm
  rw [b.restrict_sectionOn j, a.restrict_sectionOn i, hu,
    volume_scale π (L := L) B, ratio, _root_.map_smul, dualRatio,
    tensorSections_smul_left, tensorSections_smul_left, tensorSections_smul_right]
  rfl

end Chart

/-- Build a norm chart from a basis and a section. -/
def normChart (π : Y ⟶ X) (d : ℕ) (L : Y.Modules) (U : X.Opens)
    (e : Fin d → Γ(E π, U))
    (he : ∀ W : X.Opens, ∀ h : W ≤ U, ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(E π, W),
      ∀ i, b i = (E π).presheaf.map (homOfLE h).op (e i))
    (s : Γ(L, π ⁻¹ᵁ U)) (hs : IsFrameOn s (π ⁻¹ᵁ U)) :
    {c : Chart π d L U // c.s = s ∧ IsFrameOn c.sectionOn U} :=
  let h := IsFrameOn.exists_isFrameOn_normModule π d (L := L) e he hs
  ⟨⟨e, he, s, h.choose, h.choose_spec.2.1⟩, rfl, h.choose_spec.2.2⟩

end Scheme.Modules.NormTransition

open Scheme.Modules.NormTransition

theorem Scheme.Modules.exists_isFrameOn_normModule_forall_map_eq_norm_smul_of_isFrameOn_preimage
    {X Y : Scheme.{u}} (π : Y ⟶ X) (d : ℕ) {ι : Type u} (U : ι → X.Opens)
    (e : ∀ i, Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), U i))
    (he : ∀ (i : ι) (W : X.Opens) (hW : W ≤ U i),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), W),
        ∀ k, b k = ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE
          hW).op (e i k))
    (L : Y.Modules) (s : ∀ i, Γ(L, π ⁻¹ᵁ U i)) (hs : ∀ i, Scheme.Modules.IsFrameOn (s i) (π ⁻¹ᵁ U
      i))
    (u : ∀ i j, Γ(Y, π ⁻¹ᵁ (U i ⊓ U j)))
    (hu : ∀ i j, L.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_right)).op (s j) =
      u i j • L.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_left)).op (s i)) :
    ∃ Ω : ∀ i, Γ(Scheme.Modules.normModule π d L, U i),
      (∀ i, Scheme.Modules.IsFrameOn (Ω i) (U i)) ∧
      ∀ i j, let : Algebra Γ(X, U i ⊓ U j) Γ(Y, π ⁻¹ᵁ (U i ⊓ U j)) := (π.app (U i ⊓ U
        j)).hom.toAlgebra
        (Scheme.Modules.normModule π d L).presheaf.map (homOfLE inf_le_right).op (Ω j) =
          (Algebra.norm Γ(X, U i ⊓ U j) (u i j)) •
            (Scheme.Modules.normModule π d L).presheaf.map (homOfLE inf_le_left).op (Ω i) := by
  let C (i : ι) := normChart π d L (U i) (e i) (he i) (s i) (hs i)
  refine ⟨fun i => (C i).val.sectionOn, fun i => (C i).property.2, fun i j => ?_⟩
  apply (C i).val.transition (C j).val inf_le_left inf_le_right (u i j)
  rw [Chart.generator, Chart.generator, (C j).property.1, (C i).property.1]
  exact hu i j

theorem Scheme.Modules.exists_isFrameOn_normModule_map_eq_norm_smul_of_isFrameOn_preimage
    {X Y : Scheme.{u}} (π : Y ⟶ X) (d : ℕ) (𝒰 : X.TwoAffineOpenCover)
    (e₀ : Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), 𝒰.U0))
    (he₀ : ∀ (W : X.Opens) (hW : W ≤ 𝒰.U0),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), W),
        ∀ i, b i = ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE hW).op
          (e₀ i))
    (e₁ : Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), 𝒰.U1))
    (he₁ : ∀ (W : X.Opens) (hW : W ≤ 𝒰.U1),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), W),
        ∀ i, b i = ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE hW).op
          (e₁ i))
    (L : Y.Modules) (s₀ : Γ(L, π ⁻¹ᵁ 𝒰.U0)) (s₁ : Γ(L, π ⁻¹ᵁ 𝒰.U1))
    (hs₀ : Scheme.Modules.IsFrameOn s₀ (π ⁻¹ᵁ 𝒰.U0)) (hs₁ : Scheme.Modules.IsFrameOn s₁ (π ⁻¹ᵁ
      𝒰.U1))
    (u : Γ(Y, π ⁻¹ᵁ (𝒰.U0 ⊓ 𝒰.U1)))
    (hs : L.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_right)).op s₁ =
      u • L.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_left)).op s₀) :
    let : Algebra Γ(X, 𝒰.U0 ⊓ 𝒰.U1) Γ(Y, π ⁻¹ᵁ (𝒰.U0 ⊓ 𝒰.U1)) := (π.app (𝒰.U0 ⊓
      𝒰.U1)).hom.toAlgebra
    ∃ (Ω₀ : Γ(Scheme.Modules.normModule π d L, 𝒰.U0)) (Ω₁ : Γ(Scheme.Modules.normModule π d L,
      𝒰.U1)),
      Scheme.Modules.IsFrameOn Ω₀ 𝒰.U0 ∧ Scheme.Modules.IsFrameOn Ω₁ 𝒰.U1 ∧
      (Scheme.Modules.normModule π d L).presheaf.map (homOfLE inf_le_right).op Ω₁ =
        (Algebra.norm Γ(X, 𝒰.U0 ⊓ 𝒰.U1) u) •
          (Scheme.Modules.normModule π d L).presheaf.map (homOfLE inf_le_left).op Ω₀ := by
  intro alg
  let a := normChart π d L 𝒰.U0 e₀ he₀ s₀ hs₀
  let b := normChart π d L 𝒰.U1 e₁ he₁ s₁ hs₁
  refine ⟨a.val.sectionOn, b.val.sectionOn, a.property.2, b.property.2,
    a.val.transition b.val inf_le_left inf_le_right u ?_⟩
  rw [Chart.generator, Chart.generator, b.property.1, a.property.1]
  exact hs

end AlgebraicGeometry
