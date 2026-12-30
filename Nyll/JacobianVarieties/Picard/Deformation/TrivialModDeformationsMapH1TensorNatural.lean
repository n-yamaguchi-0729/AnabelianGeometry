/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Deformation.SquareZeroDeformation
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.CoverSquareZeroUnitCohomologousIff
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.InvertibleSectionsOfEquivLineBundleOneAdd
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsoIffUnits
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfPullbackStageHomEquivLineBundleAppLE
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBaseChangeIsosStructureSheaf
public import Nyll.AlgebraicCurves.Geometry.Projective.TwoAffineCoverInvertibleSectionsOfEquiv
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoTensorUnitLocalRing
public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnIsUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleModuleFrameCriterion
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec

/-! # Naturality of the Čech description of line bundle deformations over square-zero extensions -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover MonoidalCategory
open TwoChartCech.SquareZero (red σ red_tmul σ_tmul)

namespace InfinitesimalPicard

noncomputable section

section
variable {R : Type u} [CommRing R] {X : Scheme.{u}} (V : X.TwoAffineOpenCover)
  (q : X ⟶ Spec (.of R))

/-- Coordinates in which the second restriction differs by multiplication by t. -/
private def Coordinates (L : X.Modules) (t : (V.cover q).A01) : Prop :=
  let D := V.cover q
  let M := V.sectionsOf q L
  ∃ (a : M.M0 ≃ₗ[D.A0] D.A0) (b : M.M1 ≃ₗ[D.A1] D.A1) (d : M.M01 ≃ₗ[D.A01] D.A01),
    (∀ x, d (M.r0 x) = D.ρ0 (a x)) ∧ (∀ y, d (M.r1 y) = t * D.ρ1 (b y))

private theorem changeBasis {M N : X.Modules}
    (m : Scheme.Modules.IsInvertible M) (n : Scheme.Modules.IsInvertible N)
    (s t : (V.cover q).A01ˣ) (h : Coordinates V q M s) (k : Coordinates V q N t) :
    Nonempty (M ≅ N) ↔ ∃ (u : (V.cover q).A0ˣ) (v : (V.cover q).A1ˣ),
      t.val = (V.cover q).ρ0 u * s.val * (V.cover q).ρ1 (v⁻¹).val := by
  obtain ⟨a, b, d, l, r⟩ := h
  obtain ⟨a', b', d', l', r'⟩ := k
  exact nonempty_iso_iff_exists_units_of_sectionsOf_equiv_lineBundle V q m n
    s t a b d l r a' b' d' l' r'

private theorem realize (t : (V.cover q).A01ˣ) :
    ∃ L : X.Modules, Scheme.Modules.IsInvertible L ∧ Coordinates V q L t := by
  obtain ⟨M, a, b, ha, hb, glue⟩ := Scheme.Modules.exists_isFrameOn_of_isUnit
    V.U0 V.U1 t.val t.isUnit
  have line : Scheme.Modules.IsInvertible M := by
    apply Scheme.Modules.isInvertible_of_forall_exists_isFrameOn
    intro x
    have mem : x ∈ (V.U0 ⊔ V.U1 : X.Opens) := by rw [V.sup_eq_top]; trivial
    rcases mem with h | h
    · exact ⟨_, a, h, ha⟩
    · exact ⟨_, b, h, hb⟩
  let α := ha.parametrization le_rfl le_rfl
  let β := hb.parametrization le_rfl le_rfl
  let γ := ha.parametrization (W := V.U0 ⊓ V.U1) inf_le_left inf_le_left
  have scalar {U : X.Opens} {s : Γ(M, U)} (hs : Scheme.Modules.IsFrameOn s U) (x : Γ(X, U)) :
      hs.parametrization le_rfl le_rfl x = x • s := by
    change x • M.presheaf.map (𝟙 _) s = _
    rw [M.presheaf.map_id] ; rfl
  refine ⟨M, line, α.symm, β.symm, γ.symm, ?_, ?_⟩
  · intro x
    obtain ⟨u, rfl⟩ := α.surjective x
    erw [α.symm_apply_apply, LinearEquiv.symm_apply_eq]
    change M.presheaf.map (homOfLE inf_le_left).op (ha.parametrization le_rfl le_rfl u) = _
    rw [scalar, Scheme.Modules.map_smul] ; rfl
  · intro x
    obtain ⟨v, rfl⟩ := β.surjective x
    erw [β.symm_apply_apply, LinearEquiv.symm_apply_eq, mul_comm t.val]
    change M.presheaf.map (homOfLE inf_le_right).op (hb.parametrization le_rfl le_rfl v) = _
    erw [scalar, Scheme.Modules.map_smul, glue, smul_smul] ; rfl

end

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  (P : C.TwoAffineOpenCover)

section
variable (A : Type u) [CommRing A] [Algebra K A]

private abbrev left : (A ⊗[K] (P.cover c).A0) ≃ₐ[A] (deformationCharts A P c).A0 :=
  AffineBaseChange.algEquiv c A P.U0 P.isAffineOpen_U0

private abbrev right : (A ⊗[K] (P.cover c).A1) ≃ₐ[A] (deformationCharts A P c).A1 :=
  AffineBaseChange.algEquiv c A P.U1 P.isAffineOpen_U1

private abbrev both : (A ⊗[K] (P.cover c).A01) ≃ₐ[A] (deformationCharts A P c).A01 :=
  AffineBaseChange.algEquiv c A (P.U0 ⊓ P.U1) P.isAffineOpen_inf

private theorem elementary {B D : Type u} [CommRing B] [CommRing D] [Algebra K B]
    [Algebra A D] (e : A ⊗[K] B ≃ₐ[A] D) (a : A) (b : B) :
    e (a ⊗ₜ[K] b) = a • e (1 ⊗ₜ[K] b) := by
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem tensor_on_overlap (a : A) (b : (P.cover c).A01) :
    both c P A (a ⊗ₜ[K] b) = a • (HomOver.baseChange P c A).map01 b := by
  rw [elementary, baseChange_map01_apply]
  exact congrArg (a • ·) (AffineBaseChange.algEquiv_one_tmul c A _ P.isAffineOpen_inf b)

private theorem restrict_left (u : A ⊗[K] (P.cover c).A0) :
    both c P A (Algebra.TensorProduct.map (AlgHom.id K A) (P.cover c).ρ0 u) =
      (deformationCharts A P c).ρ0 (left c P A u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensor_on_overlap, HomOver.map01_ρ0,
      elementary, map_smul]
    have h : left c P A (1 ⊗ₜ[K] b) = (HomOver.baseChange P c A).map0 b := by
      rw [HomOver.map0_apply]
      simpa only [HomOver.baseChange, pullback_U0, Scheme.Hom.appLE_eq_app] using!
        AffineBaseChange.algEquiv_one_tmul c A _ P.isAffineOpen_U0 b
    rw [h]

private theorem restrict_right (u : A ⊗[K] (P.cover c).A1) :
    both c P A (Algebra.TensorProduct.map (AlgHom.id K A) (P.cover c).ρ1 u) =
      (deformationCharts A P c).ρ1 (right c P A u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensor_on_overlap, HomOver.map01_ρ1,
      elementary, map_smul]
    have h : right c P A (1 ⊗ₜ[K] b) = (HomOver.baseChange P c A).map1 b := by
      rw [HomOver.map1_apply]
      simpa only [HomOver.baseChange, pullback_U1, Scheme.Hom.appLE_eq_app] using!
        AffineBaseChange.algEquiv_one_tmul c A _ P.isAffineOpen_U1 b
    rw [h]

variable {A} {B : Type u} [CommRing B] [Algebra K B]

private theorem natural (f : A →ₐ[K] B) (x : A ⊗[K] (P.cover c).A01) :
    (HomOver.stage P c f).map01 (both c P A x) =
      both c P B (Algebra.TensorProduct.map f (AlgHom.id K (P.cover c).A01) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensor_on_overlap, tensor_on_overlap,
      map_smulₛₗ]
    let h := HomOver.stage P c f
    let i := HomOver.baseChange P c A
    let j := HomOver.baseChange P c B
    have comp := (h.hom.appLE_comp_appLE i.hom _ _ _ i.inf_le h.inf_le).trans
      (Scheme.Hom.appLE_congr_hom (stage_fst P c f) _ _ _ j.inf_le)
    exact congrArg (fun z : (deformationCharts B P c).A01 => f a • z)
      (ConcreteCategory.congr_hom comp b)

private theorem extend (f : A →ₐ[K] B)
    (L : (pullback c (specMap K A)).Modules) (line : Scheme.Modules.IsInvertible L)
    (t : (A ⊗[K] (P.cover c).A01)ˣ)
    (h : Coordinates (P.pullback c A) (pullback.snd c (specMap K A)) L (both c P A t)) :
    Coordinates (P.pullback c B) (pullback.snd c (specMap K B))
      ((Scheme.Modules.pullback (HomOver.stage P c f).hom).obj L)
      (both c P B (Algebra.TensorProduct.map f (AlgHom.id K (P.cover c).A01) t)) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  obtain ⟨a, b, d, l, r⟩ := h
  obtain ⟨a', b', d', l', r'⟩ := exists_sectionsOf_pullback_stageHom_equiv_lineBundle_appLE
    P c A B L line (Units.mapEquiv (both c P A).toMulEquiv t) a b d l r
  rw [← natural]
  exact ⟨a', b', d', l', r'⟩

end

variable (ε : SchemeHomOver (𝟙 _) c)
  (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]

local notation "D" => TrivSqZeroExt K V
local notation "B" => TwoChartCech.Cover.A01 (P.cover c)

private abbrev represents (L : TrivialModDeformations c ε V) (t : (D ⊗[K] B)ˣ) : Prop :=
  red K V B t = 1 ∧ Coordinates (P.pullback c D) (pullback.snd c (specMap K D))
    L.val.L (both c P D t)

private def tangent : D ⊗[K] B →ₗ[K] (P.structureSheafSections c).H1 ⊗[K] V :=
  ((LinearMap.range (P.structureSheafSections c).cechDiff).mkQ.rTensor V).comp (σ K V B)

/-- Factor the quotient through the given base point using the first isomorphism theorem. -/
private theorem on_quotient (L : TrivialModDeformations c ε V) :
    let p := pullback.snd c (specMap K D)
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal K V)))
    Nonempty ((Scheme.Modules.pullback (pullback.fst p q)).obj L.val.L ≅ 𝟙_ _) := by
  intro p q
  let r := (TrivSqZeroExt.fstHom K K V).toRingHom
  have onto : Function.Surjective r := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  let j := Spec.map (CommRingCat.ofHom (r.quotientKerEquivOfSurjective onto).symm.toRingHom)
  have eq : j ≫ (SquareZero.basePointOver K V).val = q := by
    change j ≫ Spec.map (CommRingCat.ofHom r) = _
    unfold j
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      RingHom.quotientKerEquivOfSurjective_symm_comp] ; rfl
  let sq := isPullback_baseChangeSnd c (SquareZero.basePointOver K V)
  have comm : pullback.fst p q ≫ p = (pullback.snd p q ≫ j) ≫ (SquareZero.basePointOver K V).val :=
    by erw [Category.assoc, eq, pullback.condition]
  let i := sq.lift _ _ comm
  exact ⟨Scheme.Modules.pullbackAlongFactorizationIso _ i _ (sq.lift_fst _ _ comm) L.val.L ≪≫
    (Scheme.Modules.pullback i).mapIso L.property.some ≪≫ Scheme.Modules.pullbackUnitIso i⟩

open Scheme.Modules.IsInvertible in
private theorem present (L : TrivialModDeformations c ε V) :
    ∃ t, represents c P ε V L t := by
  let J := TrivSqZeroExt.kerIdeal K V
  have nil : IsNilpotent J := ⟨2, TrivSqZeroExt.kerIdeal_sq K V⟩
  obtain ⟨x, hx, a, b, d, l, r⟩ :=
    exists_sectionsOf_equiv_lineBundle_one_add_of_pullback_quotient_isNilpotent
      J nil (pullback.snd c (specMap K D)) (P.pullback c D) L.val.isInvertible (on_quotient c ε V L)
  let e := both c P D
  let f := (red K V B).toRingHom.comp e.symm.toRingHom
  have kill : J.map (algebraMap D (deformationCharts D P c).A01) ≤ RingHom.ker f := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change red K V B (e.symm (algebraMap D _ z)) = 0
    rw [e.symm.commutes]
    change red K V B (z ⊗ₜ[K] (1 : B)) = 0
    rw [red_tmul, show z.fst = 0 from hz, zero_smul]
  have hx' : IsNilpotent x := by
    refine ⟨2, Ideal.mem_bot.mp ?_⟩
    simpa only [← Ideal.map_pow, TrivSqZeroExt.kerIdeal_sq, Ideal.map_bot, J] using
      Ideal.pow_mem_pow hx 2
  let t := Units.mapEquiv e.symm.toMulEquiv hx'.isUnit_one_add.unit
  refine ⟨t, ?_, ?_⟩
  · change f (1 + x) = 1
    rw [map_add, map_one, show f x = 0 from kill hx, add_zero]
  · change Coordinates _ _ _ (e (e.symm (1 + x)))
    rw [e.apply_symm_apply]
    exact ⟨a, b, d, l, r⟩

private theorem classify {L N : TrivialModDeformations c ε V} {s t : (D ⊗[K] B)ˣ}
    (hs : represents c P ε V L s) (ht : represents c P ε V N t) :
    tangent c P V s = tangent c P V t ↔ Nonempty (L.val.L ≅ N.val.L) := by
  let a := Units.mapEquiv (left c P D).toMulEquiv
  let b := Units.mapEquiv (right c P D).toMulEquiv
  let d := Units.mapEquiv (both c P D).toMulEquiv
  erw [changeBasis (P.pullback c D) (pullback.snd c (specMap K D)) L.val.isInvertible
    N.val.isInvertible (d s) (d t) hs.2 ht.2]
  have criterion := ((P.cover c).squareZeroUnit_cohomologous_iff_and_exists V).1 s t hs.1 ht.1
  refine criterion.symm.trans ?_
  have compat (u : (D ⊗[K] (P.cover c).A0)ˣ) (v : (D ⊗[K] (P.cover c).A1)ˣ) :
      (t.val = Algebra.TensorProduct.map (AlgHom.id K D) (P.cover c).ρ0 u * s.val *
        Algebra.TensorProduct.map (AlgHom.id K D) (P.cover c).ρ1 (v⁻¹).val) ↔
      (d t).val = (deformationCharts D P c).ρ0 (a u) * (d s).val *
        (deformationCharts D P c).ρ1 ((b v)⁻¹).val := by
    conv =>
      lhs
      rw [← (both c P D).injective.eq_iff]
    rw [map_mul, map_mul, restrict_left,
      restrict_right, ← map_inv b] ; rfl
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨a u, b v, (compat u v).mp h⟩
  · rintro ⟨u, v, h⟩
    obtain ⟨x, rfl⟩ := a.surjective u
    obtain ⟨y, rfl⟩ := b.surjective v
    exact ⟨x, y, (compat x y).mpr h⟩

private def point (L : TrivialModDeformations c ε V) := tangent c P V (present c P ε V L).choose

private theorem evaluate {L : TrivialModDeformations c ε V} (t : (D ⊗[K] B)ˣ)
    (h : represents c P ε V L t) : point c P ε V L = tangent c P V t :=
  (classify c P ε V (present c P ε V L).choose_spec h).mpr ⟨Iso.refl _⟩

private theorem build (t : (D ⊗[K] B)ˣ) (h : red K V B t = 1) :
    ∃ L, represents c P ε V L t := by
  let p := specMap K D
  obtain ⟨L, line, coord⟩ := realize (P.pullback c D) (pullback.snd c p)
    (Units.mapEquiv (both c P D).toMulEquiv t)
  let M : RigidifiedLineBundle c ε p :=
    ⟨L, line, (line.pullback (rigSection c p ε)).nonempty_iso_tensorUnit_of_isLocalRing⟩
  let r := TrivSqZeroExt.fstHom K K V
  have eq : Algebra.TensorProduct.map r (AlgHom.id K B) t.val = 1 := by
    apply (Algebra.TensorProduct.lid K B).injective
    rw [map_one, ← h]
    suffices ∀ z : D ⊗[K] B,
        Algebra.TensorProduct.lid K B (Algebra.TensorProduct.map r (AlgHom.id K B) z) =
          red K V B z from this _
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul,
      red_tmul] ; rfl
  have redCoord := extend c P r L line t coord
  rw [eq, map_one] at redCoord
  let U := P.pullback c K
  let q := pullback.snd c (specMap K K)
  let f := (HomOver.stage P c r).hom
  have unitCoord : Coordinates U q (𝟙_ _) 1 :=
    ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, LinearEquiv.refl _ _,
      fun _ => rfl, fun _ => by rw [one_mul] ; rfl⟩
  obtain ⟨i⟩ := (changeBasis U q (line.pullback f) (Scheme.Modules.IsInvertible.unit _)
    1 1 redCoord unitCoord).mpr ⟨1, 1, by simp only [inv_one, Units.val_one, map_one, one_mul]⟩
  let j : SchemeHomOver (𝟙 (Spec (.of K))) (specMap K K) :=
    ⟨𝟙 _, (Category.id_comp _).trans (Spec.map_id _)⟩
  have proj : baseChangeSnd c j ≫ f = baseChangeSnd c (SquareZero.basePointOver K V) := by
    change baseChangeSnd c j ≫ baseChangeSnd c (LFP.stageHom K r) = _
    rw [baseChangeSnd_comp]
    exact congrArg (baseChangeSnd c) (Subtype.ext (Category.id_comp _))
  exact ⟨⟨M, ⟨Scheme.Modules.pullbackAlongFactorizationIso _ _ _ proj L ≪≫
    (Scheme.Modules.pullback (baseChangeSnd c j)).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso _⟩⟩,
    h, coord⟩

variable {V} {W : Type u} [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]

private theorem functorial (φ : V →ₗ[K] W) (L : TrivialModDeformations c ε V) :
    point c P ε W (L.map φ) =
      LinearMap.lTensor (P.structureSheafSections c).H1 φ (point c P ε V L) := by
  obtain ⟨t, h⟩ := present c P ε V L
  let f := TrivSqZeroExt.map φ
  let F := Algebra.TensorProduct.map f (AlgHom.id K B)
  have same (z : D ⊗[K] B) :
      red K W B (F z) = red K V B z ∧
      tangent c P W (F z) = LinearMap.lTensor (P.structureSheafSections c).H1 φ
        (tangent c P V z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
    | tmul x y =>
      simp only [F, f, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, red_tmul,
        TrivSqZeroExt.fst_map, tangent, LinearMap.comp_apply, σ_tmul, TrivSqZeroExt.snd_map,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, and_self]
  have witness : represents c P ε W (L.map φ) (Units.map (F : _ →* _) t) :=
    ⟨(same t.val).1.trans h.1, extend c P f _ L.val.isInvertible t h.2⟩
  rw [evaluate c P ε V t h, evaluate c P ε W _ witness]
  exact (same t.val).2

end
end InfinitesimalPicard

open InfinitesimalPicard

theorem exists_trivialModDeformations_map_H1_tensor_natural
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c) (𝒱 : C.TwoAffineOpenCover) :
    ∃ β : ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V],
        TrivialModDeformations c ε V → (𝒱.structureSheafSections c).H1 ⊗[K] V,
      (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
          (L L' : TrivialModDeformations c ε V), β V L = β V L' ↔ Nonempty (L.val.L ≅ L'.val.L)) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V],
          Function.Surjective (β V)) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
          (W : Type u) [AddCommGroup W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
          (φ : V →ₗ[K] W) (L : TrivialModDeformations c ε V),
          β W (L.map φ) = LinearMap.lTensor ((𝒱.structureSheafSections c).H1) φ (β V L)) := by
  refine ⟨fun V _ _ _ _ => point c 𝒱 ε V, ?_, ?_, ?_⟩
  · intro V _ _ _ _ L N
    exact classify c 𝒱 ε V (present c 𝒱 ε V L).choose_spec (present c 𝒱 ε V N).choose_spec
  · intro V _ _ _ _ x
    obtain ⟨t, ht, eq⟩ := ((𝒱.cover c).squareZeroUnit_cohomologous_iff_and_exists V).2 x
    obtain ⟨L, h⟩ := build c 𝒱 ε V t ht
    exact ⟨L, (evaluate c 𝒱 ε V t h).trans eq⟩
  · intro V _ _ _ _ W _ _ _ _ φ L
    exact functorial c 𝒱 ε φ L

end AlgebraicGeometry.RelPicard
