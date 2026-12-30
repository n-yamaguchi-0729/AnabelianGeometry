/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

public import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.GeneralLinearSmooth
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Tactic.SplitIfs
public import Nyll.AbelianVarieties.Geometry.PartialActions.Basic
public import Nyll.AbelianVarieties.Geometry.PartialActions.Jets
public import Nyll.AbelianVarieties.Geometry.Subgroups
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.LocalGeometry.FormalNeighborhoods
public import Nyll.SchemeTheory.Morphisms.SectionRigidity
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover

/-! Affine group schemes from faithful representations and fixed partial actions. -/

@[expose] public section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Opposite

universe u

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] [Smooth f]

private theorem affine_of_mono_to_affine_group
    {H : Over (Spec (.of k))} [Smooth H.hom] [IsAffine H.left] [IsAffineHom H.hom]
    (L : RelativeGroupLaw k f) (M : RelativeGroupLaw k H.hom)
    (μ : SchemeHomOver f H.hom) [Mono μ.val] (hom : L.IsHom M μ) : IsAffine G := by
  -- Closed immersions descend along the algebraic closure.
  let b := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : Surjective b := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  have sq := fibreRestrictAlong_cartesian b H.hom f μ
  have : Mono (fibreRestrictAlong b H.hom f μ).val := sq.mono_fst_of_mono
  have : IsReduced (baseChangeScheme b f) :=
    isReduced_of_smooth_of_isReduced (pullback.snd f b)
  have : LocallyOfFiniteType (baseChangeStr b f) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f b))
  have : QuasiCompact (baseChangeStr b f) :=
    inferInstanceAs (QuasiCompact (pullback.snd f b))
  have : LocallyOfFiniteType (baseChangeStr b H.hom) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom b))
  have : QuasiCompact (baseChangeStr b H.hom) :=
    inferInstanceAs (QuasiCompact (pullback.snd H.hom b))
  have closed := isClosedImmersion_of_mono_of_forall_schemeHomOverComp_mul_eq_of_isAlgClosed
    (L.baseChange b) (M.baseChange b) (fibreRestrictAlong b H.hom f μ) (hom.fibreRestrictAlong b)
  have : IsClosedImmersion μ.val := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ closed
  exact isAffine_of_isAffineHom μ.val

private theorem matrixPoint_naturality (d : ℕ) {S : Scheme.{u}}
    {A B : Over S} (a : A ⟶ B) (m : B ⟶ generalLinearBaseChange d S) :
    (baseChangeGroupPointsIso d S).hom.app (op A) (a ≫ m) =
      Matrix.GeneralLinearGroup.map a.left.appTop.hom
        ((baseChangeGroupPointsIso d S).hom.app (op B) m) := by
  have h := ConcreteCategory.congr_hom
    ((baseChangeGroupPointsIso d S).hom.naturality a.op) m
  exact h

/-- The GL point functor of Stacks sends the universal matrix to a morphism
of group schemes. A trivial kernel on tests makes this a monomorphism. -/
theorem isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one
    (L : RelativeGroupLaw k f) (d : ℕ)
    (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      SchemeHomOver t f → GL (Fin d) Γ(T, ⊤))
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      ρ t (L.mul t x y) = ρ t x * ρ t y)
    (hnat : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f),
      ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
        Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ t x = 1 → x = L.one t) :
    IsAffine G := by
  let S := Spec (.of k)
  let H := generalLinearBaseChange d S
  have : Smooth H.hom := smooth_generalLinearBaseChange d S
  have : IsAffine H.left := by
    change IsAffine (pullback (generalLinearStructureMorphism d) (specULiftZIsTerminal.from S))
    infer_instance
  have : IsAffineHom H.hom := isAffineHom_of_isAffine _
  let : GrpObj (Over.mk H.hom) := generalLinearBaseChangeGrpObj d S
  let M := relativeGroupLawOfGrpObj k H.hom
  let chart := baseChangeGroupPointsIso d S
  let E {T : Scheme.{u}} (t : T ⟶ S) :
      SchemeHomOver t H.hom ≃ GL (Fin d) Γ(T, ⊤) :=
    (triangleEquiv t H.hom).trans
      ((forget GrpCat).mapIso (chart.app (op (Over.mk t)))).toEquiv
  have read {T : Scheme.{u}} (t : T ⟶ S) (a : Over.mk t ⟶ Over.mk H.hom) :
      E t (overHomToSchemeHomOver a) = chart.hom.app (op (Over.mk t)) a :=
    congrArg (fun b => chart.hom.app (op (Over.mk t)) b)
      (schemeHomOverToOverHom_overHomToSchemeHomOver a)
  let u := schemeHomOverId f
  let μ := (E f).symm (ρ f u)
  have represents {T : Scheme.{u}} (t : T ⟶ S) (x : SchemeHomOver t f) :
      E t (NeronModelInfra.schemeHomOverComp x μ) = ρ t x := by
    let a := schemeHomOverToOverHom x
    have natural : E t (NeronModelInfra.schemeHomOverComp x μ) =
        Matrix.GeneralLinearGroup.map x.val.appTop.hom (E f μ) := by
      rw [NeronModelInfra.schemeHomOverComp, read]
      have h := matrixPoint_naturality d a (schemeHomOverToOverHom μ)
      exact h
    have unit : GoodReductionJacobian.schemeHomOverComp x.val x.property u = x :=
      Subtype.ext (Category.comp_id x.val)
    exact natural.trans ((congrArg (Matrix.GeneralLinearGroup.map x.val.appTop.hom)
      ((E f).apply_symm_apply (ρ f u))).trans
        ((hnat f t x.val x.property u).symm.trans (congrArg (ρ t) unit)))
  have hom : L.IsHom M μ := by
    intro T t x y
    apply (E t).injective
    rw [represents, hmul, ← represents t x, ← represents t y]
    unfold M
    rw [relativeGroupLawOfGrpObj_mul, read]
    exact ((chart.hom.app (op (Over.mk t))).hom.map_mul
      (schemeHomOverToOverHom (NeronModelInfra.schemeHomOverComp x μ))
      (schemeHomOverToOverHom (NeronModelInfra.schemeHomOverComp y μ))).symm
  have faithful {T : Scheme.{u}} (t : T ⟶ S) : Function.Injective (ρ t) := by
    let : Group (SchemeHomOver t f) := L.pointGroup t
    let r : SchemeHomOver t f →* GL (Fin d) Γ(T, ⊤) := MonoidHom.mk' (ρ t) (hmul t)
    intro x y eq
    apply mul_inv_eq_one.mp
    apply hker t
    change r (x * y⁻¹) = 1
    rw [map_mul, map_inv, show r x = r y from eq, _root_.mul_inv_cancel]
  have : Mono μ.val := by
    constructor
    intro T a b eq
    have hbase : b ≫ f = a ≫ f := by
      rw [← μ.property, ← Category.assoc, ← Category.assoc, eq]
    let x : SchemeHomOver (a ≫ f) f := ⟨a, rfl⟩
    let y : SchemeHomOver (a ≫ f) f := ⟨b, hbase⟩
    have same : NeronModelInfra.schemeHomOverComp x μ =
        NeronModelInfra.schemeHomOverComp y μ := Subtype.ext eq
    have equal : ρ _ x = ρ _ y := by rw [← represents, ← represents, same]
    exact congrArg Subtype.val (faithful _ equal)
  exact affine_of_mono_to_affine_group (H := H) L M μ hom

end GoodReductionJacobian.RelativeGroupLaw

section

namespace GoodReductionJacobian.PartialAction

open CategoryTheory AlgebraicGeometry NeronModelInfra

universe u

/-- Apply the jet tower directly to a section fixed over every test scheme. -/
theorem isAffine_of_forall_exists_defined_act_eq
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hfix : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) :
    IsAffine G := by
  obtain ⟨d, ρ, mult, natural, lower, detects⟩ :=
    exists_generalLinearGroup_jet_of_forall_defined_act_eq k f L p a hu ha P₀ hfix
  let R (n : ℕ) {T : Scheme.{u}} (x : T ⟶ G) := ρ n (x ≫ f) ⟨x, rfl⟩
  have base (n : ℕ) {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ G) :
      R n (ψ ≫ x) = Matrix.GeneralLinearGroup.map ψ.appTop.hom (R n x) :=
    natural n _ _ ψ (Category.assoc ψ x f).symm ⟨x, rfl⟩
  -- The equations for every order together define the common kernel.
  let I := Σ n, Fin (d n) × Fin (d n)
  let equation (i : I) : Γ(G, ⊤) :=
    (R i.1 (𝟙 G)) i.2.1 i.2.2 - (1 : GL (Fin (d i.1)) Γ(G, ⊤)) i.2.1 i.2.2
  have entry {T : Scheme.{u}} (x : T ⟶ G) (n : ℕ) (b c : Fin (d n)) :
      x.appTop.hom (equation ⟨n, b, c⟩) = 0 ↔
        (R n x) b c = (1 : GL (Fin (d n)) Γ(T, ⊤)) b c := by
    have eval := base n x (𝟙 G)
    rw [Category.comp_id] at eval
    change x.appTop.hom ((R n (𝟙 G)) b c - (1 : GL (Fin (d n)) Γ(G, ⊤)) b c) = 0 ↔ _
    rw [map_sub, sub_eq_zero, eval]
    exact iff_of_eq (congrArg
      (fun M : GL (Fin (d n)) Γ(T, ⊤) =>
        (Matrix.GeneralLinearGroup.map x.appTop.hom (R n (𝟙 G))) b c = M b c)
      (map_one (Matrix.GeneralLinearGroup.map x.appTop.hom)))
  have rigid {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (.of k))
      [LocallyOfFiniteType t] (x : T ⟶ G) (hx : x ≫ f = t)
      (zero : ∀ s ∈ Set.range equation, x.appTop.hom s = 0) : x = t ≫ (L.one (𝟙 _)).val := by
    subst t
    rw [← L.one_coe_eq]
    change (⟨x, rfl⟩ : SchemeHomOver (x ≫ f) f).val = _
    refine congrArg Subtype.val
      (eq_one_of_forall_act_jet_eq_of_subsingleton k f L p V ι hι a hc P₀
        (x ≫ f) ⟨x, rfl⟩ ?_)
    intro n j hj
    apply detects n (x ≫ f) ⟨x, rfl⟩ j hj
    change R n x = 1
    apply Units.ext
    ext b c
    exact (entry x n b c).mp (zero _ (Set.mem_range_self _))
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian G := {}
  obtain ⟨N, bound⟩ := exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian
    (G := G) d R base
  refine L.isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one
    (d N) (fun t x => ρ N t x) (mult N) (natural N) ?_
  rintro T t ⟨x, hx⟩ trivialN
  subst t
  have allOrders : ∀ n, R n x = 1 := by
    apply bound x
    intro m hm
    exact Nat.decreasingInduction' (motive := fun i => R i x = 1)
      (fun i _ _ => lower i (x ≫ f) ⟨x, rfl⟩) hm trivialN
  apply Subtype.ext
  rw [L.one_coe_eq]
  apply eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton
    k f (Set.range equation) (L.one (𝟙 _)).val (fun {T} _ t _ => rigid t) (x ≫ f) x rfl
  rintro _ ⟨⟨n, b, c⟩, rfl⟩
  exact (entry x n b c).mpr (by rw [allOrders])

end GoodReductionJacobian.PartialAction
end
