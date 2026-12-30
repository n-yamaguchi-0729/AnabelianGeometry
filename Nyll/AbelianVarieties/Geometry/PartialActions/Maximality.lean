/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Nyll.AbelianVarieties.Geometry.PartialActions.Basic
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.PartialMapMemDomainToRationalMap
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Maximal compatible partial actions

Extend multiplication from an open model to a maximal partial action, prove its unit and
associativity laws, and control the boundary using properness and specialization.
-/

@[expose] public section

/-- The unique point of the spectrum of a field. -/
def fieldPoint (k : Type*) [Field k] :
    ↥(AlgebraicGeometry.Spec (CommRingCat.of k)) :=
  IsLocalRing.closedPoint k

section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory.Limits hiding pair
open Topology

universe u

namespace AbelianVarieties.NOSProofs.TranslationSpecialization

namespace Specialization

variable {R : Type u} [CommRing R]
  {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)

/-- Right translation by a point after base change. -/
noncomputable def rightMul {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) : pullback g t₀ ⟶ B :=
  (LB.mul (pullback.snd g t₀ ≫ t₀) ⟨pullback.fst g t₀, pullback.condition⟩
      (schemeHomOverComp (pullback.snd g t₀) rfl σ)).val

theorem comp_rightMul {T₀ T : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (σ : SchemeHomOver t₀ g) (ψ : T ⟶ pullback g t₀) (t' : T ⟶ Spec (CommRingCat.of R))
    (hψ : ψ ≫ (pullback.snd g t₀ ≫ t₀) = t') :
    ψ ≫ rightMul LB t₀ σ =
      (LB.mul t' ⟨ψ ≫ pullback.fst g t₀, by rw [Category.assoc, pullback.condition, ←
        Category.assoc, ← hψ, Category.assoc]⟩
        ⟨ψ ≫ pullback.snd g t₀ ≫ σ.val, by rw [Category.assoc, Category.assoc, σ.property,
          ← Category.assoc,
          ← hψ, Category.assoc]⟩).val := by
  exact congrArg Subtype.val (LB.mul_natural _ t' ψ hψ
    ⟨pullback.fst g t₀, pullback.condition⟩ (schemeHomOverComp (pullback.snd g t₀) rfl σ))

/-- Translation acts on the first coordinate while leaving the test scheme fixed. -/
private noncomputable def translateOver {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (s : SchemeHomOver t g) : pullback g t ⟶ pullback g t :=
  pullback.lift (rightMul LB t s) (pullback.snd g t) (LB.mul _ _ _).property

private theorem cancelOver {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (s : SchemeHomOver t g) :
    translateOver LB t s ≫ translateOver LB t (LB.inv t s) = 𝟙 _ := by
  let u := translateOver LB t s
  let q := pullback.snd g t
  have uq : u ≫ q = q := pullback.lift_snd _ _ _
  have up : u ≫ pullback.fst g t = rightMul LB t s := pullback.lift_fst _ _ _
  have overBase : u ≫ q ≫ t = q ≫ t := by rw [← Category.assoc, uq]
  apply pullback.hom_ext
  · rw [Category.assoc]
    unfold translateOver
    erw [pullback.lift_fst, Category.id_comp, comp_rightMul LB _ _ u _ overBase]
    let x : SchemeHomOver (q ≫ t) g := ⟨pullback.fst g t, pullback.condition⟩
    let y := schemeHomOverComp q rfl s
    refine (LB.mul_val_congr (x' := LB.mul _ x y) (y' := LB.inv _ y) up ?_).trans ?_
    · change u ≫ q ≫ (LB.inv t s).val = (LB.inv _ (schemeHomOverComp q rfl s)).val
      rw [← Category.assoc, uq, ← LB.inv_natural]
      rfl
    · rw [LB.mul_assoc, LB.mul_inv_cancel, LB.mul_one]
  · rw [Category.assoc, Category.id_comp]
    unfold translateOver
    erw [pullback.lift_snd]
    exact uq

section Top

theorem base_fst_eq (s₀ : B) (x : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g))) :
    g.base ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base x) = g.base s₀ := by
  change (pullback.fst g (B.fromSpecResidueField s₀ ≫ g) ≫ g) x = g.base s₀
  rw [pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply]

private theorem exists_specializes_fst_eq (s₀ : B)
    (e : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g))) (y : B) (hy : g.base y = g.base s₀)
    (hye : y ⤳ (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base e) :
    ∃ w : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g)),
      w ⤳ e ∧ (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base w = y := by
  -- The map to the ordinary fibre is flat by cancellation of cartesian squares.
  let t := g.base s₀
  let i := (Spec (.of R)).fromSpecResidueField t
  let k := Spec.map (g.residueFieldMap s₀)
  let b := B.fromSpecResidueField s₀ ≫ g
  have triangle : k ≫ i = b := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s₀
  let q := pullback.lift (f := g) (g := i) (pullback.fst g b) (pullback.snd g b ≫ k)
    (by rw [Category.assoc, triangle, pullback.condition])
  have square : IsPullback q (pullback.snd g b) (pullback.snd g i) k := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback g i)
    rw [pullback.lift_fst, triangle]
    exact IsPullback.of_hasPullback g b
  have flat : Flat k := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField _) _
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) square.flip flat
  have proj (z : ↥(pullback g b)) : g.fiberι t (q z) = pullback.fst g b z :=
    congrArg (fun m : pullback g b ⟶ B => m z)
      (show q ≫ g.fiberι t = pullback.fst g b from pullback.lift_fst _ _ _)
  obtain ⟨v, rfl⟩ : y ∈ Set.range (g.fiberι t) := by
    rw [Scheme.Hom.range_fiberι]
    exact hy
  rw [← proj e] at hye
  obtain ⟨w, hw, eq⟩ := Flat.generalizingMap q
    ((g.fiberι t).isEmbedding.isInducing.specializes_iff.mp hye)
  exact ⟨w, hw, (proj w).symm.trans (congrArg (g.fiberι t) eq)⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [Smooth g] [IsSeparated g] [QuasiCompact g]

omit LB [Smooth g] [IsSeparated g] [QuasiCompact g] in
private theorem residueChart (x : B)
    (closed : ∀ y : B, x ⤳ y → g y = g x → y = x) :
    LocallyOfFiniteType (B.fromSpecResidueField x) := by
  -- Delete the closed fibre only when it misses x.
  obtain ⟨V, hx, same⟩ : ∃ V : B.Opens, x ∈ V ∧ ∀ y ∈ V, x ⤳ y → g y = g x := by
    by_cases h : g x = IsLocalRing.closedPoint R
    · refine ⟨⊤, trivial, fun y _ sp => ?_⟩
      rw [h]
      exact (sp.map g.continuous).mem_closed (IsLocalRing.isClosed_singleton_closedPoint R) h
    · have zero (z : ↥(Spec (.of R))) (hz : z ≠ IsLocalRing.closedPoint R) : z.asIdeal = ⊥ := by
        by_contra ne
        exact hz (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
          (IsPrime.to_maximal_ideal (hpi := z.isPrime) ne)))
      exact ⟨g ⁻¹ᵁ ⟨{IsLocalRing.closedPoint R}ᶜ,
        (IsLocalRing.isClosed_singleton_closedPoint R).isOpen_compl⟩, h,
        fun y hy _ => PrimeSpectrum.ext ((zero _ hy).trans (zero _ h).symm)⟩
  let z : ↥(V : Scheme.{u}) := ⟨x, hx⟩
  have hz : IsClosed ({z} : Set ↥(V : Scheme.{u})) := by
    apply closure_eq_iff_isClosed.mp
    refine subset_antisymm (fun y hy => ?_) subset_closure
    have sp := (specializes_iff_mem_closure.mpr hy).map V.ι.continuous
    exact Subtype.ext (closed y.val sp (same _ y.property sp))
  have := isClosed_singleton_iff_isClosedImmersion.mp hz
  have ft : LocallyOfFiniteType ((V : Scheme.{u}).fromSpecResidueField z ≫ V.ι) := inferInstance
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField V.ι z] at ft
  have : MorphismProperty.RespectsIso (@LocallyOfFiniteType.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso (@LocallyOfFiniteType.{u})
    (Spec.map (V.ι.residueFieldMap z)) (B.fromSpecResidueField x)).mp ft

omit LB [IsSeparated g] [QuasiCompact g] in
private theorem maximalAbove (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g y = g s₀ → y = s₀)
    (e : ↑(pullback g (B.fromSpecResidueField s₀ ≫ g)))
    (maximal : ∀ y : B, y ⤳ pullback.fst g (B.fromSpecResidueField s₀ ≫ g) e →
      g y = g s₀ → y = pullback.fst g (B.fromSpecResidueField s₀ ≫ g) e) :
    ∀ w, w ⤳ e → w = e := by
  have : LocallyOfFiniteType (B.fromSpecResidueField s₀) :=
    residueChart (g := g) s₀ hs₀
  have : LocallyOfFiniteType (B.fromSpecResidueField s₀ ≫ g) := inferInstance
  have : LocallyQuasiFinite (B.fromSpecResidueField s₀ ≫ g) :=
    .of_injective (fun a b _ => Subsingleton.elim a b)
  have : LocallyQuasiFinite (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)) := inferInstance
  let π : pullback g (B.fromSpecResidueField s₀ ≫ g) ⟶ B :=
    pullback.fst g (B.fromSpecResidueField s₀ ≫ g)
  have hdisc := π.isDiscrete_preimage_singleton (π.base e)
  rw [isDiscrete_iff_discreteTopology] at hdisc
  have : DiscreteTopology
      {z : ↥(pullback g (B.fromSpecResidueField s₀ ≫ g)) // π.base z = π.base e} := hdisc
  intro w sp
  have eq := maximal _ (sp.map π.continuous) (base_fst_eq s₀ w)
  let a : {z // π z = π e} := ⟨w, eq⟩
  let b : {z // π z = π e} := ⟨e, rfl⟩
  have ab : a ⤳ b := (subtype_specializes_iff _ _).mpr sp
  exact congrArg Subtype.val (specializes_iff_eq.mp ab)

/-- Finitely many generic points suffice for the image of a closed set. -/
private theorem imageWitness {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    (π : X ⟶ Y) {E : Set X} (closed : IsClosed E) (y : Y)
    (mem : y ∈ closure (π.base '' E)) : ∃ x ∈ E, π x ⤳ y := by
  classical
  obtain ⟨S, fin, cl, irr, rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible closed
  have : Finite S := fin.to_subtype
  have cover : π.base '' ⋃₀ S ⊆ ⋃ C : S, closure {π (irr _ C.property).genericPoint} := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, hc, hx⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨C, hc⟩,
      (((irr _ hc).isGenericPoint_genericPoint
        (cl _ hc)).specializes hx |>.map π.continuous).mem_closure⟩
  obtain ⟨C, hy⟩ := Set.mem_iUnion.mp
    (closure_minimal cover (isClosed_iUnion_of_finite fun _ => isClosed_closure) mem)
  exact ⟨_, Set.mem_sUnion.mpr ⟨_, C.property,
    ((irr _ C.property).isGenericPoint_genericPoint (cl _ C.property)).mem⟩,
    specializes_iff_mem_closure.mpr hy⟩

end Top
end Specialization
end AbelianVarieties.NOSProofs.TranslationSpecialization

open AbelianVarieties.NOSProofs.TranslationSpecialization.Specialization
namespace GoodReductionJacobian.RelativeGroupLaw

theorem avoidsBadTranslations {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (.of R)} [Smooth g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g y = g b → y = b) → b ∈ U)
    (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g y = g s₀ → y = s₀)
    (η : B) (hηk : g η = IsLocalRing.closedPoint R)
    (hηmax : ∀ y : B, y ⤳ η → g y = IsLocalRing.closedPoint R → y = η) :
    η ∉ closure ((pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base ''
      ((rightMul LB (B.fromSpecResidueField s₀ ≫ g) ⟨B.fromSpecResidueField s₀, rfl⟩).base ⁻¹'
        (U : Set B)ᶜ)) := by
  classical
  set t₀ := B.fromSpecResidueField s₀ ≫ g with ht₀
  set σ : SchemeHomOver t₀ g := ⟨B.fromSpecResidueField s₀, rfl⟩ with hσ
  set p := pullback.fst g t₀ with hp
  set ρ := rightMul LB t₀ σ with hρ
  intro hη
  have hE : IsClosed (ρ.base ⁻¹' ((U : Set B)ᶜ)) := U.isOpen.isClosed_compl.preimage ρ.continuous
  have : IsNoetherian (pullback g t₀) := (isNoetherian_iff _).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨e, bad, sp⟩ := imageWitness p hE η hη
  have maxE : ∀ w, w ⤳ e → w = e := by
    apply maximalAbove s₀ hs₀
    intro y hy hbase
    change y ⤳ p e at hy
    change y = p e
    by_cases h : p e = η
    · rw [← base_fst_eq (g := g) s₀ e] at hbase
      change g y = g (p e) at hbase
      rw [h] at hbase hy ⊢
      exact hηmax _ hy (hbase.trans hηk)
    obtain ⟨_, dvr⟩ := Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R g η hηk hηmax
    have dim : Order.coheight η = 1 := by
      apply WithBot.coe_eq_coe.mp
      rw [← ringKrullDim_stalk_eq_coheight, IsDiscreteValuationRing.ringKrullDim_eq_one]
      rfl
    have strict : η < p e := ⟨sp, fun rev => h (sp.antisymm rev).eq⟩
    have finite : Order.coheight η ≠ ⊤ := dim.trans_ne ENat.one_ne_top
    have finiteImage : Order.coheight (p e) ≠ ⊤ :=
      ne_top_of_le_ne_top finite (Order.coheight_anti strict.le)
    have lt := Order.coheight_strictAnti strict (lt_top_iff_ne_top.mpr finiteImage)
    rw [dim] at lt
    have zero : Order.coheight (p e) = 0 := by
      exact le_antisymm ((ENat.lt_add_one_iff ENat.zero_ne_top).mp
        (by simpa only [zero_add] using lt)) (show (0 : ℕ∞) ≤ _ from bot_le)
    exact (hy.antisymm ((Order.coheight_eq_zero.mp zero) hy)).eq
  let u := translateOver LB t₀ σ
  let v := translateOver LB t₀ (LB.inv t₀ σ)
  have uv : u ≫ v = 𝟙 _ := cancelOver LB t₀ σ
  have vu : v ≫ u = 𝟙 _ := by
    let : Group (SchemeHomOver t₀ g) := LB.pointGroup _
    have h : LB.inv _ (LB.inv _ σ) = σ := inv_inv σ
    simpa only [h] using cancelOver LB t₀ (LB.inv t₀ σ)
  have factor : u ≫ p = ρ := pullback.lift_fst _ _ _
  apply bad
  rw [← factor, Scheme.Hom.comp_apply]
  apply hU
  intro y hy base
  obtain ⟨w, hw, rfl⟩ := exists_specializes_fst_eq s₀ (u e) y
    (base.trans (base_fst_eq s₀ _)) hy
  have back : v w ⤳ e := by
    have step := hw.map v.continuous
    rw [← Scheme.Hom.comp_apply, uv] at step
    exact step
  have eq := congrArg u.base (maxE _ back)
  rw [← Scheme.Hom.comp_apply, vu] at eq
  exact congrArg p.base eq

end GoodReductionJacobian.RelativeGroupLaw

end

section
universe u

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pair
open NeronModelInfra (SchemeHomOver)

namespace AbelianVarieties.NOSProofs.PartialActionLaws

namespace GoodReductionJacobian
open _root_.GoodReductionJacobian

namespace PartialAction
open _root_.GoodReductionJacobian.PartialAction

namespace ActionLaws

open
  AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction.OpTransport
  (geometricallyIrreducible)

section Points

variable {B T'' T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {t'' : T'' ⟶ B} {g : A ⟶ B}

theorem comp_comp (ψ' : T'' ⟶ T') (hψ' : ψ' ≫ t' = t'') (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t g) :
    schemeHomOverComp ψ' hψ' (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp (ψ' ≫ ψ) (by rw [Category.assoc, hψ, hψ']) x :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem comp_id' (h : 𝟙 T ≫ t = t) (x : SchemeHomOver t g) :
    schemeHomOverComp (𝟙 T) h x = x :=
  Subtype.ext (Category.id_comp _)

theorem comp_congr {ψ₁ ψ₂ : T' ⟶ T} (e : ψ₁ = ψ₂) (h₁ : ψ₁ ≫ t = t') (h₂ : ψ₂ ≫ t = t')
    (x : SchemeHomOver t g) :
    schemeHomOverComp ψ₁ h₁ x = schemeHomOverComp ψ₂ h₂ x := by
  subst e; rfl

end Points

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

section Calculus

variable (a : PartialAction k f p)

/-- The structure morphism of the group-model product. -/
abbrev q (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k)) :
    pullback f p ⟶ Spec (CommRingCat.of k) :=
  pullback.fst f p ≫ f

/-- The group-coordinate point of the action product. -/
def wGP (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k)) :
    SchemeHomOver (q f p) f :=
  ⟨pullback.fst f p, rfl⟩

/-- The model-coordinate point of the action product. -/
def zGP (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k)) :
    SchemeHomOver (q f p) p :=
  ⟨pullback.snd f p, pullback.condition.symm⟩

theorem pair_wGP_zGP : pair (wGP f p) (zGP f p) = 𝟙 _ := by
  apply pullback.hom_ext <;>
    simp only [pair, wGP, zGP, pullback.lift_fst, pullback.lift_snd, Category.id_comp]

/-- The structure morphism of the partial-action domain. -/
abbrev tD : (a.domain : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := a.domain.ι ≫ q f p

/-- Restrict the group-coordinate point to the action domain. -/
def wD : SchemeHomOver (tD a) f := schemeHomOverComp a.domain.ι rfl (wGP f p)

/-- Restrict the model-coordinate point to the action domain. -/
def zD : SchemeHomOver (tD a) p := schemeHomOverComp a.domain.ι rfl (zGP f p)

/-- The action arrow as a point over the product base. -/
def yD : SchemeHomOver (tD a) p :=
  ⟨a.hom, by rw [a.hom_comp, tD, q, pullback.condition]⟩

end Calculus

section Unit

variable (L : RelativeGroupLaw k f) (a : PartialAction k f p)

variable [IsIntegral P] [IsSeparated p] (V : G.Opens) [Nonempty (V : Scheme.{u})]
  (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι] (hι : ι ≫ p = V.ι ≫ f)

include hι in
theorem unitActs (hc : a.Compatible L V ι hι) : a.UnitActs L := by
  let u := pair (L.one p) (NeronModelInfra.schemeHomOverId p)
  let U := u ⁻¹ᵁ a.domain
  have nat {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t p) :
      x.val ≫ u = pair (L.one t) x := by
    unfold u
    rw [← pair_precomp x.val x.property, L.one_natural]
    exact congrArg (pair (L.one t)) (NeronModelInfra.schemeHomOverComp_id_right x)
  have factor {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t p)
      (d : a.Defined (L.one t) x) :
      ∃ b : T ⟶ (U : Scheme.{u}), b ≫ U.ι = x.val ∧ b ≫ (u ∣_ a.domain) = a.liftDom _ _ d := by
    let b := IsOpenImmersion.lift U.ι x.val (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      change u (x.val z) ∈ a.domain
      rw [← Scheme.Hom.comp_apply, nat]
      exact d ⟨_, rfl⟩)
    have bx : b ≫ U.ι = x.val := IsOpenImmersion.lift_fac _ _ _
    refine ⟨b, bx, (a.liftDom_eq _ _ d _ ?_).symm⟩
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, bx, nat]
  let v := NeronModelInfra.schemeHomOverId (V.ι ≫ f)
  obtain ⟨d, eq⟩ := hc _ (L.one _) v v (L.one_mul _ _).symm
  obtain ⟨i, hi, lift⟩ := factor _ d
  have : IsOpenImmersion (i ≫ U.ι) := by
    rw [hi, modelPoint_coe]
    change IsOpenImmersion (𝟙 _ ≫ ι)
    infer_instance
  have : IsOpenImmersion i := IsOpenImmersion.of_comp i U.ι
  have : Nonempty (U : Scheme.{u}) := Nonempty.map i inferInstance
  have : IrreducibleSpace (U : Scheme.{u}) := U.ι.isOpenEmbedding.irreducibleSpace
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have fixed : (u ∣_ a.domain) ≫ a.hom = U.ι := by
    refine ext_of_isDominant_of_isSeparated p ?_ i ?_
    · unfold u
      rw [Category.assoc, a.hom_comp, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, ← Category.assoc u, pullback.lift_snd]
      change U.ι ≫ 𝟙 P ≫ p = _
      rw [Category.id_comp]
    · rw [← Category.assoc, lift, hi]
      exact congrArg Subtype.val eq
  intro T t x hd
  obtain ⟨b, bx, bl⟩ := factor x hd
  exact Subtype.ext (by rw [act_coe, ← bl, Category.assoc, fixed, bx])

end Unit

open AbelianVarieties.NOSProofs.TranslationAutomorphisms.Translations (const)

section MoreCalculus

variable (L : RelativeGroupLaw k f) (a : PartialAction k f p)

theorem comp_nmi {T' T : Scheme.{u}} {B C : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} {g' : B ⟶ Spec (CommRingCat.of k)}
    {g : C ⟶ Spec (CommRingCat.of k)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t g') (φ : SchemeHomOver g' g) :
    schemeHomOverComp ψ hψ (NeronModelInfra.schemeHomOverComp x φ) =
      NeronModelInfra.schemeHomOverComp (schemeHomOverComp ψ hψ x) φ :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem comp_const {A : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of k)} {T' T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    schemeHomOverComp ψ hψ (const x t) = const x t' :=
  Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, const, ←
    Category.assoc, hψ])

theorem const_id {A : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of k)}
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    const x (𝟙 _) = x :=
  Subtype.ext (Category.id_comp _)

end MoreCalculus

section Structure

variable (L : RelativeGroupLaw k f)

theorem exists_kPoint [IsAlgClosed k] {X : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] {Z : Set X} (hZ : IsLocallyClosed Z) (hne : Z.Nonempty) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX,
      x.val (fieldPoint k) ∈ Z := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace tX
  obtain ⟨x, hxZ, hxc⟩ := nonempty_inter_closedPoints hne hZ
  exact ⟨⟨pointOfClosedPoint tX x hxc, pointOfClosedPoint_comp _ _ _⟩,
    (pointOfClosedPoint_apply tX x hxc (fieldPoint k)).symm ▸ hxZ⟩

theorem range_kPoint {X : Scheme.{u}} (x : Spec (CommRingCat.of k) ⟶ X) :
    Set.range x = {x (fieldPoint k)} :=
  Set.range_eq_singleton_iff.mpr fun z => congrArg x (Subsingleton.elim z _)

/-- Lift a field-valued point into an open subscheme containing its image. -/
def kLift {X : Scheme.{u}} (U : X.Opens) (x : Spec (CommRingCat.of k) ⟶ X)
    (hx : x (fieldPoint k) ∈ U) : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}) :=
  IsOpenImmersion.lift U.ι x (by
    rw [Scheme.Opens.range_ι, range_kPoint, Set.singleton_subset_iff]; exact hx)

@[reassoc (attr := simp)]
theorem kLift_ι {X : Scheme.{u}} (U : X.Opens) (x : Spec (CommRingCat.of k) ⟶ X)
    (hx : x (fieldPoint k) ∈ U) : kLift U x hx ≫ U.ι = x :=
  IsOpenImmersion.lift_fac _ _ _

/-- Left translation on the group scheme. -/
def ltrans (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ⟶ G :=
  (L.mul f (const g f) ⟨𝟙 G, Category.id_comp f⟩).val

theorem kpt_ltrans (g x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    x.val ≫ ltrans L g = (L.mul (𝟙 _) g x).val := by
  have h : schemeHomOverComp x.val x.property (L.mul f (const g f) ⟨𝟙 G, Category.id_comp f⟩) =
      L.mul (𝟙 _) g x := by
    rw [L.mul_natural, comp_const, const_id]
    congr 1
  exact congrArg Subtype.val h

/-- Translate the group coordinate of the action product. -/
def transl (p : P ⟶ Spec (CommRingCat.of k)) (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    pullback f p ⟶ pullback f p :=
  pair (L.mul (q f p) (const g (q f p)) (wGP f p)) (zGP f p)

theorem transl_q (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    transl L p g ≫ q f p = q f p := by
  simp only [transl, pair, q, pullback.lift_fst_assoc]
  exact (L.mul (q f p) (const g (q f p)) (wGP f p)).property

theorem comp_transl_wGP (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    schemeHomOverComp (transl L p g) (transl_q L g) (wGP f p) =
      L.mul (q f p) (const g (q f p)) (wGP f p) :=
  Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, transl, pair, wGP,
    pullback.lift_fst])

theorem comp_transl_zGP (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    schemeHomOverComp (transl L p g) (transl_q L g) (zGP f p) = zGP f p :=
  Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, transl, pair, zGP,
    pullback.lift_snd])

theorem transl_comp (g h : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    transl L p g ≫ transl L p h = transl L p (L.mul (𝟙 _) h g) := by
  rw [show transl L p h = pair (L.mul (q f p) (const h (q f p)) (wGP f p)) (zGP f p) from rfl,
    ← pair_precomp (transl L p g) (transl_q L g), L.mul_natural, comp_const, comp_transl_wGP,
    comp_transl_zGP, ← L.mul_assoc, transl]
  congr 2
  rw [const, const, const, ← L.mul_natural]

theorem transl_one : transl L p (L.one _) = 𝟙 _ := by
  rw [transl, const, L.one_natural, L.one_mul, pair_wGP_zGP]

scoped instance isIso_transl (g : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    IsIso (transl L p g) :=
  ⟨⟨transl L p (L.inv _ g), by rw [transl_comp, L.inv_mul_cancel, transl_one],
    by rw [transl_comp, L.mul_inv_cancel, transl_one]⟩⟩

end Structure

section Triple

variable (L : RelativeGroupLaw k f) (a : PartialAction k f p)

/-- The product parametrizing a group point and a defined action pair. -/
abbrev Ω₁ : Scheme.{u} := pullback f (tD a)

/-- The structure morphism of the iterated action product. -/
abbrev t₁ : Ω₁ a ⟶ Spec (CommRingCat.of k) := pullback.fst f (tD a) ≫ f

theorem snd_tD : pullback.snd f (tD a) ≫ tD a = t₁ a := pullback.condition.symm

/-- The first group point of the iterated action product. -/
def u₁ : SchemeHomOver (t₁ a) f := ⟨pullback.fst f (tD a), rfl⟩

/-- The second group point of the iterated action product. -/
def w₁ : SchemeHomOver (t₁ a) f := schemeHomOverComp (pullback.snd f (tD a)) (snd_tD a) (wD a)

/-- The model point of the iterated action product. -/
def z₁ : SchemeHomOver (t₁ a) p := schemeHomOverComp (pullback.snd f (tD a)) (snd_tD a) (zD a)

/-- The inner action value on the iterated product. -/
def y₁ : SchemeHomOver (t₁ a) p := schemeHomOverComp (pullback.snd f (tD a)) (snd_tD a) (yD a)

theorem innerPair : pair (w₁ a) (z₁ a) = pullback.snd f (tD a) ≫ a.domain.ι := by
  rw [w₁, z₁, pair_precomp, wD, zD, pair_precomp, pair_wGP_zGP, Category.comp_id]

/-- The pair defining the outer partial action. -/
def c₁ : Ω₁ a ⟶ pullback f p := pair (u₁ a) (y₁ a)

/-- The open domain where the outer action is defined. -/
def Ω' : (Ω₁ a).Opens := c₁ a ⁻¹ᵁ a.domain

/-- The open subset where the successive action is defined. -/
abbrev O : Scheme.{u} := (Ω' a : (Ω₁ a).Opens)

/-- The structure morphism of the successive-action domain. -/
abbrev tO : O a ⟶ Spec (CommRingCat.of k) := (Ω' a).ι ≫ t₁ a

/-- Restrict the first group point to the outer action domain. -/
def uO : SchemeHomOver (tO a) f := schemeHomOverComp (Ω' a).ι rfl (u₁ a)

/-- Restrict the second group point to the outer action domain. -/
def wO : SchemeHomOver (tO a) f := schemeHomOverComp (Ω' a).ι rfl (w₁ a)

/-- Restrict the model point to the outer action domain. -/
def zO : SchemeHomOver (tO a) p := schemeHomOverComp (Ω' a).ι rfl (z₁ a)

/-- Restrict the inner action value to the outer domain. -/
def yO : SchemeHomOver (tO a) p := schemeHomOverComp (Ω' a).ι rfl (y₁ a)

theorem defined_wO_zO : a.Defined (wO a) (zO a) := by
  unfold Defined
  rw [wO, zO, pair_precomp, innerPair]
  rintro _ ⟨z, rfl⟩
  exact (pullback.snd f (tD a) ((Ω' a).ι z)).property

theorem act_wO_zO : a.act (wO a) (zO a) (defined_wO_zO a) = yO a := by
  have l := a.liftDom_eq _ _ (defined_wO_zO a) ((Ω' a).ι ≫ pullback.snd f (tD a))
    (by rw [wO, zO, pair_precomp, innerPair, Category.assoc])
  exact Subtype.ext (by rw [act_coe, l, Category.assoc] ; rfl)

theorem defined_uO_yO : a.Defined (uO a) (yO a) := by
  rintro _ ⟨ω, rfl⟩
  rw [uO, yO, pair_precomp, Scheme.Hom.comp_apply]
  exact ω.property

/-- The iterated action on its natural domain. -/
def φO : SchemeHomOver (tO a) p := a.act (uO a) (yO a) (defined_uO_yO a)

/-- The product of the two acting group points. -/
def μO : SchemeHomOver (tO a) f := L.mul (tO a) (uO a) (wO a)

private theorem factorOn {T X Y : Scheme.{u}} (j : T ⟶ X) (g : X ⟶ Y) (U : Y.Opens)
    (h : Set.range (j ≫ g) ⊆ (U : Set Y)) :
    ∃ l : T ⟶ ((g ⁻¹ᵁ U) : Scheme.{u}), l ≫ (g ⁻¹ᵁ U).ι = j := by
  have covered : Set.range j ⊆ Set.range (g ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h ⟨x, rfl⟩
  exact ⟨IsOpenImmersion.lift _ _ covered, IsOpenImmersion.lift_fac _ _ _⟩

/-- Represent any two composable action steps in the common test scheme. -/
theorem realize {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (γ δ : SchemeHomOver t f)
    (x : SchemeHomOver t p) (hd₁ : a.Defined δ x) (hd₂ : a.Defined γ (a.act δ x hd₁)) :
    ∃ (τ : T ⟶ O a) (ht : τ ≫ tO a = t),
      schemeHomOverComp τ ht (uO a) = γ ∧ schemeHomOverComp τ ht (wO a) = δ ∧
      schemeHomOverComp τ ht (zO a) = x ∧ schemeHomOverComp τ ht (yO a) = a.act δ x hd₁ := by
  let τD := a.liftDom δ x hd₁
  have hτDt : τD ≫ tD a = t := by
    unfold τD
    rw [tD, ← Category.assoc, liftDom_ι, q, ← Category.assoc, pullback.lift_fst, δ.property]
  have eδ : schemeHomOverComp τD hτDt (wD a) = δ := by
    apply Subtype.ext
    change τD ≫ a.domain.ι ≫ pullback.fst f p = _
    unfold τD
    rw [← Category.assoc, liftDom_ι, pullback.lift_fst]
  have ex : schemeHomOverComp τD hτDt (zD a) = x := by
    apply Subtype.ext
    change τD ≫ a.domain.ι ≫ pullback.snd f p = _
    unfold τD
    rw [← Category.assoc, liftDom_ι, pullback.lift_snd]
  have ey : schemeHomOverComp τD hτDt (yD a) = a.act δ x hd₁ := rfl
  let τ₁ : T ⟶ Ω₁ a := pullback.lift γ.val τD (γ.property.trans hτDt.symm)
  have hτ₁f : τ₁ ≫ pullback.fst f (tD a) = γ.val := pullback.lift_fst _ _ _
  have hτ₁s : τ₁ ≫ pullback.snd f (tD a) = τD := pullback.lift_snd _ _ _
  have hτ₁t : τ₁ ≫ t₁ a = t := by rw [t₁, ← Category.assoc, hτ₁f]; exact γ.property
  have eu₁ : schemeHomOverComp τ₁ hτ₁t (u₁ a) = γ := Subtype.ext hτ₁f
  have ew₁ : schemeHomOverComp τ₁ hτ₁t (w₁ a) = δ := by
    rw [w₁, comp_comp, comp_congr hτ₁s _ hτDt, eδ]
  have ez₁ : schemeHomOverComp τ₁ hτ₁t (z₁ a) = x := by
    rw [z₁, comp_comp, comp_congr hτ₁s _ hτDt, ex]
  have ey₁ : schemeHomOverComp τ₁ hτ₁t (y₁ a) = a.act δ x hd₁ := by
    rw [y₁, comp_comp, comp_congr hτ₁s _ hτDt, ey]
  have hc₁ : τ₁ ≫ c₁ a = pair γ (a.act δ x hd₁) := by
    rw [c₁, ← pair_precomp τ₁ hτ₁t, eu₁, ey₁]
  obtain ⟨τ, hτ⟩ := factorOn τ₁ (c₁ a) a.domain (by rw [hc₁]; exact hd₂)
  have hτt : τ ≫ tO a = t := by erw [tO, ← Category.assoc, hτ, hτ₁t]
  refine ⟨τ, hτt, ?_, ?_, ?_, ?_⟩
  · erw [uO, comp_comp, comp_congr hτ _ hτ₁t, eu₁]
  · erw [wO, comp_comp, comp_congr hτ _ hτ₁t, ew₁]
  · erw [zO, comp_comp, comp_congr hτ _ hτ₁t, ez₁]
  · erw [yO, comp_comp, comp_congr hτ _ hτ₁t, ey₁]

end Triple

section Equality

variable (L : RelativeGroupLaw k f) (a : PartialAction k f p)

/-- The comparison domain where the product action is defined. -/
def Dset : (O a).Opens := pair (μO L a) (zO a) ⁻¹ᵁ a.domain

/-- The open subset where both sides of associativity are defined. -/
abbrev OD : Scheme.{u} := (Dset L a : (O a).Opens)

/-- The structure morphism of the associativity comparison domain. -/
abbrev tOD : OD L a ⟶ Spec (CommRingCat.of k) := (Dset L a).ι ≫ tO a

/-- Restrict the first group point to the comparison domain. -/
def uOD : SchemeHomOver (tOD L a) f := schemeHomOverComp (Dset L a).ι rfl (uO a)

/-- Restrict the second group point to the comparison domain. -/
def wOD : SchemeHomOver (tOD L a) f := schemeHomOverComp (Dset L a).ι rfl (wO a)

/-- Restrict the model point to the comparison domain. -/
def zOD : SchemeHomOver (tOD L a) p := schemeHomOverComp (Dset L a).ι rfl (zO a)

/-- Restrict the inner action value to the comparison domain. -/
def yOD : SchemeHomOver (tOD L a) p := schemeHomOverComp (Dset L a).ι rfl (yO a)

/-- The iterated action on the comparison domain. -/
def φOD : SchemeHomOver (tOD L a) p := schemeHomOverComp (Dset L a).ι rfl (φO a)

/-- The product group point on the comparison domain. -/
def μOD : SchemeHomOver (tOD L a) f := L.mul (tOD L a) (uOD L a) (wOD L a)

theorem comp_μO : schemeHomOverComp (Dset L a).ι rfl (μO L a) = μOD L a := by
  rw [μO, L.mul_natural]; rfl

theorem defined_wOD_zOD : a.Defined (wOD L a) (zOD L a) :=
  defined_comp a _ _ _ _ (defined_wO_zO a)

theorem act_wOD_zOD : a.act (wOD L a) (zOD L a) (defined_wOD_zOD L a) = yOD L a := by
  rw [yOD, ← act_wO_zO]; exact act_comp a _ _ _ _ _ _

theorem defined_uOD_yOD : a.Defined (uOD L a) (yOD L a) :=
  defined_comp a _ _ _ _ (defined_uO_yO a)

theorem act_uOD_yOD : a.act (uOD L a) (yOD L a) (defined_uOD_yOD L a) = φOD L a :=
  act_comp a _ _ _ _ _ _

theorem defined_μOD_zOD : a.Defined (μOD L a) (zOD L a) := by
  rintro _ ⟨ω, rfl⟩
  rw [← comp_μO, zOD, pair_precomp, Scheme.Hom.comp_apply]
  exact ω.property

/-- The product action on the comparison domain. -/
def ψOD : SchemeHomOver (tOD L a) p := a.act (μOD L a) (zOD L a) (defined_μOD_zOD L a)

theorem isReduced_OD [Smooth f] [IsIntegral P] [LocallyOfFiniteType p] : IsReduced (OD L a) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsReduced (pullback f p) := isReduced_of_smooth_of_isReduced (pullback.snd f p)
  have : IsLocallyNoetherian (pullback f p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f p)
  have : IsReduced (a.domain : Scheme.{u}) := isReduced_of_isOpenImmersion a.domain.ι
  have : IsReduced (Ω₁ a) := isReduced_of_smooth_of_isReduced (pullback.snd f (tD a))
  have : IsReduced (O a) := isReduced_of_isOpenImmersion (Ω' a).ι
  exact isReduced_of_isOpenImmersion (Dset L a).ι

theorem irreducibleSpace_OD [GeometricallyIrreducible f] [UniversallyOpen f] [IsIntegral P]
    [Nonempty (OD L a)] : IrreducibleSpace (OD L a) := by
  have : Nonempty (O a) := Nonempty.map (Dset L a).ι inferInstance
  have : Nonempty (Ω₁ a) := Nonempty.map (Ω' a).ι inferInstance
  have : Nonempty (a.domain : Scheme.{u}) := Nonempty.map (pullback.snd f (tD a)) inferInstance
  have : IrreducibleSpace (a.domain : Scheme.{u}) := a.domain.ι.isOpenEmbedding.irreducibleSpace
  have : IrreducibleSpace (O a) := (Ω' a).ι.isOpenEmbedding.irreducibleSpace
  exact (Dset L a).ι.isOpenEmbedding.irreducibleSpace

theorem nonempty_kPoint_V [IsAlgClosed k] [LocallyOfFiniteType f] (V : G.Opens)
    [Nonempty (V : Scheme.{u})] :
    Nonempty (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (V.ι ≫ f)) := by
  have hne : (V : Set G).Nonempty := (Scheme.Opens.nonempty_iff _).mp inferInstance
  obtain ⟨g, hg⟩ := exists_kPoint f V.is_open'.isLocallyClosed hne
  exact ⟨⟨kLift V g.val hg, by rw [← Category.assoc, kLift_ι]; exact g.property⟩⟩

variable {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f)

include hι in
theorem exists_kPoint_OD (hc : a.Compatible L V ι hι)
    (v₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (V.ι ≫ f)) :
    ∃ (o : Spec (CommRingCat.of k) ⟶ OD L a) (ho : o ≫ tOD L a = 𝟙 _),
      schemeHomOverComp o ho (uOD L a) = L.one _ ∧
      schemeHomOverComp o ho (wOD L a) = L.one _ ∧
      schemeHomOverComp o ho (zOD L a) = modelPoint ι hι v₀ := by
  obtain ⟨hde, eact⟩ := hc (𝟙 _) (L.one _) v₀ v₀ (by rw [L.one_mul])
  have twice : a.Defined (L.one _) (a.act _ _ hde) := by rw [eact]; exact hde
  obtain ⟨oO, hoOt, euO, ewO, ezO, -⟩ := realize a _ _ _ _ hde twice
  have eμO : schemeHomOverComp oO hoOt (μO L a) = L.one _ := by
    rw [μO, L.mul_natural, euO, ewO, L.one_mul]
  have hoD : oO (fieldPoint k) ∈ Dset L a := by
    change pair (μO L a) (zO a) (oO _) ∈ a.domain
    rw [← Scheme.Hom.comp_apply, ← pair_precomp oO hoOt, eμO, ezO]
    exact hde ⟨_, rfl⟩
  refine ⟨kLift (Dset L a) oO hoD, by rw [tOD, kLift_ι_assoc, hoOt], ?_, ?_, ?_⟩
  · rw [uOD, comp_comp, comp_congr (kLift_ι _ _ _) _ hoOt, euO]
  · rw [wOD, comp_comp, comp_congr (kLift_ι _ _ _) _ hoOt, ewO]
  · rw [zOD, comp_comp, comp_congr (kLift_ι _ _ _) _ hoOt, ezO]

include hι in
theorem ψOD_eq_φOD [IsAlgClosed k] [GeometricallyIrreducible f] [UniversallyOpen f] [Smooth f]
    [IsIntegral P] [LocallyOfFiniteType p] [IsSeparated p]
    [Nonempty (V : Scheme.{u})] [IsOpenImmersion ι] (hc : a.Compatible L V ι hι) :
    ψOD L a = φOD L a := by
  -- Pull back the chart instead of choosing inverse images of individual points.
  let Z := (zOD L a).val
  let B := pullback Z ι
  let i := pullback.fst Z ι
  let j := pullback.snd Z ι
  let tW₁ := i ≫ tOD L a
  let u' := schemeHomOverComp i rfl (uOD L a)
  let w' := schemeHomOverComp i rfl (wOD L a)
  let x' : SchemeHomOver tW₁ (V.ι ≫ f) := ⟨j, by
    unfold j Z
    rw [← hι, ← Category.assoc, ← pullback.condition, Category.assoc, (zOD L a).property]⟩
  let VG : SchemeHomOver (V.ι ≫ f) f := ⟨V.ι, rfl⟩
  let vx : SchemeHomOver tW₁ f := L.mul tW₁ w' (NeronModelInfra.schemeHomOverComp x' VG)
  let uvx : SchemeHomOver tW₁ f := L.mul tW₁ u' vx
  let W₂ : B.Opens := vx.val ⁻¹ᵁ V ⊓ uvx.val ⁻¹ᵁ V
  let jW : (W₂ : Scheme.{u}) ⟶ OD L a := W₂.ι ≫ i
  have hjt : jW ≫ tOD L a = W₂.ι ≫ tW₁ := Category.assoc _ _ _
  let t₂ := W₂.ι ≫ tW₁
  let u₂ : SchemeHomOver t₂ f := schemeHomOverComp jW hjt (uOD L a)
  let w₂ : SchemeHomOver t₂ f := schemeHomOverComp jW hjt (wOD L a)
  let x₂ : SchemeHomOver t₂ (V.ι ≫ f) := schemeHomOverComp W₂.ι rfl x'
  have eu₂ : schemeHomOverComp W₂.ι rfl u' = u₂ := comp_comp _ _ _ _ _
  have ew₂ : schemeHomOverComp W₂.ι rfl w' = w₂ := comp_comp _ _ _ _ _
  have ez₂ : schemeHomOverComp jW hjt (zOD L a) = modelPoint ι hι x₂ := by
    apply Subtype.ext
    change (W₂.ι ≫ i) ≫ Z = (W₂.ι ≫ j) ≫ ι
    unfold i
    rw [Category.assoc, Category.assoc, pullback.condition]
  have evx : schemeHomOverComp W₂.ι rfl vx =
      L.mul t₂ w₂ (NeronModelInfra.schemeHomOverComp x₂ VG) := by
    rw [L.mul_natural, comp_nmi, ew₂]
  have euvx : schemeHomOverComp W₂.ι rfl uvx =
      L.mul t₂ u₂ (L.mul t₂ w₂ (NeronModelInfra.schemeHomOverComp x₂ VG)) := by
    rw [L.mul_natural, evx, eu₂]
  have restrict (g : SchemeHomOver tW₁ f) (inside : W₂ ≤ g.val ⁻¹ᵁ V) :
      ∃ point : SchemeHomOver t₂ (V.ι ≫ f),
        NeronModelInfra.schemeHomOverComp point VG = schemeHomOverComp W₂.ι rfl g := by
    let b := IsOpenImmersion.lift V.ι (W₂.ι ≫ g.val) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact inside x.property)
    have h : b ≫ V.ι = W₂.ι ≫ g.val := IsOpenImmersion.lift_fac _ _ _
    exact ⟨⟨b, by rw [← Category.assoc, h, Category.assoc, g.property]⟩, Subtype.ext h⟩
  obtain ⟨vxV, hvxV⟩ := restrict vx inf_le_left
  obtain ⟨uvxV, huvxV⟩ := restrict uvx inf_le_right
  rw [evx] at hvxV
  rw [euvx, ← hvxV] at huvxV
  -- Evaluate the two paths through the same three model points.
  have step {g : SchemeHomOver (tOD L a) f} {z : SchemeHomOver (tOD L a) p}
      (d : a.Defined g z) (v w : SchemeHomOver t₂ (V.ι ≫ f))
      (src : schemeHomOverComp jW hjt z = modelPoint ι hι v)
      (dst : NeronModelInfra.schemeHomOverComp w VG =
        L.mul t₂ (schemeHomOverComp jW hjt g) (NeronModelInfra.schemeHomOverComp v VG)) :
      schemeHomOverComp jW hjt (a.act g z d) = modelPoint ι hι w := by
    obtain ⟨d', e⟩ := hc _ _ _ _ dst
    exact (a.act_comp jW hjt g z d (a.defined_comp jW hjt g z d)).symm.trans
      ((a.act_congr rfl src _ d').trans e)
  have mid := step (defined_wOD_zOD L a) x₂ vxV ez₂ hvxV
  rw [act_wOD_zOD] at mid
  have two := step (defined_uOD_yOD L a) vxV uvxV mid huvxV
  rw [act_uOD_yOD] at two
  have one := step (defined_μOD_zOD L a) x₂ uvxV ez₂ (by
    rw [μOD, L.mul_natural, huvxV, hvxV, L.mul_assoc])
  have hagree : jW ≫ (ψOD L a).val = jW ≫ (φOD L a).val :=
    congrArg Subtype.val (one.trans two.symm)
  have : LocallyOfFiniteType f := inferInstance
  obtain ⟨v₀⟩ := nonempty_kPoint_V (f := f) V
  obtain ⟨o, ho, eou, eow, eoz⟩ := exists_kPoint_OD L a ι hι hc v₀
  let oW := pullback.lift (f := Z) (g := ι) o v₀.val (congrArg Subtype.val eoz)
  have oi : oW ≫ i = o := pullback.lift_fst _ _ _
  have hoWt : oW ≫ tW₁ = 𝟙 _ := by
    unfold tW₁
    rw [← Category.assoc, oi, ho]
  have eox : schemeHomOverComp oW hoWt x' = v₀ := Subtype.ext (pullback.lift_snd _ _ _)
  have eow' : schemeHomOverComp oW hoWt w' = L.one _ := by
    unfold w'
    rw [comp_comp, comp_congr oi _ ho, eow]
  have eou' : schemeHomOverComp oW hoWt u' = L.one _ := by
    unfold u'
    rw [comp_comp, comp_congr oi _ ho, eou]
  have eovx : schemeHomOverComp oW hoWt vx = NeronModelInfra.schemeHomOverComp v₀ VG := by
    rw [L.mul_natural, comp_nmi, eow', eox, L.one_mul]
  have eouvx : schemeHomOverComp oW hoWt uvx = NeronModelInfra.schemeHomOverComp v₀ VG := by
    rw [L.mul_natural, eovx, eou', L.one_mul]
  have hv₀V : (NeronModelInfra.schemeHomOverComp v₀ VG).val (fieldPoint k) ∈ V := by
    rw [NeronModelInfra.schemeHomOverComp_coe, Scheme.Hom.comp_apply]
    exact (v₀.val _).property
  have : Nonempty (W₂ : Scheme.{u}) := ⟨⟨oW (fieldPoint k), by
    constructor
    · change vx.val (oW _) ∈ V
      rw [← Scheme.Hom.comp_apply, ← GoodReductionJacobian.schemeHomOverComp_coe oW hoWt,
        eovx]; exact hv₀V
    · change uvx.val (oW _) ∈ V
      rw [← Scheme.Hom.comp_apply, ← GoodReductionJacobian.schemeHomOverComp_coe oW hoWt,
        eouvx]; exact hv₀V⟩⟩
  have : Nonempty (OD L a) := Nonempty.map jW inferInstance
  have : IsReduced (OD L a) := isReduced_OD L a
  have : IrreducibleSpace (OD L a) := irreducibleSpace_OD L a
  have : IsOpenImmersion jW := by unfold jW i; infer_instance
  have : IsDominant jW := ⟨jW.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  apply Subtype.ext
  exact ext_of_isDominant_of_isSeparated p (by rw [(ψOD L a).property,
    (φOD L a).property]) jW hagree

end Equality

section Definedness

variable (L : RelativeGroupLaw k f) (a : PartialAction k f p)

theorem act_comp_μO {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f)
    [IsAlgClosed k] [GeometricallyIrreducible f] [UniversallyOpen f] [Smooth f]
    [IsIntegral P] [LocallyOfFiniteType p] [IsSeparated p]
    [Nonempty (V : Scheme.{u})] [IsOpenImmersion ι] (hc : a.Compatible L V ι hι)
    {T : Scheme.{u}} (τ : T ⟶ O a) {t : T ⟶ Spec (CommRingCat.of k)} (hτ : τ ≫ tO a = t)
    (hdef : a.Defined (schemeHomOverComp τ hτ (μO L a)) (schemeHomOverComp τ hτ (zO a))) :
    a.act _ _ hdef = schemeHomOverComp τ hτ (φO a) := by
  obtain ⟨τ', hτ'⟩ := factorOn τ (pair (μO L a) (zO a)) a.domain
    (by rw [← pair_precomp τ hτ]; exact hdef)
  have hτ't : τ' ≫ tOD L a = t := by erw [tOD, ← Category.assoc, hτ', hτ]
  have e1 : schemeHomOverComp τ hτ (μO L a) = schemeHomOverComp τ' hτ't (μOD L a) := by
    rw [← comp_μO]
    apply Subtype.ext
    exact (congrArg (· ≫ (μO L a).val) hτ'.symm).trans (Category.assoc _ _ _)
  have e2 : schemeHomOverComp τ hτ (zO a) = schemeHomOverComp τ' hτ't (zOD L a) := by
    apply Subtype.ext
    exact (congrArg (· ≫ (zO a).val) hτ'.symm).trans (Category.assoc _ _ _)
  have e3 : schemeHomOverComp τ hτ (φO a) = schemeHomOverComp τ' hτ't (φOD L a) := by
    apply Subtype.ext
    exact (congrArg (· ≫ (φO a).val) hτ'.symm).trans (Category.assoc _ _ _)
  rw [act_congr a e1 e2 hdef (defined_comp a τ' hτ't _ _ (defined_μOD_zOD L a)),
    act_comp a τ' hτ't _ _ (defined_μOD_zOD L a), e3, ← ψOD_eq_φOD L a ι hι hc]
  rfl

theorem le_dom_of_equiv [IsReduced (pullback f p)] [P.IsSeparated] (hm : a.Maximal)
    (π' : (pullback f p).PartialMap P) (h : π'.equiv a.toPartialMap) : π'.domain ≤ a.domain := by
  have h1 : π'.toRationalMap = a.toPartialMap.toRationalMap :=
    Scheme.PartialMap.toRationalMap_eq_iff.mpr h
  have h2 : a.toPartialMap.toRationalMap.domain = a.domain := by
    refine hm a.toPartialMap.toRationalMap.domain a.toPartialMap.toRationalMap.toPartialMap.hom
      a.toPartialMap.le_domain_toRationalMap ?_
    exact a.toPartialMap.toPartialMap_toRationalMap_restrict
  calc π'.domain ≤ π'.toRationalMap.domain := π'.le_domain_toRationalMap
    _ = a.domain := by rw [h1, h2]

variable (u₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)

/-- Insert a fixed group point into the iterated action product. -/
def slice : (a.domain : Scheme.{u}) ⟶ Ω₁ a :=
  pullback.lift (tD a ≫ u₀.val) (𝟙 _) (by rw [Category.assoc, u₀.property, Category.comp_id,
    Category.id_comp])

@[reassoc (attr := simp)]
theorem slice_fst : slice a u₀ ≫ pullback.fst f (tD a) = tD a ≫ u₀.val := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem slice_snd : slice a u₀ ≫ pullback.snd f (tD a) = 𝟙 _ := pullback.lift_snd _ _ _

theorem slice_t₁ : slice a u₀ ≫ t₁ a = tD a := by
  rw [t₁, slice_fst_assoc, u₀.property, Category.comp_id]

theorem comp_slice_u₁ : schemeHomOverComp (slice a u₀) (slice_t₁ a u₀) (u₁ a) = const u₀ (tD a) :=
  Subtype.ext (slice_fst a u₀)

theorem comp_slice_w₁ : schemeHomOverComp (slice a u₀) (slice_t₁ a u₀) (w₁ a) = wD a := by
  rw [w₁, comp_comp, comp_congr (slice_snd a u₀) _ (Category.id_comp _), comp_id']

theorem comp_slice_z₁ : schemeHomOverComp (slice a u₀) (slice_t₁ a u₀) (z₁ a) = zD a := by
  rw [z₁, comp_comp, comp_congr (slice_snd a u₀) _ (Category.id_comp _), comp_id']

/-- The slice domain where the iterated action is defined. -/
def E : (a.domain : Scheme.{u}).Opens := slice a u₀ ⁻¹ᵁ Ω' a

/-- The structure morphism of the fixed-translation domain. -/
abbrev tE : ((E a u₀ : (a.domain : Scheme.{u}).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of k) :=
  (E a u₀).ι ≫ tD a

/-- Lift the slice to the outer action domain. -/
def sliceE : ((E a u₀ : (a.domain : Scheme.{u}).Opens) : Scheme.{u}) ⟶ O a :=
  slice a u₀ ∣_ Ω' a

@[reassoc (attr := simp)]
theorem sliceE_ι : sliceE a u₀ ≫ (Ω' a).ι = (E a u₀).ι ≫ slice a u₀ := morphismRestrict_ι _ _

theorem sliceE_tO : sliceE a u₀ ≫ tO a = tE a u₀ := by
  rw [tO, sliceE_ι_assoc, slice_t₁]

theorem comp_sliceE_uO :
    schemeHomOverComp (sliceE a u₀) (sliceE_tO a u₀) (uO a) = const u₀ (tE a u₀) := by
  rw [uO, comp_comp, comp_congr (sliceE_ι a u₀) _ (by rw [Category.assoc, slice_t₁]),
    ← comp_comp _ rfl _ (slice_t₁ a u₀), comp_slice_u₁, comp_const]

theorem comp_sliceE_wO : schemeHomOverComp (sliceE a u₀) (sliceE_tO a u₀) (wO a) =
    schemeHomOverComp (E a u₀).ι rfl (wD a) := by
  rw [wO, comp_comp, comp_congr (sliceE_ι a u₀) _ (by rw [Category.assoc, slice_t₁]),
    ← comp_comp _ rfl _ (slice_t₁ a u₀), comp_slice_w₁]

theorem comp_sliceE_zO : schemeHomOverComp (sliceE a u₀) (sliceE_tO a u₀) (zO a) =
    schemeHomOverComp (E a u₀).ι rfl (zD a) := by
  rw [zO, comp_comp, comp_congr (sliceE_ι a u₀) _ (by rw [Category.assoc, slice_t₁]),
    ← comp_comp _ rfl _ (slice_t₁ a u₀), comp_slice_z₁]

/-- The translated pair used to extend the action domain. -/
def ε : ((E a u₀ : (a.domain : Scheme.{u}).Opens) : Scheme.{u}) ⟶ pullback f p :=
  (E a u₀).ι ≫ a.domain.ι ≫ transl L p u₀

scoped instance : IsOpenImmersion (ε L a u₀) := by
  unfold ε; infer_instance

theorem ε_eq : ε L a u₀ = sliceE a u₀ ≫ pair (μO L a) (zO a) := by
  rw [← pair_precomp (sliceE a u₀) (sliceE_tO a u₀), μO, L.mul_natural, comp_sliceE_uO,
    comp_sliceE_wO,
    comp_sliceE_zO, ε, transl, ← pair_precomp (a.domain.ι) rfl, L.mul_natural, comp_const, ← wD,
      ← zD,
    ← pair_precomp (E a u₀).ι rfl, L.mul_natural, comp_const]

theorem defined_μO_zO {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f)
    [IsAlgClosed k] [GeometricallyIrreducible f] [UniversallyOpen f] [Smooth f]
    [LocallyOfFiniteType f] [IsIntegral P] [LocallyOfFiniteType p] [IsSeparated p]
    [Nonempty (V : Scheme.{u})] [IsOpenImmersion ι] (hc : a.Compatible L V ι hι)
    (hm : a.Maximal) : a.Defined (μO L a) (zO a) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsReduced (pullback f p) := isReduced_of_smooth_of_isReduced (pullback.snd f p)
  have : P.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  suffices h : ∀ ω : O a, ω ∈ Dset L a by rintro _ ⟨ω, rfl⟩; exact h ω
  intro ω
  by_contra hω
  obtain ⟨ωk, hωk⟩ :=
    exists_kPoint (tO a) (Dset L a).is_open'.isClosed_compl.isLocallyClosed ⟨ω, hω⟩
  let u₀ : SchemeHomOver (𝟙 _) f := schemeHomOverComp ωk.val ωk.property (uO a)
  let d₀ : Spec (CommRingCat.of k) ⟶ (a.domain : Scheme.{u}) :=
    ωk.val ≫ (Ω' a).ι ≫ pullback.snd f (tD a)
  have base : d₀ ≫ tD a = 𝟙 _ := by
    simp only [d₀, Category.assoc, snd_tD]
    exact ωk.property
  have hd₀ : d₀ ≫ slice a u₀ = ωk.val ≫ (Ω' a).ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, slice_fst, ← Category.assoc, base, Category.id_comp]
      rfl
    · rw [Category.assoc, slice_snd, Category.comp_id, Category.assoc]
  obtain ⟨d₀E, hd₀Eι⟩ := factorOn d₀ (slice a u₀) (Ω' a) (by
    rw [hd₀]
    rintro _ ⟨x, rfl⟩
    exact (ωk.val x).property)
  -- Both charts are dense once the slice has a single point. Their overlap
  -- therefore compares the two rational maps without choosing another point.
  let E₃ := ε L a u₀ ⁻¹ᵁ a.domain
  have common : (E₃ : Set (E a u₀ : Scheme.{u})).Nonempty := by
    have openImage := (ε L a u₀).isOpenEmbedding.isOpen_range
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := nonempty_preirreducible_inter openImage a.domain.isOpen
      ⟨_, d₀E (fieldPoint k), rfl⟩ ⟨_, (d₀ (fieldPoint k)).property⟩
    exact ⟨x, hx⟩
  let W : (pullback f p).Opens := ε L a u₀ ''ᵁ E₃
  have hWr : W ≤ Scheme.Hom.opensRange (ε L a u₀) := Scheme.Hom.image_le_opensRange _ _
  have hWd : W ≤ a.domain := by
    rintro _ ⟨e, he, rfl⟩; exact he
  have hWdense : Dense (W : Set ↥(pullback f p)) :=
    W.is_open'.dense (by obtain ⟨x, hx⟩ := common; exact ⟨_, x, hx, rfl⟩)
  let π' : (pullback f p).PartialMap P :=
    ⟨Scheme.Hom.opensRange (ε L a u₀),
      (Scheme.Hom.opensRange (ε L a u₀)).is_open'.dense ⟨_, ⟨d₀E (fieldPoint k), rfl⟩⟩,
      (Scheme.Hom.isoOpensRange (ε L a u₀)).inv ≫ sliceE a u₀ ≫ (φO a).val⟩
  have hequiv : π'.equiv a.toPartialMap := by
    refine ⟨W, hWdense, hWr, hWd, ?_⟩
    change (pullback f p).homOfLE hWr ≫ (Scheme.Hom.isoOpensRange (ε L a u₀)).inv ≫ sliceE a u₀ ≫
        (φO a).val = (pullback f p).homOfLE hWd ≫ a.hom
    have hiso : (Scheme.Hom.isoImage (ε L a u₀) E₃).hom ≫ (pullback f p).homOfLE hWr ≫
        (Scheme.Hom.isoOpensRange (ε L a u₀)).inv = E₃.ι := by
      rw [← cancel_mono (ε L a u₀), Category.assoc, Category.assoc,
        Scheme.Hom.isoOpensRange_inv_comp, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι]
    have hτ : (E₃.ι ≫ sliceE a u₀) ≫ tO a = E₃.ι ≫ tE a u₀ := by rw [Category.assoc, sliceE_tO]
    have hdef : a.Defined (schemeHomOverComp (E₃.ι ≫ sliceE a u₀) hτ (μO L a))
        (schemeHomOverComp (E₃.ι ≫ sliceE a u₀) hτ (zO a)) := by
      rintro _ ⟨e, rfl⟩
      rw [pair_precomp, Category.assoc, ← ε_eq, Scheme.Hom.comp_apply]
      exact e.property
    have hlift : a.liftDom _ _ hdef = (Scheme.Hom.isoImage (ε L a u₀) E₃).hom ≫
        (pullback f p).homOfLE hWd :=
      liftDom_eq a _ _ hdef _ (by
        rw [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι, pair_precomp, ε_eq,
          Category.assoc])
    have key := congrArg Subtype.val (act_comp_μO L a ι hι hc (E₃.ι ≫ sliceE a u₀) hτ hdef)
    rw [act_coe, hlift, GoodReductionJacobian.schemeHomOverComp_coe] at key
    simp only [Category.assoc] at key
    rw [← cancel_epi (Scheme.Hom.isoImage (ε L a u₀) E₃).hom, reassoc_of% hiso]
    exact key.symm
  have hle := le_dom_of_equiv a hm π' hequiv
  have hd₀ε : ε L a u₀ (d₀E (fieldPoint k)) ∈ a.domain :=
    hle ⟨_, rfl⟩
  have hsl : d₀E ≫ sliceE a u₀ = ωk.val := by
    erw [← cancel_mono (Ω' a).ι, Category.assoc, sliceE_ι, ← Category.assoc, hd₀Eι, hd₀]
  apply hωk
  change pair (μO L a) (zO a) (ωk.val _) ∈ a.domain
  erw [← hsl, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (sliceE a u₀), ← ε_eq]
  exact hd₀ε

end Definedness

end ActionLaws

end PartialAction

end GoodReductionJacobian
end AbelianVarieties.NOSProofs.PartialActionLaws

end

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits hiding pair
open _root_.AlgebraicGeometry
open _root_.NeronModelInfra
open _root_.GoodReductionJacobian
open _root_.AbelianVarieties.NOSProofs.PartialActionLaws.GoodReductionJacobian

open AbelianVarieties.NOSProofs.PartialActionLaws.GoodReductionJacobian.PartialAction.ActionLaws
  (defined_μO_zO realize unitActs act_comp_μO μO defined_uO_yO)
open AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction
open OpTransport
  (geometricallyIrreducible)

namespace GoodReductionJacobian.PartialAction

theorem unitActs_and_assoc_of_compatible_of_maximal
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι) (hm : a.Maximal) :
    a.UnitActs L ∧ a.Assoc L := by
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  refine ⟨fun {T} => unitActs L a V ι hι hc (T := T), ?_⟩
  intro T t γ δ x d e
  obtain ⟨u, hu, eg, ed, ex, ey⟩ := realize a t γ δ x d e
  have prod : GoodReductionJacobian.schemeHomOverComp u hu (μO L a) = L.mul t γ δ := by
    rw [μO, L.mul_natural, eg, ed]
  have step := a.defined_comp u hu _ _ (defined_μO_zO L a ι hι hc hm)
  have total : a.Defined (L.mul t γ δ) x := by rwa [prod, ex] at step
  refine ⟨total, ?_⟩
  have outside := a.defined_comp u hu _ _ (defined_uO_yO a)
  rw [a.act_congr eg.symm ey.symm e outside, a.act_comp u hu _ _ (defined_uO_yO a),
    a.act_congr prod.symm ex.symm total step, act_comp_μO L a ι hι hc u hu step] ; rfl

end GoodReductionJacobian.PartialAction

end

section
open _root_.CategoryTheory
open _root_.CategoryTheory.Limits hiding pair
open _root_.AlgebraicGeometry
open _root_.NeronModelInfra
open _root_.GoodReductionJacobian

universe u

open AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction
open OpTransport

namespace GoodReductionJacobian.PartialAction

theorem hom_base_notMem_of_snd_notMem_of_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p]
      [IsIntegral P]
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
    (a : PartialAction k f p)
    (hc : a.Compatible L V (ι ≫ D.ι) (by rw [Category.assoc, ← hτ, ← Category.assoc, hτι]))
    (z : ↥(a.domain : Scheme.{u})) (hz : (pullback.snd f p).base (a.domain.ι.base z) ∉
      (D : Set P)) :
    a.hom.base z ∉ (D : Set P) := by
  intro inside
  let U := a.hom ⁻¹ᵁ D
  let s := U.ι ≫ a.domain.ι
  let x := s ≫ pullback.snd f p
  let t := x ≫ p
  let γ : SchemeHomOver t f := ⟨s ≫ pullback.fst f p, by
    rw [Category.assoc, pullback.condition, ← Category.assoc]⟩
  let b : SchemeHomOver t f := ⟨(a.hom ∣_ D) ≫ τ, by
    rw [Category.assoc, hτ, ← Category.assoc, morphismRestrict_ι, Category.assoc, a.hom_comp]
    simp only [t, x, s, Category.assoc]; rfl⟩
  -- Recover the original group coordinate by left division.
  let y := L.mul t (L.inv t γ) b
  let test := pullback.lift (f := p) (g := f) x y.val y.property.symm
  let graph := pullback.lift (f := p) (g := f) D.ι τ hτ.symm
  have : IsProper (graph ≫ pullback.snd p f) := by
    unfold graph
    rw [pullback.lift_snd]
    infer_instance
  have : IsProper graph := IsProper.of_comp graph (pullback.snd p f)
  let j := ι ≫ D.ι
  have hj : j ≫ p = V.ι ≫ f := by
    unfold j
    rw [Category.assoc, ← hτ, ← Category.assoc, hτι]
  let l := θd f L p j hj a hc
  let v := vW f L p j hj
  let w := wW f L p j hj
  have output : l ≫ a.hom = w.val ≫ j := θd_hom f L p j hj a hc
  let i := IsOpenImmersion.lift U.ι l (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨r, rfl⟩
    change a.hom (l r) ∈ D
    unfold j
    rw [← Scheme.Hom.comp_apply, output, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact (ι _).property)
  have il : i ≫ U.ι = l := IsOpenImmersion.lift_fac _ _ _
  have square : i ≫ s = (Wch f L p j hj).ι ≫ pullback.fst _ _ := by
    unfold s
    rw [← Category.assoc, il]
    exact θd_ι f L p j hj a hc
  have ix : i ≫ x = v.val ≫ j := by
    unfold x
    rw [← Category.assoc, square, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  have it : i ≫ t = tWch f L p j hj := by
    unfold t
    rw [← Category.assoc, ix, Category.assoc, hj, v.property]
  have recover : i ≫ y.val = v.val ≫ V.ι := by
    have left : GoodReductionJacobian.schemeHomOverComp i it γ = γW f L p j hj := by
      apply Subtype.ext
      change i ≫ s ≫ pullback.fst f p = _
      rw [← Category.assoc, square, Category.assoc] ; rfl
    have right : GoodReductionJacobian.schemeHomOverComp i it b =
        NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) := by
      have iw : i ≫ (a.hom ∣_ D) = w.val ≫ ι := by
        rw [← cancel_mono D.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, il,
          output, Category.assoc]
      apply Subtype.ext
      change i ≫ (a.hom ∣_ D) ≫ τ = w.val ≫ V.ι
      rw [← Category.assoc, iw, Category.assoc, hτι]
    have value : GoodReductionJacobian.schemeHomOverComp i it y =
        NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) := by
      unfold y
      rw [L.mul_natural, L.inv_natural, left, right, compat_hyp, ← L.mul_assoc,
        L.inv_mul_cancel, L.one_mul]
    exact congrArg Subtype.val value
  have along : i ≫ test = (v.val ≫ ι) ≫ graph := by
    apply pullback.hom_ext
    · simp only [test, graph, Category.assoc, pullback.lift_fst, ix, j]
    · unfold test graph
      rw [Category.assoc, pullback.lift_snd, recover, Category.assoc,
        pullback.lift_snd, Category.assoc, hτι]
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : Nonempty (a.domain : Scheme.{u}) := ⟨z⟩
  have : IrreducibleSpace (a.domain : Scheme.{u}) := a.domain.ι.isOpenEmbedding.irreducibleSpace
  let u : ↥(U : Scheme.{u}) := ⟨z, inside⟩
  have : Nonempty (U : Scheme.{u}) := ⟨u⟩
  have : IrreducibleSpace (U : Scheme.{u}) := U.ι.isOpenEmbedding.irreducibleSpace
  have : IsOpenImmersion (i ≫ U.ι) := by rw [il]; unfold l; infer_instance
  have : IsOpenImmersion i := IsOpenImmersion.of_comp i U.ι
  have dense : DenseRange i := i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _
  have sub : Set.range i ⊆ test.base ⁻¹' Set.range graph := by
    rintro _ ⟨r, rfl⟩
    exact ⟨(v.val ≫ ι) r, congrArg (fun h : _ ⟶ pullback p f => h r) along.symm⟩
  obtain ⟨d, eq⟩ := closure_minimal sub
    (graph.isClosedMap.isClosed_range.preimage test.continuous) (dense u)
  have first := congrArg (pullback.fst p f).base eq
  change (graph ≫ pullback.fst p f) d = (test ≫ pullback.fst p f) u at first
  unfold graph test at first
  rw [pullback.lift_fst, pullback.lift_fst] at first
  apply hz
  change x u ∈ D
  rw [← first]
  exact d.property

end GoodReductionJacobian.PartialAction

end

section
universe u

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pair
open NeronModelInfra (SchemeHomOver)

open GoodReductionJacobian.PartialAction
open AbelianVarieties.NOSProofs.PartialActionTransport.GoodReductionJacobian.PartialAction
open OpTransport

namespace GoodReductionJacobian.RelativeGroupLaw

theorem exists_partialAction_compatible_maximal_of_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f) :
    ∃ a : PartialAction k f p, a.Compatible L V ι hι ∧ a.Maximal ∧
      ∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.domain := by
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian (pullback f p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f p)
  have : IsReduced (pullback f p) :=
    isReduced_of_smooth_of_isReduced (pullback.snd f p)
  have : IsIntegral (pullback f p) := isIntegral_of_irreducibleSpace_of_isReduced _
  have : P.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  -- Use the same graph chart that compares compatible models.
  let W := Wch f L p ι hι
  let b := W.ι ≫ pullback.fst (pullback.snd f p) ι
  let c := (wW f L p ι hι).val ≫ ι
  have cb : c ≫ p = b ≫ pullback.snd f p ≫ p := by
    unfold c
    rw [Category.assoc, hι, (wW f L p ι hι).property]
    change W.ι ≫ (pullback.fst _ _ ≫ pullback.fst f p) ≫ f = _
    simp only [b, Category.assoc, pullback.condition]
  let C : (pullback f p).PartialMap P :=
    ⟨b.opensRange, b.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _),
      b.isoOpensRange.inv ≫ c⟩
  let q := pullback.snd f p ≫ p
  have overBase : C.hom ≫ p = C.domain.ι ≫ q := by
    change (b.isoOpensRange.inv ≫ c) ≫ p = b.opensRange.ι ≫ q
    rw [Category.assoc, cb, Scheme.Hom.isoOpensRange_inv_comp_assoc]
  let : (pullback f p).Over (Spec (.of k)) := ⟨q⟩
  let : P.Over (Spec (.of k)) := ⟨p⟩
  have : C.IsOver q p := Scheme.PartialMap.isOver_iff.mpr overBase
  let M := C.toRationalMap.toPartialMap
  have overM : M.IsOver q p := by unfold M; infer_instance
  let a : PartialAction k f p := ⟨M, Scheme.PartialMap.isOver_iff.mp overM⟩
  refine ⟨a, ?_, ?_, ?_⟩
  · intro T t γ v w prod
    let h := pair γ (modelPoint ι hι v)
    let u : T ⟶ GV f p ι := pullback.lift h v.val (by
      unfold h
      rw [pullback.lift_snd, modelPoint_coe])
    have first : u ≫ pullback.fst _ _ = h := pullback.lift_fst _ _ _
    have second : u ≫ pullback.snd _ _ = v.val := pullback.lift_snd _ _ _
    have base : u ≫ tGV f p ι = t := by
      rw [tGV, ← Category.assoc, ← Category.assoc, first]
      change (pair γ _ ≫ pullback.fst f p) ≫ f = t
      rw [pullback.lift_fst, γ.property]
    have product : u ≫ (m₀ f L p ι hι).val = w.val ≫ V.ι := by
      have nat := L.mul_natural _ _ u base (γ₀ f p ι) (vG₀ f p ι hι)
      refine (congrArg Subtype.val nat).trans ((L.mul_val_congr
        (x' := γ) (y' := NeronModelInfra.schemeHomOverComp v
          (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) ?_ ?_).trans
          (congrArg Subtype.val prod.symm))
      · change u ≫ pullback.fst _ _ ≫ pullback.fst f p = γ.val
        rw [← Category.assoc, first]
        exact pullback.lift_fst _ _ _
      · change u ≫ pullback.snd _ _ ≫ V.ι = v.val ≫ V.ι
        rw [← Category.assoc, second]
    let l := IsOpenImmersion.lift W.ι u (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      change (m₀ f L p ι hι).val (u x) ∈ V
      rw [← Scheme.Hom.comp_apply, product, Scheme.Hom.comp_apply]
      exact (w.val x).property)
    have lu : l ≫ W.ι = u := IsOpenImmersion.lift_fac _ _ _
    have lb : l ≫ b = h := by
      unfold b
      rw [← Category.assoc l W.ι, lu, first]
    have lc : l ≫ c = w.val ≫ ι := by
      have lw : l ≫ (wW f L p ι hι).val = w.val := by
        rw [← cancel_mono V.ι, Category.assoc, wW_ι, ← Category.assoc, lu, product]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι) lw)
    have le : C.domain ≤ a.domain := C.le_domain_toRationalMap
    let z := (l ≫ b.isoOpensRange.hom) ≫ (pullback f p).homOfLE le
    have zh : z ≫ a.domain.ι = h := by
      unfold z
      rw [Category.assoc, Scheme.homOfLE_ι, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, lb]
    have d : a.Defined γ (modelPoint ι hι v) := by
      change Set.range h ⊆ _
      rw [← zh]
      rintro _ ⟨x, rfl⟩
      exact (z x).property
    have agree : (pullback f p).homOfLE le ≫ a.hom = C.hom := C.toPartialMap_toRationalMap_restrict
    refine ⟨d, Subtype.ext ?_⟩
    rw [act_coe, a.liftDom_eq _ _ d z zh, modelPoint_coe]
    unfold z
    rw [Category.assoc, agree]
    change (l ≫ b.isoOpensRange.hom) ≫ b.isoOpensRange.inv ≫ c = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, lc]
  · intro U d le eq
    let D : (pullback f p).PartialMap P := ⟨U, a.dense_domain.mono (fun _ h => le h), d⟩
    have res : D.restrict a.domain a.dense_domain le = M := by
      have e : (pullback f p).homOfLE le ≫ D.hom = M.hom := eq
      unfold Scheme.PartialMap.restrict
      rw [e]
    have same : D.toRationalMap = C.toRationalMap := by
      rw [← Scheme.PartialMap.restrict_toRationalMap D a.domain a.dense_domain le, res]
      unfold M
      rw [Scheme.RationalMap.toRationalMap_toPartialMap]
    exact le_antisymm (D.le_domain_toRationalMap.trans (by rw [same]; exact le_rfl)) le
  · intro z hz
    have : AlgebraicGeometry.IsNormal P := ⟨fun _ => inferInstance, hn⟩
    have normal := (AlgebraicGeometry.isNormal_of_smooth (pullback.snd f p)).stalk_normal z
    let A := (pullback f p).presheaf.stalk z
    have : Ring.KrullDimLE 1 A := Order.KrullDimLE.mk (by rw [Nat.cast_one]; exact hz)
    have val : ValuationRing A := by
      apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 2 4).mpr
      exact ⟨normal, fun I ne prime => IsLocalRing.eq_maximalIdeal (prime.isMaximal_of_ne_bot ne)⟩
    have proper : UniversallyClosed p := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at proper
    exact Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk
      q p proper.1 C overBase z val

end GoodReductionJacobian.RelativeGroupLaw

end
