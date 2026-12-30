/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.GeometricallyConnectedIdentityComponent
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.IrreducibleIdentityComponentIndex
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange

/-!
# Partial actions and compatible open models

Define partial actions, extend fixed points over test schemes, and compare compatible model charts.
-/

@[expose] public section

section
noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian

/-- A rational action chart is a partial map over the ground field.
Its representative, including its dense open, is used directly in maximality arguments. -/
structure PartialAction (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k))
    {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) extends Scheme.PartialMap (pullback f p) P where
  /-- The action preserves the structure map. -/
  hom_comp : hom ≫ p = domain.ι ≫ pullback.snd f p ≫ p

namespace PartialAction

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

/-- Pair a group point with a point of the acted-on scheme. -/
abbrev pair {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
    (x : SchemeHomOver t p) : T ⟶ pullback f p :=
  pullback.lift γ.val x.val (γ.property.trans x.property.symm)

/-- The paired points lie in the open domain of the partial action. -/
def Defined (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) : Prop :=
  Set.range (pair γ x) ⊆ (a.domain : Set ↥(pullback f p))

/-- Lift a pair of points to the domain on which the action is defined. -/
def liftDom (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    T ⟶ (a.domain : Scheme.{u}) :=
  IsOpenImmersion.lift a.domain.ι (pair γ x) (by rw [Scheme.Opens.range_ι]; exact hd)

@[simp]
theorem liftDom_ι (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    a.liftDom γ x hd ≫ a.domain.ι = pair γ x :=
  IsOpenImmersion.lift_fac _ _ _

/-- Evaluate by composition of arrows over the base, using the second coordinate
to certify that the lifted test point lies over the original base map. -/
def act (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) : SchemeHomOver t p :=
  NeronModelInfra.schemeHomOverComp
    (⟨a.liftDom γ x hd, by
      rw [← Category.assoc, liftDom_ι, ← Category.assoc, pullback.lift_snd, x.property]⟩ :
      SchemeHomOver t (a.domain.ι ≫ pullback.snd f p ≫ p))
    ⟨a.hom, a.hom_comp⟩

@[simp]
theorem act_coe (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    (a.act γ x hd).val = a.liftDom γ x hd ≫ a.hom :=
  rfl

/-- Pair formation commutes with changing the test scheme. -/
theorem pair_precomp {T T' : Scheme.{u}} {t : T ⟶ Spec (.of k)} {t' : T' ⟶ Spec (.of k)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (γ : SchemeHomOver t f) (x : SchemeHomOver t p) :
    pair (GoodReductionJacobian.schemeHomOverComp ψ hψ γ)
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = ψ ≫ pair γ x := by
  apply pullback.hom_ext
  · simp only [pair, Category.assoc, pullback.lift_fst, GoodReductionJacobian.schemeHomOverComp_coe]
  · simp only [pair, Category.assoc, pullback.lift_snd, GoodReductionJacobian.schemeHomOverComp_coe]

section
variable (a : PartialAction k f p)

theorem defined_comp {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    a.Defined (GoodReductionJacobian.schemeHomOverComp ψ hψ γ)
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  rintro _ ⟨τ, rfl⟩
  rw [pair_precomp, Scheme.Hom.comp_apply]
  exact hd ⟨_, rfl⟩

theorem liftDom_eq {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x)
    (φ : T ⟶ (a.domain : Scheme.{u})) (h : φ ≫ a.domain.ι = pair γ x) : a.liftDom γ x hd = φ := by
  rw [← cancel_mono a.domain.ι, liftDom_ι, h]

theorem act_comp {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x)
    (hd' : a.Defined (GoodReductionJacobian.schemeHomOverComp ψ hψ γ)
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x)) :
    a.act _ _ hd' = GoodReductionJacobian.schemeHomOverComp ψ hψ (a.act γ x hd) :=
  Subtype.ext (by
    have h := a.liftDom_eq _ _ hd' (ψ ≫ a.liftDom γ x hd)
      (by rw [Category.assoc, liftDom_ι, pair_precomp])
    rw [act_coe, GoodReductionJacobian.schemeHomOverComp_coe, act_coe, h, Category.assoc])

end

theorem act_congr (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (.of k)}
    {γ δ : SchemeHomOver t f} {x y : SchemeHomOver t p} (e : γ = δ) (h : x = y)
    (d : a.Defined γ x) (d' : a.Defined δ y) : a.act γ x d = a.act δ y d' := by
  cases e
  cases h
  rfl

/-- The unit fixes every point where its action is defined. -/
def UnitActs (a : PartialAction k f p) (L : RelativeGroupLaw k f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t p)
    (hd : a.Defined (L.one t) x), a.act (L.one t) x hd = x

/-- Two successive defined actions agree with multiplication of their group points. -/
def Assoc (a : PartialAction k f p) (L : RelativeGroupLaw k f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ δ : SchemeHomOver t f)
    (x : SchemeHomOver t p) (hd₁ : a.Defined δ x) (hd₂ : a.Defined γ (a.act δ x hd₁)),
    ∃ hd₃ : a.Defined (L.mul t γ δ) x, a.act γ (a.act δ x hd₁) hd₂ = a.act (L.mul t γ δ) x hd₃

/-- Map a point of an open model into the acted-on scheme. -/
def modelPoint {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (v : SchemeHomOver t (V.ι ≫ f)) : SchemeHomOver t p :=
  NeronModelInfra.schemeHomOverComp v ⟨ι, hι⟩

@[simp]
theorem modelPoint_coe {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (v : SchemeHomOver t (V.ι ≫ f)) :
    (modelPoint ι hι v).val = v.val ≫ ι :=
  rfl

/-- The partial action agrees with multiplication on the chosen open model. -/
def Compatible (a : PartialAction k f p) (L : RelativeGroupLaw k f) (V : G.Opens)
    (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f)
    (v w : SchemeHomOver t (V.ι ≫ f)),
    NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      L.mul t γ (NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) →
    ∃ hd : a.Defined γ (modelPoint ι hι v), a.act γ (modelPoint ι hι v) hd = modelPoint ι hι w

/-- The action morphism does not extend to a strictly larger open domain. -/
def Maximal (a : PartialAction k f p) : Prop :=
  ∀ (U' : (pullback f p).Opens) (h' : (U' : Scheme.{u}) ⟶ P) (hle : a.domain ≤ U'),
    (pullback f p).homOfLE hle ≫ h' = a.hom → U' = a.domain

/-- A subset is preserved wherever the partial action is defined. -/
def Stable (a : PartialAction k f p) (W : Set ↥P) : Prop :=
  ∀ z : ↥(a.domain : Scheme.{u}), pullback.snd f p (a.domain.ι z) ∈ W → a.hom z ∈ W

end PartialAction

end GoodReductionJacobian

end

end

section
namespace AbelianVarieties.NOSProofs.PartialActionTransport

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.NeronModelInfra
open _root_.GoodReductionJacobian

universe u

noncomputable section

namespace GoodReductionJacobian
open _root_.GoodReductionJacobian
namespace PartialAction
open _root_.GoodReductionJacobian.PartialAction
namespace OpTransport

section GroupLawAux

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)

include L in
theorem geometricallyIrreducible [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G] :
    GeometricallyIrreducible f := by
  obtain ⟨_, i, _, openMap, _, _, irr, _, component, _⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k L
  have : IsIso i := by
    refine (isIso_iff_isOpenImmersion_and_surjective i).mpr ⟨openMap, ⟨fun x => ?_⟩⟩
    change x ∈ Set.range i
    rw [component, PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  have : MorphismProperty.RespectsIso (@GeometricallyIrreducible.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible.{u} i f]
  exact irr

end GroupLawAux

section Chart

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f)
  {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  {V : G.Opens} (j : (V : Scheme.{u}) ⟶ P) (hj : j ≫ p = V.ι ≫ f)
  (a : PartialAction k f p)

/-- Pull the group-product coordinates back to the open model. -/
abbrev GV : Scheme.{u} := pullback (pullback.snd f p) j

/-- The structure map of the pulled-back group-product chart. -/
abbrev tGV : GV f p j ⟶ Spec (CommRingCat.of k) :=
  (pullback.fst (pullback.snd f p) j ≫ pullback.fst f p) ≫ f

/-- The group coordinate on the pulled-back chart. -/
def γ₀ : SchemeHomOver (tGV f p j) f :=
  ⟨pullback.fst (pullback.snd f p) j ≫ pullback.fst f p, rfl⟩

/-- The model coordinate as a point of the open model. -/
def v₀ : SchemeHomOver (tGV f p j) (V.ι ≫ f) :=
  ⟨pullback.snd (pullback.snd f p) j, by
    rw [tGV, ← hj, ← Category.assoc, ← pullback.condition, Category.assoc, ← pullback.condition,
      ← Category.assoc]⟩

/-- Regard the chart point as a point of the group. -/
def vG₀ : SchemeHomOver (tGV f p j) f :=
  NeronModelInfra.schemeHomOverComp (v₀ f p j hj) ⟨V.ι, rfl⟩

/-- Product of the two universal points on the chart. -/
def m₀ : SchemeHomOver (tGV f p j) f := L.mul _ (γ₀ f p j) (vG₀ f p j hj)

/-- The open part of the chart where the product lies in the model. -/
abbrev Wch : (GV f p j).Opens := (m₀ f L p j hj).val ⁻¹ᵁ V

/-- The structure map of the open product chart. -/
abbrev tWch : ((Wch f L p j hj : (GV f p j).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of k) :=
  (Wch f L p j hj).ι ≫ tGV f p j

/-- The group coordinate restricted to the open product chart. -/
def γW : SchemeHomOver (tWch f L p j hj) f := schemeHomOverComp (Wch f L p j hj).ι rfl (γ₀ f p j)
/-- The model coordinate restricted to the open product chart. -/
def vW : SchemeHomOver (tWch f L p j hj) (V.ι ≫ f) := schemeHomOverComp (Wch f L p j hj).ι rfl (v₀ f
    p j hj)
/-- The model group point restricted to the open product chart. -/
def vGW : SchemeHomOver (tWch f L p j hj) f := schemeHomOverComp (Wch f L p j hj).ι rfl (vG₀ f p j
    hj)

theorem range_Wι_m₀ : Set.range ((Wch f L p j hj).ι ≫ (m₀ f L p j hj).val) ⊆ Set.range V.ι := by
  have eq := Scheme.Hom.resLE_comp_ι (m₀ f L p j hj).val (U := V) (V := Wch f L p j hj) le_rfl
  rw [← eq]
  rintro _ ⟨w, rfl⟩
  exact ⟨(m₀ f L p j hj).val.resLE V (Wch f L p j hj) le_rfl w, rfl⟩

/-- Restrict the multiplication arrow to the inverse image of the model. -/
def wW : SchemeHomOver (tWch f L p j hj) (V.ι ≫ f) :=
  ⟨(m₀ f L p j hj).val.resLE V (Wch f L p j hj) le_rfl, by
    rw [Scheme.Hom.resLE_comp_ι_assoc, (m₀ f L p j hj).property]⟩

theorem wW_ι : (wW f L p j hj).val ≫ V.ι = (Wch f L p j hj).ι ≫ (m₀ f L p j hj).val :=
  Scheme.Hom.resLE_comp_ι _ _

theorem compat_hyp :
    NeronModelInfra.schemeHomOverComp (wW f L p j hj) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      L.mul _ (γW f L p j hj)
        (NeronModelInfra.schemeHomOverComp (vW f L p j hj) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f))
          := by
  have model : NeronModelInfra.schemeHomOverComp (vW f L p j hj)
      (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) = vGW f L p j hj :=
    Subtype.ext (Category.assoc _ _ _)
  rw [model, γW, vGW, ← L.mul_natural]
  exact Subtype.ext (wW_ι f L p j hj)

/-- A compatible action on another model can be tested on this chart as
soon as both coordinates agree after transport. -/
private theorem chartLiftAlong {Q : Scheme.{u}} {q : Q ⟶ Spec (.of k)}
    (b : PartialAction k f q) (u : (V : Scheme.{u}) ⟶ Q) (hu : u ≫ q = V.ι ≫ f)
    (law : b.Compatible L V u hu) (c : pullback f p ⟶ pullback f q)
    (fst : c ≫ pullback.fst f q = pullback.fst f p)
    (snd : pullback.fst (pullback.snd f p) j ≫ c ≫ pullback.snd f q =
      pullback.snd (pullback.snd f p) j ≫ u) :
    ∃ l : (Wch f L p j hj : Scheme.{u}) ⟶ b.domain,
      l ≫ b.domain.ι = ((Wch f L p j hj).ι ≫ pullback.fst _ _) ≫ c ∧
      l ≫ b.hom = (wW f L p j hj).val ≫ u := by
  obtain ⟨d, action⟩ := law _ _ _ _ (compat_hyp f L p j hj)
  refine ⟨b.liftDom _ _ d, ?_, congrArg Subtype.val action⟩
  apply pullback.hom_ext
  · simp only [liftDom_ι, PartialAction.pair, pullback.lift_fst, Category.assoc, fst, γW, γ₀,
      GoodReductionJacobian.schemeHomOverComp_coe]
  · simp only [liftDom_ι, PartialAction.pair, pullback.lift_snd, modelPoint_coe, vW, v₀,
      GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc, snd]

variable (hc : a.Compatible L V j hj)

include hc in
theorem chartLift :
    ∃ l : (Wch f L p j hj : Scheme.{u}) ⟶ (a.domain : Scheme.{u}),
      l ≫ a.domain.ι = (Wch f L p j hj).ι ≫ pullback.fst _ _ ∧
      l ≫ a.hom = (wW f L p j hj).val ≫ j := by
  simpa only [Category.comp_id] using chartLiftAlong f L p j hj a j hj hc (𝟙 _)
    (Category.id_comp _) (by rw [Category.id_comp, pullback.condition])

/-- The action domain lift of the chart projection. -/
def θd := (chartLift f L p j hj a hc).choose

theorem θd_ι : θd f L p j hj a hc ≫ a.domain.ι = (Wch f L p j hj).ι ≫ pullback.fst _ _ :=
  (chartLift f L p j hj a hc).choose_spec.1

theorem θd_hom : θd f L p j hj a hc ≫ a.hom = (wW f L p j hj).val ≫ j :=
  (chartLift f L p j hj a hc).choose_spec.2

scoped instance [IsOpenImmersion j] : IsOpenImmersion (θd f L p j hj a hc) := by
  have : IsOpenImmersion (θd f L p j hj a hc ≫ a.domain.ι) := by
    rw [θd_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ a.domain.ι

/-- Pair the unit section with the open model inclusion. -/
def σX : (V : Scheme.{u}) ⟶ pullback f p :=
  pullback.lift (L.one (V.ι ≫ f)).val j (by rw [(L.one (V.ι ≫ f)).property, hj])

/-- Lift the unit-section pair to the pulled-back chart. -/
def σ : (V : Scheme.{u}) ⟶ GV f p j :=
  pullback.lift (σX f L p j hj) (𝟙 _) ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)

theorem σ_m₀ : σ f L p j hj ≫ (m₀ f L p j hj).val = V.ι := by
  let z : SchemeHomOver (V.ι ≫ f) f := ⟨V.ι, rfl⟩
  let s := σ f L p j hj
  calc
    _ = (L.mul (s ≫ tGV f p j) (schemeHomOverComp s rfl (γ₀ f p j))
        (schemeHomOverComp s rfl (vG₀ f p j hj))).val :=
      congrArg Subtype.val (L.mul_natural _ _ s rfl (γ₀ f p j) (vG₀ f p j hj))
    _ = (L.mul _ (L.one (V.ι ≫ f)) z).val := by
      apply L.mul_val_congr
      · simp only [GoodReductionJacobian.schemeHomOverComp_coe, γ₀, s, σ, σX,
          pullback.lift_fst_assoc, pullback.lift_fst]
      · simp only [GoodReductionJacobian.schemeHomOverComp_coe, vG₀,
          NeronModelInfra.schemeHomOverComp_coe, v₀, s, σ, z]
        erw [pullback.lift_snd_assoc, Category.id_comp]
    _ = _ := congrArg Subtype.val (L.one_mul _ z)

scoped instance [Nonempty (V : Scheme.{u})] : Nonempty ((Wch f L p j hj : (GV f p j).Opens) :
    Scheme.{u}) := by
  refine Nonempty.map (fun v : (V : Scheme.{u}) => ⟨σ f L p j hj v, ?_⟩) inferInstance
  change (σ f L p j hj ≫ (m₀ f L p j hj).val) v ∈ V
  rw [σ_m₀]
  exact v.property

end Chart

section Generic

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

theorem compatible_restrict (L : RelativeGroupLaw k f) (a : PartialAction k f p)
    {V V' : G.Opens} (hV' : V' ≤ V) (ι₀ : (V : Scheme.{u}) ⟶ P) (hι₀ : ι₀ ≫ p = V.ι ≫ f)
    (hc : a.Compatible L V ι₀ hι₀)
    (hj : (G.homOfLE hV' ≫ ι₀) ≫ p = V'.ι ≫ f) :
    a.Compatible L V' (G.homOfLE hV' ≫ ι₀) hj := by
  let i : SchemeHomOver (V'.ι ≫ f) (V.ι ≫ f) :=
    ⟨G.homOfLE hV', by rw [Scheme.homOfLE_ι_assoc]⟩
  intro T t γ v w product
  let extend := fun z : SchemeHomOver t (V'.ι ≫ f) => NeronModelInfra.schemeHomOverComp z i
  have rule := hc t γ (extend v) (extend w) (by
    have overBase : NeronModelInfra.schemeHomOverComp i (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
        ⟨V'.ι, rfl⟩ := Subtype.ext (G.homOfLE_ι hV')
    unfold extend
    rw [schemeHomOverComp_assoc, schemeHomOverComp_assoc, overBase]
    exact product)
  have image (z : SchemeHomOver t (V'.ι ≫ f)) :
      modelPoint ι₀ hι₀ (extend z) = modelPoint (G.homOfLE hV' ≫ ι₀) hj z :=
    schemeHomOverComp_assoc z i (⟨ι₀, hι₀⟩ : SchemeHomOver (V.ι ≫ f) p)
  simpa only [image] using rule

theorem eq_of_comp_eq_of_isIso_restrict {T P'' : Scheme.{u}} (β : P'' ⟶ P) (W : P.Opens) [IsIso (β
    ∣_ W)]
    (m₁ m₂ : T ⟶ P'') (h : m₁ ≫ β = m₂ ≫ β) (hW : Set.range (m₁ ≫ β) ⊆ (W : Set P)) : m₁ = m₂ := by
  -- Both arrows are recovered from the same lift of their common composite.
  let c := IsOpenImmersion.lift W.ι (m₁ ≫ β) (by rw [Scheme.Opens.range_ι]; exact hW)
  have hc : c ≫ W.ι = m₁ ≫ β := IsOpenImmersion.lift_fac _ _ _
  have recover (g : T ⟶ P'') (e : g ≫ β = m₁ ≫ β) :
      g = (c ≫ inv (β ∣_ W)) ≫ (β ⁻¹ᵁ W).ι := by
    have mem : Set.range g ⊆ Set.range (β ⁻¹ᵁ W).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      change (g ≫ β) x ∈ W
      rw [e]
      exact hW ⟨x, rfl⟩
    let b := IsOpenImmersion.lift (β ⁻¹ᵁ W).ι g mem
    have fac : b ≫ (β ⁻¹ᵁ W).ι = g := IsOpenImmersion.lift_fac _ _ _
    have eq : b ≫ (β ∣_ W) = c := by
      rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% fac, e, hc]
    rw [← eq, Category.assoc b, IsIso.hom_inv_id, Category.comp_id, fac]
  exact (recover m₁ rfl).trans (recover m₂ h.symm).symm

end Generic

end OpTransport
end PartialAction
end GoodReductionJacobian

end

open _root_.GoodReductionJacobian.PartialAction
open GoodReductionJacobian.PartialAction.OpTransport in
theorem _root_.GoodReductionJacobian.PartialAction.compare_model_actions
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι₀ : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι₀]
    (hι₀ : ι₀ ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι₀ hι₀)
    (w : P) (ζ : ↥(pullback f p))
    (hζcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w})
    {P'' : Scheme.{u}} (p'' : P'' ⟶ Spec (CommRingCat.of k)) [IsIntegral P''] [IsSeparated p'']
    [LocallyOfFiniteType p'']
    (β : P'' ⟶ P) (hβ : β ≫ p = p'') (W : P.Opens) [IsIso (β ∣_ W)]
    (U' : (pullback f p).Opens) (hU' : U' ≤ a.domain) (hζU' : ζ ∈ U')
    (α' : (U' : Scheme.{u}) ⟶ P'') (hα' : α' ≫ β = (pullback f p).homOfLE hU' ≫ a.hom)
    {P' : Scheme.{u}} [IsLocallyNoetherian P'] [IsIntegral P'] (ν : P' ⟶ P'')
    (V' : G.Opens) [Nonempty (V' : Scheme.{u})] (hV' : V' ≤ V)
    (hV'W : Set.range (G.homOfLE hV' ≫ ι₀).base ⊆ (W : Set P))
    (ι' : (V' : Scheme.{u}) ⟶ P') [IsOpenImmersion ι'] (hι'ι₀ : ι' ≫ ν ≫ β = G.homOfLE hV' ≫ ι₀)
    (hι' : ι' ≫ (ν ≫ β) ≫ p = V'.ι ≫ f)
    (a' : PartialAction k f ((ν ≫ β) ≫ p)) (hc' : a'.Compatible L V' ι' hι')
    (w' : P') (hπw' : (ν ≫ β).base w' = w)
    (ζ' : ↥(pullback f ((ν ≫ β) ≫ p))) (hζ' : ζ' ∈ a'.domain)
    (hζ'cl : closure ({ζ'} : Set ↥(pullback f ((ν ≫ β) ≫ p))) =
      (pullback.snd f ((ν ≫ β) ≫ p)).base ⁻¹' closure {w'}) :
    ν.base (a'.hom.base ⟨ζ', hζ'⟩) = α'.base ⟨ζ, hζU'⟩ := by
  let PiM := pullback.map f ((ν ≫ β) ≫ p) f p (𝟙 _) (ν ≫ β) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  have hPi₁ : PiM ≫ pullback.fst f p = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hPi₂ : PiM ≫ pullback.snd f p = pullback.snd _ _ ≫ (ν ≫ β) :=
    pullback.lift_snd _ _ _
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : IrreducibleSpace ↥(pullback f p) := inferInstance
  have : IrreducibleSpace ↥(pullback f ((ν ≫ β) ≫ p)) := inferInstance
  have hPiζ : PiM ζ' = ζ := by
    have square : (pullbackLeftPullbackSndIso f p (ν ≫ β)).hom ≫ PiM =
        pullback.fst _ _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hPi₁, pullbackLeftPullbackSndIso_hom_fst]
      · rw [Category.assoc, hPi₂, ← Category.assoc, pullbackLeftPullbackSndIso_hom_snd,
          pullback.condition]
    apply (inseparable_iff_closure_eq.mpr _).eq
    rw [hζcl]
    apply le_antisymm
    · refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
        (isClosed_closure.preimage (pullback.snd f p).continuous)
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hPi₂, Scheme.Hom.comp_apply, ← hπw']
      have hx := subset_closure (Set.mem_singleton ζ')
      rw [hζ'cl] at hx
      exact ((specializes_iff_mem_closure.mpr
        (show pullback.snd f ((ν ≫ β) ≫ p) ζ' ∈ closure {w'} from hx)).map
          (ν ≫ β).continuous).mem_closure
    · rw [(pullback.snd f p).isOpenMap.preimage_closure_eq_closure_preimage
        (pullback.snd f p).continuous]
      apply closure_minimal _ isClosed_closure
      intro x hx
      obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := pullback.snd f p) (g := ν ≫ β) x w'
        ((show pullback.snd f p x = w from hx).trans hπw'.symm)
      have mem : (pullbackLeftPullbackSndIso f p (ν ≫ β)).hom z ∈ closure ({ζ'} : Set _) := by
        rw [hζ'cl, Set.mem_preimage, ← Scheme.Hom.comp_apply,
          pullbackLeftPullbackSndIso_hom_snd, hz']
        exact subset_closure rfl
      have image := ((specializes_iff_mem_closure.mpr mem).map PiM.continuous).mem_closure
      rwa [← Scheme.Hom.comp_apply, square, hz] at image
  let D' : (pullback f ((ν ≫ β) ≫ p)).Opens := a'.domain ⊓ PiM ⁻¹ᵁ U'
  have hζ'D : ζ' ∈ D' := ⟨hζ', by change PiM ζ' ∈ (U' : Set _); rw [hPiζ]; exact hζU'⟩
  have : Nonempty (D' : Scheme.{u}) := ⟨⟨ζ', hζ'D⟩⟩
  have : IrreducibleSpace (D' : Scheme.{u}) := D'.ι.isOpenEmbedding.irreducibleSpace
  let e₁ := (pullback f ((ν ≫ β) ≫ p)).homOfLE (show D' ≤ a'.domain from inf_le_left)
  have he₁ : e₁ ≫ a'.domain.ι = D'.ι := Scheme.homOfLE_ι _ _
  let lam := PiM.resLE U' D' inf_le_right
  have hlam : lam ≫ U'.ι = D'.ι ≫ PiM := Scheme.Hom.resLE_comp_ι _ _
  let φ₁ : (D' : Scheme.{u}) ⟶ P'' := e₁ ≫ a'.hom ≫ ν
  let φ₂ : (D' : Scheme.{u}) ⟶ P'' := lam ≫ α'
  have base : φ₁ ≫ p'' = φ₂ ≫ p'' := by
    have overBase : a'.hom ≫ ν ≫ β ≫ p = a'.domain.ι ≫ pullback.snd _ _ ≫ (ν ≫ β) ≫ p := by
      rw [← Category.assoc ν β p, a'.hom_comp]
    unfold φ₁ φ₂
    rw [← hβ, Category.assoc e₁, Category.assoc a'.hom, overBase, ← Category.assoc e₁, he₁,
      Category.assoc lam, ← Category.assoc α', hα', Category.assoc _ a.hom, a.hom_comp,
      ← Category.assoc _ a.domain.ι, Scheme.homOfLE_ι, ← Category.assoc lam, hlam,
      Category.assoc D'.ι PiM, ← Category.assoc PiM, hPi₂, Category.assoc (pullback.snd _ _)]
  have hjV : (G.homOfLE hV' ≫ ι₀) ≫ p = V'.ι ≫ f := by
    rw [Category.assoc, hι₀, Scheme.homOfLE_ι_assoc]
  obtain ⟨θ₂, hθ₂ι, hθ₂hom⟩ := chartLiftAlong f L ((ν ≫ β) ≫ p) ι' hι'
    a (G.homOfLE hV' ≫ ι₀) hjV (compatible_restrict L a hV' ι₀ hι₀ hc hjV) PiM hPi₁
    (by rw [hPi₂, pullback.condition_assoc, hι'ι₀])
  obtain ⟨θ', hθ'ι, hθ'hom⟩ := chartLift f L ((ν ≫ β) ≫ p) ι' hι' a' hc'
  let Wc := Wch f L ((ν ≫ β) ≫ p) ι' hι'
  let chart := Wc.ι ≫ pullback.fst (pullback.snd f ((ν ≫ β) ≫ p)) ι'
  let θD := pullback.fst D'.ι chart
  let r := pullback.snd D'.ι chart
  have hθD : θD ≫ D'.ι = r ≫ Wc.ι ≫ pullback.fst _ _ := pullback.condition
  have : IsOpenImmersion chart := by unfold chart; infer_instance
  have : Nonempty ↥(pullback D'.ι chart) := by
    obtain ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter
      D'.ι.isOpenEmbedding.isOpen_range chart.isOpenEmbedding.isOpen_range
      (Set.range_nonempty _) (Set.range_nonempty _)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := D'.ι) (g := chart) x y (hx.trans hy.symm)
    exact ⟨z⟩
  have : IsOpenImmersion θD := by unfold θD; infer_instance
  have : IsDominant θD := ⟨θD.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have hE₁ : θD ≫ e₁ = r ≫ θ' := by
    rw [← cancel_mono a'.domain.ι]
    simp only [Category.assoc]
    rw [he₁, hθD, hθ'ι]
  have hE₂ : θD ≫ lam ≫ (pullback f p).homOfLE hU' = r ≫ θ₂ := by
    rw [← cancel_mono a.domain.ι]
    simp only [Category.assoc]
    rw [Scheme.homOfLE_ι, hlam, ← Category.assoc θD D'.ι PiM, hθD, hθ₂ι]
    simp only [Category.assoc]
    rfl
  have l1 : (θD ≫ φ₁) ≫ β = r ≫ (wW f L ((ν ≫ β) ≫ p) ι' hι').val ≫ G.homOfLE hV' ≫ ι₀ := by
    simp only [φ₁, Category.assoc]
    rw [← Category.assoc θD e₁, hE₁, Category.assoc r θ', ← Category.assoc θ' a'.hom, hθ'hom,
      Category.assoc (wW f L ((ν ≫ β) ≫ p) ι' hι').val ι', hι'ι₀]
  have l2 : (θD ≫ φ₂) ≫ β = r ≫ (wW f L ((ν ≫ β) ≫ p) ι' hι').val ≫ G.homOfLE hV' ≫ ι₀ := by
    simp only [φ₂, Category.assoc]
    rw [hα', ← Category.assoc lam ((pullback f p).homOfLE hU') a.hom, ← Category.assoc θD (lam ≫ _)
      a.hom, hE₂,
      Category.assoc r θ₂ a.hom, hθ₂hom]
  have : IsReduced (pullback f ((ν ≫ β) ≫ p)) :=
    AlgebraicGeometry.isReduced_of_smooth_of_isReduced (pullback.snd _ _)
  have equal : φ₁ = φ₂ := by
    apply ext_of_isDominant_of_isSeparated p'' base θD
    refine eq_of_comp_eq_of_isIso_restrict β W _ _ (l1.trans l2.symm) ?_
    rw [l1]
    rintro _ ⟨x, rfl⟩
    exact hV'W ⟨(wW f L ((ν ≫ β) ≫ p) ι' hι').val (r x), rfl⟩
  let z : (D' : Scheme.{u}) := ⟨ζ', hζ'D⟩
  have point : lam z = ⟨ζ, hζU'⟩ := Subtype.ext
    ((congrArg (fun g : (D' : Scheme.{u}) ⟶ pullback f p => g z) hlam).trans hPiζ)
  have integral : e₁ z = ⟨ζ', hζ'⟩ := Subtype.ext (Scheme.homOfLE_apply _ z)
  change ν (a'.hom ⟨ζ', hζ'⟩) = α' ⟨ζ, hζU'⟩
  rw [← integral, ← point]
  exact congrArg (fun g : (D' : Scheme.{u}) ⟶ P'' => g z) equal

end AbelianVarieties.NOSProofs.PartialActionTransport
end

namespace GoodReductionJacobian.PartialAction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

/-- Every point over the closure of Z specializes from ζ inside the action domain. -/
theorem closure_image_preimage_closure_eq_closure_singleton
    {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} (a : PartialAction k f p)
    (Z : Set ↥P) (ζ : ↥(pullback f p)) (hζ : ζ ∈ a.domain)
    (hζcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure Z) :
    closure (a.hom.base '' ((a.domain.ι ≫ pullback.snd f p).base ⁻¹' closure Z)) =
      closure ({a.hom.base ⟨ζ, hζ⟩} : Set ↥P) := by
  have overBase (x : ↥(a.domain : Scheme.{u})) :
      (a.domain.ι ≫ pullback.snd f p) x ∈ closure Z ↔ (⟨ζ, hζ⟩ : ↥(a.domain : Scheme.{u})) ⤳ x := by
    erw [← a.domain.ι.isOpenEmbedding.isInducing.specializes_iff, specializes_iff_mem_closure]
    change _ ↔ a.domain.ι x ∈ closure ({ζ} : Set ↥(pullback f p))
    rw [hζcl] ; rfl
  apply le_antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, hx, rfl⟩
    exact (((overBase x).mp hx).map a.hom.continuous).mem_closure
  · exact closure_mono (Set.singleton_subset_iff.mpr
      ⟨⟨ζ, hζ⟩, (overBase _).mpr (specializes_refl _), rfl⟩)

end GoodReductionJacobian.PartialAction


namespace GoodReductionJacobian.PartialAction

open CategoryTheory AlgebraicGeometry NeronModelInfra Topology
open AbelianVarieties.NOSProofs.PartialActionTransport
open GoodReductionJacobian.PartialAction.OpTransport (geometricallyIrreducible)

universe u

/-- A rational fixed point extends along the entire orbit of a connected group. -/
theorem exists_defined_act_eq_of_forall_act_eq
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p]
    (a : PartialAction k f p) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (hfix : ∀ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hd : a.Defined γ P₀),
      a.act γ P₀ hd = P₀)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f) :
    ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
      a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
        GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀ := by
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : IrreducibleSpace G := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  have : IsReduced G := AlgebraicGeometry.isReduced_of_smooth_of_isAffine f
  let b := 𝟙 (Spec (.of k))
  let q := IsLocalRing.closedPoint k
  let e : SchemeHomOver f f := ⟨𝟙 G, Category.id_comp _⟩
  let z := GoodReductionJacobian.schemeHomOverComp f (Category.comp_id _) P₀
  let U := pair e z ⁻¹ᵁ a.domain
  -- Test any locally closed obstruction on a rational point.
  have sample (V : Set G) (hV : IsLocallyClosed V) (hn : V.Nonempty) :
      ∃ x : SchemeHomOver b f, x.val q ∈ V := by
    obtain ⟨g, hg, hc⟩ := nonempty_inter_closedPoints hn hV
    refine ⟨⟨pointOfClosedPoint f g hc, pointOfClosedPoint_comp f g hc⟩, ?_⟩
    change pointOfClosedPoint f g hc q ∈ V
    erw [pointOfClosedPoint_apply]
    exact hg
  have graph {Y : Scheme.{u}} {r : Y ⟶ Spec (.of k)} (x : SchemeHomOver r f) :
      x.val ≫ pair e z =
        pair x (GoodReductionJacobian.schemeHomOverComp r (Category.comp_id _) P₀) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      exact Category.comp_id _
    · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      change x.val ≫ f ≫ P₀.val = r ≫ P₀.val
      rw [← Category.assoc, x.property]
  have rational (x : SchemeHomOver b f) : x.val q ∈ U ↔ a.Defined x P₀ := by
    change (x.val ≫ pair e z) q ∈ a.domain ↔ _
    have hz : GoodReductionJacobian.schemeHomOverComp b (Category.comp_id _) P₀ = P₀ :=
      Subtype.ext (Category.id_comp _)
    rw [graph x, hz, Defined, Set.range_subset_iff]
    exact ⟨fun h y => (Subsingleton.elim q y) ▸ h, fun h => h q⟩
  -- Factor g as (g / x) x with both factors in the open orbit domain.
  have all (g : SchemeHomOver b f) : g.val q ∈ U := by
    let c := GoodReductionJacobian.schemeHomOverComp f (Category.comp_id _) g
    let D := L.mul f c (L.inv f e)
    have eval (x : SchemeHomOver b f) :
        D.val (x.val q) = (L.mul b g (L.inv b x)).val q := by
      have hc : GoodReductionJacobian.schemeHomOverComp x.val x.property c = g := by
        apply Subtype.ext
        change x.val ≫ f ≫ g.val = g.val
        rw [← Category.assoc, x.property]; exact Category.id_comp _
      have hx : GoodReductionJacobian.schemeHomOverComp x.val x.property e = x :=
        Subtype.ext (Category.comp_id _)
      change (GoodReductionJacobian.schemeHomOverComp x.val x.property D).val q = _
      rw [show D = L.mul f c (L.inv f e) from rfl, L.mul_natural, L.inv_natural, hc, hx]
    have unit := (rational (L.one b)).mpr he
    let W := D.val ⁻¹ᵁ U
    have hw : g.val q ∈ W := by
      change D.val (g.val q) ∈ U
      rw [eval, L.mul_inv_cancel]
      exact unit
    obtain ⟨x, hx, hy⟩ := sample (↑U ∩ ↑W) (U.isOpen.inter W.isOpen).isLocallyClosed
      (nonempty_preirreducible_inter U.isOpen W.isOpen ⟨_, unit⟩ ⟨_, hw⟩)
    change D.val (x.val q) ∈ U at hy
    rw [eval] at hy
    have dx := (rational x).mp hx
    obtain ⟨d, -⟩ := ha b (L.mul b g (L.inv b x)) x P₀ dx
      (by rw [hfix x dx]; exact (rational _).mp hy)
    rw [L.mul_assoc, L.inv_mul_cancel, L.mul_one] at d
    exact (rational g).mpr d
  have de : a.Defined e z := by
    rintro _ ⟨g, rfl⟩
    change g ∈ U
    by_contra h
    obtain ⟨x, hx⟩ := sample (↑U)ᶜ U.isOpen.isClosed_compl.isLocallyClosed ⟨g, h⟩
    exact hx (all x)
  let orbit := a.act e z de
  have restrictOrbit {Y : Scheme.{u}} {r : Y ⟶ Spec (.of k)} (x : SchemeHomOver r f)
      (y : SchemeHomOver r p) (hy : y =
        GoodReductionJacobian.schemeHomOverComp r (Category.comp_id _) P₀) :
      ∃ d : a.Defined x y, (a.act x y d).val = x.val ≫ orbit.val := by
    have h : pair x y = x.val ≫ pair e z := by rw [graph, hy]
    have d : a.Defined x y := by
      rw [Defined, h]
      rintro _ ⟨w, rfl⟩
      exact de ⟨x.val w, rfl⟩
    have hι : a.liftDom x y d = x.val ≫ a.liftDom e z de := by
      rw [← cancel_mono a.domain.ι, Category.assoc, liftDom_ι, liftDom_ι, h]
    exact ⟨d, by rw [act_coe, hι, Category.assoc]; rfl⟩
  have constant : orbit.val = z.val := by
    have : LocallyOfFiniteType (orbit.val ≫ p) := by rw [orbit.property]; infer_instance
    refine ext_of_apply_eq p Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
      (orbit.property.trans z.property.symm)
    intro g _ hc
    let x : SchemeHomOver b f := ⟨pointOfClosedPoint f g hc, pointOfClosedPoint_comp f g hc⟩
    obtain ⟨d, h⟩ := restrictOrbit x P₀ (Subtype.ext (Category.id_comp _).symm)
    have eq : x.val ≫ orbit.val = x.val ≫ z.val := by
      rw [← h, hfix x d]
      change P₀.val = x.val ≫ f ≫ P₀.val
      rw [← Category.assoc, x.property]; exact (Category.id_comp _).symm
    have hx : x.val q = g := pointOfClosedPoint_apply f g hc q
    rw [← hx]
    exact congrArg (fun m : Spec (.of k) ⟶ P => m.base q) eq
  obtain ⟨d, h⟩ := restrictOrbit γ _ rfl
  refine ⟨d, Subtype.ext ?_⟩
  rw [h, constant]
  change γ.val ≫ f ≫ P₀.val = t ≫ P₀.val
  rw [← Category.assoc, γ.property]

end GoodReductionJacobian.PartialAction
