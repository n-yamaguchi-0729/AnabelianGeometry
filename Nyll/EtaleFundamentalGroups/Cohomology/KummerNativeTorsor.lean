/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.TorsorCharacter
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.EtaleFundamentalGroups.Cohomology.H1CharacterPullback

/-! # Finite H¹ from a simply transitive scaling action on an actual cover -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
variable (basePoint : Spec (.of Ω) ⟶ X) (W : FiniteEtale X)
variable {A : Type u} [CommGroup A]
variable (sc : A → (W ⟶ W)) (hOne : sc 1 = 𝟙 W)
variable (hMul : ∀ a b : A, sc (a * b) = sc b ≫ sc a)

/-- The action of the given finite-cover morphisms on the original geometric fibre. -/
@[instance_reducible]
def finiteEtaleFiberDeckAction : MulAction A ((FiniteEtale.fiber basePoint).obj W) where
  smul a z := (FiniteEtale.fiber basePoint).map (sc a) z
  one_smul z := by
    change (FiniteEtale.fiber basePoint).map (sc 1) z = _
    exact (ConcreteCategory.congr_hom
      ((congrArg (FiniteEtale.fiber basePoint).map hOne).trans
        ((FiniteEtale.fiber basePoint).map_id W)) z).trans (FintypeCat.id_apply _ z)
  mul_smul a b z := by
    change (FiniteEtale.fiber basePoint).map (sc (a * b)) z =
      (FiniteEtale.fiber basePoint).map (sc a) ((FiniteEtale.fiber basePoint).map (sc b) z)
    simp only [hMul a b, Functor.map_comp, ConcreteCategory.comp_apply]

include hOne hMul in
/-- The original root translations determine a finite H¹ class, whose character
acts by the original deck morphisms on every point of the geometric fibre. -/
theorem exists_finiteH1_of_finiteEtaleDeckAction [ConnectedSpace X] [Finite A]
    (hpoint : Nonempty ((FiniteEtale.fiber basePoint).obj W))
    (hTrans : ∀ x y : (FiniteEtale.fiber basePoint).obj W,
      ∃! a : A, (FiniteEtale.fiber basePoint).map (sc a) x = y) :
    let B := AddCommGrpCat.of (Additive A)
    ∃ c : Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      ∀ g : Aut (FiniteEtale.fiber basePoint), ∀ t : (FiniteEtale.fiber basePoint).obj W,
        g.asIso.hom.app W t = (FiniteEtale.fiber basePoint).map
          (sc ((finiteH1CharacterEquiv B basePoint c).toMul g)) t := by
  intro B
  let act := finiteEtaleFiberDeckAction basePoint W sc hOne hMul
  change ∃ c : Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1, _
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice (fun x : (FiniteEtale.fiber basePoint).obj W =>
    Classical.axiomOfChoice (fun y : (FiniteEtale.fiber basePoint).obj W => (hTrans y x).exists))
  let : Torsor A ((FiniteEtale.fiber basePoint).obj W) :=
    { toMulAction := act
      sdiv := d
      nonempty := hpoint
      sdiv_smul' := hd
      smul_sdiv' := fun a x =>
        (hTrans x (act.smul a x)).unique (hd (act.smul a x) x) rfl }
  have : SMulCommClass (Aut (FiniteEtale.fiber basePoint)) A
      ((FiniteEtale.fiber basePoint).obj W) := by
    constructor
    intro g a x
    change g.asIso.hom.app W ((FiniteEtale.fiber basePoint).map (sc a) x) =
      (FiniteEtale.fiber basePoint).map (sc a) (g.asIso.hom.app W x)
    exact ConcreteCategory.congr_hom (g.asIso.hom.naturality (sc a)) x
  let : TopologicalSpace A := ⊥
  let t₀ := Classical.choice hpoint
  let χ := torsorCharacter (G := Aut (FiniteEtale.fiber basePoint)) t₀
  obtain ⟨c, hc⟩ := h1Character_surjective B basePoint χ
  refine ⟨c, ?_⟩
  intro g t
  have ht := torsorCharacter_eq (G := Aut (FiniteEtale.fiber basePoint)) t₀ t
  have hVal : (h1Character B basePoint c) g = ((g • t) /ₛ t : A) :=
    (DFunLike.congr_fun hc g).trans (DFunLike.congr_fun ht g)
  change g • t = act.smul ((h1Character B basePoint c) g) t
  exact (sdiv_smul (g • t) t).symm.trans (congrArg (fun a : A ↦ act.smul a t) hVal.symm)

/-- A finite class expressed as deck displacement at one geometric point has the
same deck displacement at any isomorphic fibre functor. -/
theorem finiteEtaleDeckDisplacement_basePoint [ConnectedSpace X] [Finite A]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (η : Spec (.of Ω') ⟶ X)
    (τ : FiniteEtale.fiber basePoint ≅ FiniteEtale.fiber η) :
    let B := AddCommGrpCat.of (Additive A)
    ∀ c : Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      (∀ (g : Aut (FiniteEtale.fiber basePoint)) (t : (FiniteEtale.fiber basePoint).obj W),
        g.asIso.hom.app W t = (FiniteEtale.fiber basePoint).map
          (sc ((finiteH1CharacterEquiv B basePoint c).toMul g)) t) →
      ∀ (g : Aut (FiniteEtale.fiber η)) (t : (FiniteEtale.fiber η).obj W),
        g.asIso.hom.app W t = (FiniteEtale.fiber η).map
          (sc ((finiteH1CharacterEquiv B η c).toMul g)) t := by
  intro B c hc g t
  let : TopologicalSpace (Multiplicative B) := ⊥
  obtain ⟨g₀, rfl⟩ := (τ.conjAut).surjective g
  obtain ⟨t₀, rfl⟩ := (ConcreteCategory.bijective_of_isIso (τ.app W).hom).surjective t
  have hcoef : (finiteH1CharacterEquiv B η c).toMul (τ.conjAut g₀) =
      (finiteH1CharacterEquiv B basePoint c).toMul g₀ := by
    rw [finiteH1CharacterEquiv_apply, finiteH1CharacterEquiv_apply]
    exact DFunLike.congr_fun (h1Character_basePoint B basePoint η τ c) g₀
  have hAut : (τ.conjAut g₀).asIso.hom.app W ((τ.app W).hom t₀) =
      (τ.app W).hom (g₀.asIso.hom.app W t₀) := by
    change (τ.app W).hom (g₀.asIso.hom.app W ((τ.app W).inv ((τ.app W).hom t₀))) = _
    rw [FintypeCat.hom_inv_id_apply]
  let ζ := (finiteH1CharacterEquiv B basePoint c).toMul g₀
  calc
    _ = (τ.app W).hom (g₀.asIso.hom.app W t₀) := hAut
    _ = (τ.app W).hom ((FiniteEtale.fiber basePoint).map (sc ζ) t₀) :=
      congrArg (fun z ↦ (τ.app W).hom z) (hc g₀ t₀)
    _ = (FiniteEtale.fiber η).map (sc ζ) ((τ.app W).hom t₀) :=
      ConcreteCategory.congr_hom (τ.hom.naturality (sc ζ)) t₀
    _ = _ := congrArg (fun a ↦ (FiniteEtale.fiber η).map (sc a) ((τ.app W).hom t₀)) hcoef.symm

/-- Pulling back the actual common cover also pulls back its H¹ displacement class. -/
theorem finiteEtaleDeckDisplacement_pullback [ConnectedSpace X] [Finite A]
    {Y : Scheme.{u}} [ConnectedSpace Y] (f : Y ⟶ X) (x : Spec (.of Ω) ⟶ Y) :
    let B := AddCommGrpCat.of (Additive A)
    ∀ c : Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      (∀ (g : Aut (FiniteEtale.fiber (x ≫ f))) (t : (FiniteEtale.fiber (x ≫ f)).obj W),
        g.asIso.hom.app W t = (FiniteEtale.fiber (x ≫ f)).map
          (sc ((finiteH1CharacterEquiv B (x ≫ f) c).toMul g)) t) →
      let fW := (FiniteEtale.pullback f).obj W
      let cY := constantCohomologyPullback f B 1 c
      ∀ (g : Aut (FiniteEtale.fiber x)) (t : (FiniteEtale.fiber x).obj fW),
        g.asIso.hom.app fW t = (FiniteEtale.fiber x).map
          ((FiniteEtale.pullback f).map (sc ((finiteH1CharacterEquiv B x cY).toMul g))) t := by
  intro B c hc fW cY g t
  let : TopologicalSpace (Multiplicative B) := ⊥
  let e := (FiniteEtale.pullbackFiberIso f x).app W
  let g₀ := FiniteEtale.fundamentalGroupHom f x g
  have hcoef : (finiteH1CharacterEquiv B (x ≫ f) c).toMul g₀ =
      (finiteH1CharacterEquiv B x cY).toMul g := by
    rw [finiteH1CharacterEquiv_apply, finiteH1CharacterEquiv_apply]
    exact DFunLike.congr_fun (h1Character_schemePullback f B x c) g
  let ζ := (finiteH1CharacterEquiv B (x ≫ f) c).toMul g₀
  have hn := ConcreteCategory.congr_hom
    ((FiniteEtale.pullbackFiberIso f x).hom.naturality (sc ζ)) t
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  calc
    e.hom (g.asIso.hom.app fW t) = g₀.asIso.hom.app W (e.hom t) :=
      FiniteEtale.pullbackFiberIso_hom_fundamentalGroupHom_apply f x g W t
    _ = (FiniteEtale.fiber (x ≫ f)).map (sc ζ) (e.hom t) := hc g₀ (e.hom t)
    _ = e.hom ((FiniteEtale.fiber x).map ((FiniteEtale.pullback f).map (sc ζ)) t) := hn.symm
    _ = _ := congrArg (fun a ↦ e.hom ((FiniteEtale.fiber x).map
      ((FiniteEtale.pullback f).map (sc a)) t)) hcoef

/-- Changing the deck labels by an actual equivalence changes the coefficient group
of the class by the same map, retaining the original geometric action. -/
theorem finiteEtaleDeckDisplacement_mapCoefficients [ConnectedSpace X] [Finite A]
    {D : Type u} [CommGroup D] [Finite D] (e : A ≃* D) :
    let B := AddCommGrpCat.of (Additive A)
    let C := AddCommGrpCat.of (Additive D)
    let e' : B ⟶ C := AddCommGrpCat.ofHom e.toMonoidHom.toAdditive
    ∀ c : Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      (∀ (g : Aut (FiniteEtale.fiber basePoint)) (t : (FiniteEtale.fiber basePoint).obj W),
        g.asIso.hom.app W t = (FiniteEtale.fiber basePoint).map
          (sc ((finiteH1CharacterEquiv B basePoint c).toMul g)) t) →
      let c' := Sheaf.H.map.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map e') 1 c
      ∀ (g : Aut (FiniteEtale.fiber basePoint)) (t : (FiniteEtale.fiber basePoint).obj W),
        g.asIso.hom.app W t = (FiniteEtale.fiber basePoint).map
          (sc (e.symm ((finiteH1CharacterEquiv C basePoint c').toMul g))) t := by
  intro B C e' c hc c' g t
  let a : A := (finiteH1CharacterEquiv B basePoint c).toMul g
  let d : D := (finiteH1CharacterEquiv C basePoint c').toMul g
  have he : e a = d :=
    DFunLike.congr_fun (finiteH1CharacterEquiv_naturality B basePoint e' c) g
  have hs : a = e.symm d := (e.symm_apply_apply a).symm.trans (congrArg e.symm he)
  exact (hc g t).trans (congrArg (fun z : A ↦ (FiniteEtale.fiber basePoint).map (sc z) t) hs)

include hOne hMul in
/-- A simply transitive action checked on one actual pulled-back geometric
fibre gives a class on the original relative scheme. -/
theorem exists_relativeDeckClass_of_actualFibre [ConnectedSpace X] [Finite A]
    {Y : Scheme.{u}} (f : Y ⟶ X) (x : Spec (.of Ω) ⟶ Y)
    (hpoint : Nonempty ((FiniteEtale.fiber x).obj ((FiniteEtale.pullback f).obj W)))
    (hTrans : ∀ t v : (FiniteEtale.fiber x).obj ((FiniteEtale.pullback f).obj W),
      ∃! a : A, (FiniteEtale.fiber x).map ((FiniteEtale.pullback f).map (sc a)) t = v) :
    let B := AddCommGrpCat.of (Additive A)
    ∃ c : Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      ∀ (g : Aut (FiniteEtale.fiber (x ≫ f))) (t : (FiniteEtale.fiber (x ≫ f)).obj W),
        g.asIso.hom.app W t = (FiniteEtale.fiber (x ≫ f)).map
          (sc ((finiteH1CharacterEquiv B (x ≫ f) c).toMul g)) t := by
  intro B
  let E := (FiniteEtale.pullbackFiberIso f x).app W
  have hE := ConcreteCategory.bijective_of_isIso E.hom
  have h₁ : Nonempty ((FiniteEtale.fiber (x ≫ f)).obj W) :=
    ⟨E.hom (Classical.choice hpoint)⟩
  apply exists_finiteH1_of_finiteEtaleDeckAction (x ≫ f) W sc hOne hMul h₁
  intro t v
  obtain ⟨t', rfl⟩ := hE.surjective t
  obtain ⟨v', rfl⟩ := hE.surjective v
  have hNat (a : A) : E.hom ((FiniteEtale.fiber x).map ((FiniteEtale.pullback f).map (sc a)) t') =
      (FiniteEtale.fiber (x ≫ f)).map (sc a) (E.hom t') :=
    ConcreteCategory.congr_hom ((FiniteEtale.pullbackFiberIso f x).hom.naturality (sc a)) t'
  obtain ⟨a, ha, huniq⟩ := hTrans t' v'
  refine ⟨a, (hNat a).symm.trans (congrArg E.hom ha), ?_⟩
  intro b hb
  exact huniq b (hE.injective ((hNat b).trans hb))

end EtaleFundamentalGroups.Cohomology
