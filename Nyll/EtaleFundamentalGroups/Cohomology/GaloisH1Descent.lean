/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1FiniteCover
public import Nyll.EtaleFundamentalGroups.Cohomology.PointedH1Pullback
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1PullbackComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCategories.GaloisObjectQuotient
public import Nyll.GaloisCohomology.ProP.FiniteCoefficientTransfer

/-!
# Descent of actual finite-coefficient H¹ along Galois covers

Continuous transfer descends the index multiple of any deck-invariant class.
When the coefficient order is coprime to the covering subgroup index, Bézout
inversion at each character value recovers the original class.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ClassFieldTower.Cohomology

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

variable {S : Scheme.{u}} [ConnectedSpace S] (A : FiniteEtale S)
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
variable (xi : Spec (.of Ω) ⟶ A.left)

local instance baseFiberFunctor :
    FiberFunctor (FiniteEtale.fiber (xi ≫ A.hom)) :=
  FiniteEtale.fiberFunctor (X := S) (xi ≫ A.hom)

/-- The actual open subgroup of the base fundamental group selected by the
lifted geometric point of a finite étale cover. -/
def pointedCoverOpenSubgroup :
    OpenSubgroup (Aut (FiniteEtale.fiber (xi ≫ A.hom))) where
  toSubgroup := MulAction.stabilizer _ (FiniteEtale.liftedFiberPoint A xi)
  isOpen' := stabilizer_isOpen _ (FiniteEtale.liftedFiberPoint A xi)

variable [IsGalois (C := FiniteEtale S) A] [ConnectedSpace A.left]
variable (B : AddCommGrpCat.{u}) [Finite B]

/-- Actual derived H¹ pullback is injective for finite coefficients whose order
is coprime to the index of the Galois covering subgroup. -/
theorem constantH1Pullback_injective_of_coprime_index
    (hcop : (Nat.card (Multiplicative B)).Coprime
      (pointedCoverOpenSubgroup A xi).toSubgroup.index) :
    Function.Injective (constantCohomologyPullback A.hom B 1) := by
  let : TopologicalSpace (Multiplicative B) := ⊥
  let G := Aut (FiniteEtale.fiber (xi ≫ A.hom))
  let H : OpenSubgroup G := pointedCoverOpenSubgroup A xi
  have : H.toSubgroup.Normal :=
    stabilizer_normal_of_isGalois (C := FiniteEtale S)
      (FiniteEtale.fiber (X := S) (xi ≫ A.hom)) A
      (FiniteEtale.liftedFiberPoint A xi)
  let e : Aut (FiniteEtale.fiber xi) ≃ₜ* H :=
    FiniteEtale.fundamentalGroupEquivStabilizerOfLift A xi
  intro b c hbc
  apply h1Character_injective (X := S) B (xi ≫ A.hom)
  have he : (h1Character (X := S) B (xi ≫ A.hom) b).toMonoidHom =
      (h1Character (X := S) B (xi ≫ A.hom) c).toMonoidHom := by
    apply finiteCharacterRestriction_injective_of_coprime H.toSubgroup hcop
    apply MonoidHom.ext
    intro h
    let a := e.symm h
    have ha : FiniteEtale.fundamentalGroupHom A.hom xi a = (h : G) :=
      (FiniteEtale.fundamentalGroupEquivStabilizerOfLift_coe A xi a).symm.trans
        (congrArg (fun k : H => (k : G)) (e.apply_symm_apply h))
    have pull (d : Sheaf.H.{u}
        ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1) :
        h1Character (X := S) B (xi ≫ A.hom) d (h : G) =
          h1Character B xi (constantCohomologyPullback A.hom B 1 d) a :=
      (congrArg (h1Character (X := S) B (xi ≫ A.hom) d) ha.symm).trans
        (DFunLike.congr_fun
          (h1Character_schemePullback (X := A.left) (Y := S) A.hom B xi d) a)
    exact (pull b).trans ((congrArg (fun z => h1Character B xi z a) hbc).trans (pull c).symm)
  exact ContinuousMonoidHom.ext fun g => DFunLike.congr_fun he g

/-- Evaluation of the degree-one comparison at one loop, as an additive map. -/
private def h1CharacterValue {X : Scheme.{u}} [ConnectedSpace X]
    (C : AddCommGrpCat.{u}) [Finite C] (x : Spec (.of Ω) ⟶ X)
    (g : Aut (FiniteEtale.fiber x)) :
    Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj C) 1 →+
      Additive (Multiplicative C) := by
  let : TopologicalSpace (Multiplicative C) := ⊥
  have : DiscreteTopology (Multiplicative C) := ⟨rfl⟩
  let ev : Additive (Aut (FiniteEtale.fiber x) →ₜ* Multiplicative C) →+
      Additive (Multiplicative C) :=
    { toFun := fun χ => Additive.ofMul (χ.toMul g)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ev.comp (h1CharacterAddHom C x)

/-- Transfer a character across a chosen isomorphism with a normal open subgroup. -/
private theorem transferAlongEquiv
    {G P M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group P] [TopologicalSpace P] [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M]
    (H : OpenSubgroup G) [H.toSubgroup.Normal] [H.toSubgroup.FiniteIndex]
    (e : P ≃ₜ* H) (χ : P →ₜ* M)
    (hχ : ∀ (g : G) (h : H), χ (e.symm (MulAut.conjNormal g h)) = χ (e.symm h)) :
    ∃ ψ : G →ₜ* M, ∀ a : P, ψ (e a : G) = χ a ^ H.toSubgroup.index := by
  let φ : H →ₜ* M := χ.comp
    { __ := e.symm.toMonoidHom
      continuous_toFun := e.symm.continuous }
  refine ⟨openSubgroupTransfer H φ, fun a => ?_⟩
  have ht : openSubgroupTransfer H φ (e a : G) = φ (e a) ^ H.toSubgroup.index :=
    transfer_subtype_eq_pow_of_conjInvariant H.toSubgroup φ.toMonoidHom hχ (e a)
  exact ht.trans (congrArg (fun z => χ z ^ H.toSubgroup.index) (e.symm_apply_apply a))

/-- Multiplication by the actual Galois-cover index makes every deck-invariant finite
H1 class descend. The finite coefficient order and covering index need not be coprime. -/
theorem exists_constantH1Pullback_eq_index_nsmul_of_deckInvariant
    (c : Sheaf.H.{u} ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1)
    (hinv : ∀ σ : Aut A, constantCohomologyPullback σ.asIso.hom.left B 1 c = c) :
    ∃ b : Sheaf.H.{u} ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      constantCohomologyPullback A.hom B 1 b =
        (pointedCoverOpenSubgroup A xi).toSubgroup.index • c := by
  let : TopologicalSpace (Multiplicative B) := ⊥
  have : DiscreteTopology (Multiplicative B) := ⟨rfl⟩
  let G := Aut (FiniteEtale.fiber (xi ≫ A.hom))
  let H : OpenSubgroup G := pointedCoverOpenSubgroup A xi
  have : H.toSubgroup.Normal :=
    stabilizer_normal_of_isGalois (C := FiniteEtale S)
      (FiniteEtale.fiber (X := S) (xi ≫ A.hom)) A
      (FiniteEtale.liftedFiberPoint A xi)
  let e : Aut (FiniteEtale.fiber xi) ≃ₜ* H :=
    FiniteEtale.fundamentalGroupEquivStabilizerOfLift A xi
  let χ := h1Character B xi c
  have hφ : ∀ (g : G) (h : H), χ (e.symm (MulAut.conjNormal g h)) = χ (e.symm h) := by
    intro g h
    let σ : Aut A :=
      (galoisObjectQuotientMonoidHom (C := FiniteEtale S) (FiniteEtale.fiber (xi ≫ A.hom)) G A
        (FiniteEtale.liftedFiberPoint A xi) g⁻¹).unop
    have hσ : (FiniteEtale.fiber (xi ≫ A.hom)).map σ.asIso.hom
        (FiniteEtale.liftedFiberPoint A xi) =
        g⁻¹ • FiniteEtale.liftedFiberPoint A xi :=
      galoisObjectQuotientMonoidHom_evaluation (C := FiniteEtale S)
        (FiniteEtale.fiber (xi ≫ A.hom)) G A (FiniteEtale.liftedFiberPoint A xi) g⁻¹
    let t := FiniteEtale.deckPointedGeometricFiberIso A xi σ g⁻¹ hσ
    let d := autHomOfCompIso (FiniteEtale.pullback σ.asIso.hom.left) t
    let a := e.symm h
    have ha : FiniteEtale.fundamentalGroupHom A.hom xi a = (h : G) :=
      (FiniteEtale.fundamentalGroupEquivStabilizerOfLift_coe A xi a).symm.trans
        (congrArg (fun k : H => (k : G)) (e.apply_symm_apply h))
    have hd : e (d a) = MulAut.conjNormal g h := by
      apply Subtype.ext
      change (FiniteEtale.fundamentalGroupEquivStabilizerOfLift A xi (d a) : G) =
        g * (h : G) * g⁻¹
      rw [FiniteEtale.fundamentalGroupEquivStabilizerOfLift_coe]
      have ht := FiniteEtale.fundamentalGroupHom_deckPointed A xi σ g⁻¹ hσ a
      change FiniteEtale.fundamentalGroupHom A.hom xi (d a) = _ at ht
      exact ht.trans (by rw [inv_inv, ha])
    have hp : χ (d a) = χ a := by
      have hn := DFunLike.congr_fun
        (h1Character_pointedSchemePullback σ.asIso.hom.left B xi xi t c) a
      exact hn.trans (congrArg (fun z => h1Character B xi z a) (hinv σ))
    exact (congrArg χ ((congrArg e.symm hd.symm).trans (e.symm_apply_apply (d a)))).trans hp
  have : H.toSubgroup.FiniteIndex := by
    have : Finite (G ⧸ H.toSubgroup) :=
      Finite.of_equiv (MulAction.orbit G (FiniteEtale.liftedFiberPoint A xi))
        (MulAction.orbitEquivQuotientStabilizer G (FiniteEtale.liftedFiberPoint A xi))
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ψ, hψ⟩ := transferAlongEquiv H e χ hφ
  obtain ⟨b, hb⟩ := h1Character_surjective (X := S) B (xi ≫ A.hom) ψ
  refine ⟨b, ?_⟩
  apply h1Character_injective B xi
  apply ContinuousMonoidHom.ext
  intro a
  have hn := DFunLike.congr_fun
    (h1Character_schemePullback (X := A.left) (Y := S) A.hom B xi b) a
  have hp := DFunLike.congr_fun hb (FiniteEtale.fundamentalGroupHom A.hom xi a)
  have he := FiniteEtale.fundamentalGroupEquivStabilizerOfLift_coe A xi a
  have hm := map_nsmul (h1CharacterValue B xi a) H.toSubgroup.index c
  exact hn.symm.trans (hp.trans ((congrArg ψ he.symm).trans
    ((hψ a).trans (congrArg Additive.toMul hm.symm))))

/-- A deck-invariant actual derived H¹ class descends across a finite étale
Galois cover of coprime index. The class downstairs is constructed by transfer. -/
theorem exists_constantH1Pullback_eq_of_deckInvariant
    (hcop : (Nat.card (Multiplicative B)).Coprime
      (pointedCoverOpenSubgroup A xi).toSubgroup.index)
    (c : Sheaf.H.{u} ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1)
    (hinv : ∀ σ : Aut A, constantCohomologyPullback σ.asIso.hom.left B 1 c = c) :
    ∃ b : Sheaf.H.{u} ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1,
      constantCohomologyPullback A.hom B 1 b = c := by
  obtain ⟨b, hb⟩ := exists_constantH1Pullback_eq_index_nsmul_of_deckInvariant A xi B c hinv
  let i := (pointedCoverOpenSubgroup A xi).toSubgroup.index
  let k := (Nat.card (Multiplicative B)).gcdB i
  refine ⟨k • b, ?_⟩
  refine (map_zsmul (constantCohomologyPullback A.hom B 1) k b).trans ?_
  refine (congrArg (fun z => k • z) hb).trans ?_
  let : TopologicalSpace (Multiplicative B) := ⊥
  apply h1Character_injective B xi
  apply ContinuousMonoidHom.ext
  intro a
  let v := h1CharacterValue B xi a
  change (v (k • i • c)).toMul = (v c).toMul
  rw [map_zsmul, map_nsmul]
  exact (powCoprime hcop).left_inv (v c).toMul

omit [IsGalois (C := FiniteEtale S) A] in
include xi in
/-- Pullback from the base is fixed by deck transformations because they lie over the base. -/
theorem constantH1Pullback_deck_of_base
    (b : Sheaf.H.{u} ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1)
    (σ : Aut A) :
    constantCohomologyPullback σ.asIso.hom.left B 1
      (constantCohomologyPullback A.hom B 1 b) =
      constantCohomologyPullback A.hom B 1 b :=
  (constantFiniteH1Pullback_comp (X := A.left) (Y := A.left) (Z := S)
    σ.asIso.hom.left A.hom xi B b).symm.trans
    (congrArg (fun k : A.left ⟶ S => constantCohomologyPullback k B 1 b) σ.asIso.hom.w)

/-- The image of actual H¹ pullback is exactly the classes fixed by actual deck
pullbacks, for coefficient order coprime to the Galois covering index. -/
theorem mem_range_constantH1Pullback_iff_deckInvariant
    (hcop : (Nat.card (Multiplicative B)).Coprime
      (pointedCoverOpenSubgroup A xi).toSubgroup.index)
    (c : Sheaf.H.{u} ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{u}).obj B) 1) :
    c ∈ Set.range (constantCohomologyPullback A.hom B 1) ↔
      ∀ σ : Aut A, constantCohomologyPullback σ.asIso.hom.left B 1 c = c := by
  constructor
  · rintro ⟨b, rfl⟩ σ
    exact constantH1Pullback_deck_of_base A xi B b σ
  · exact exists_constantH1Pullback_eq_of_deckInvariant A xi B hcop c

end EtaleFundamentalGroups.Cohomology
