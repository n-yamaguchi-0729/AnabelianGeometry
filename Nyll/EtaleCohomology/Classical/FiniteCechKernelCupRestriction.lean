/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AbelianRestrictionPullback
public import Nyll.EtaleCohomology.Classical.AbelianSheafFunctors
public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Classical.ConstantCoefficientsComparison
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnity
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityNaturality
public import Nyll.EtaleCohomology.Classical.CupAbelianCechResolution
public import Nyll.EtaleCohomology.Classical.CupCechKernelProduct
public import Nyll.EtaleCohomology.Classical.CupCoefficientSource
public import Nyll.EtaleCohomology.Classical.EtaleRestriction
public import Nyll.EtaleCohomology.Classical.EtaleRestrictionCohomologyComparison
public import Nyll.EtaleCohomology.Classical.EtaleRestrictionNaturality
public import Nyll.EtaleCohomology.Classical.FiniteCechKernelCup
public import Nyll.EtaleCohomology.Classical.FiniteLevelCup
public import Nyll.EtaleCohomology.Classical.FreeAbelianYoneda
public import Nyll.EtaleCohomology.Classical.KummerPullback
public import Nyll.EtaleCohomology.Classical.KummerRestriction
public import Nyll.EtaleCohomology.Classical.ModuleCohomology
public import Nyll.EtaleCohomology.Classical.PullbackCohomology
public import Nyll.EtaleFundamentalGroups.Cohomology.KummerPowerCoefficients
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# The actual overlap value of a finite covering-kernel cup

If a finite scalar kernel map has value `r` on an actual overlap,
the cup kernel class restricts to `r` times the original degree-one
class on that overlap. The calculation keeps the original integer
source and both original coefficient comparisons. Passing through
actual étale restriction gives the original finite scheme pullback.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (ℓ n : ℕ)

local notation "R" => ULift (ZMod (ℓ ^ (n + 1)))
local notation "𝓡" =>
  CategoryTheory.Functor.obj (constantSheaf X.smallEtaleTopology (ModuleCat R)) (ModuleCat.of R R)
local notation "A" => CategoryTheory.Functor.obj (constantSheaf X.smallEtaleTopology AddCommGrpCat)
  (ellPowerCoefficients ℓ n)
local notation "δ" => CategoryTheory.Iso.app (etaleConstantModuleForgetIso X R) (ModuleCat.of R R)

/-- Cohomology restriction followed by a chosen identification of the pullback. -/
def identifiedCohomologyRestriction (W : X.Etale)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {D : Sheaf W.left.smallEtaleTopology AddCommGrpCat.{u}}
    (c : (etaleAbelianPullback W.hom).obj F ≅ D) (i : ℕ) :
    Sheaf.H'.{u} F i W ≃+ Sheaf.H.{u} D i :=
  let e := ((etaleAbelianPullbackRestrictionIso W.hom).app F).symm ≪≫ c
  (etaleCohomologyPresheafRestrictionEquiv W F i).trans
    (((Sheaf.functorH W.left.smallEtaleTopology i).mapIso e).addCommGroupIsoToAddEquiv)

private theorem map_cancel_comparison {Y : Scheme.{u}}
    {F G H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    (e : F ≅ G) (c : F ≅ H) (i : ℕ) (a : Sheaf.H.{u} F i) :
    Sheaf.H.map (e.inv ≫ c.hom) i (Sheaf.H.map e.hom i a) = Sheaf.H.map c.hom i a :=
  (Sheaf.H.map_comp_apply e.hom (e.inv ≫ c.hom) a).symm.trans
    (congrArg (fun t => Sheaf.H.map t i a) (e.hom_inv_id_assoc c.hom))

private theorem identifiedCohomologyRestriction_terminal
    {T : X.Etale} (hT : IsTerminal T) (W : X.Etale) (q : W ⟶ T)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {D : Sheaf W.left.smallEtaleTopology AddCommGrpCat.{u}}
    (c : (etaleAbelianPullback W.hom).obj F ≅ D) (i : ℕ) (x : Sheaf.H.{u} F i) :
    identifiedCohomologyRestriction X W F c i
        ((Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
          x (zero_add i)) =
      Sheaf.H.map c.hom i (etaleAbelianCohomologyPullbackMap W.hom F i x) := by
  have hres : etaleCohomologyPresheafRestrictionEquiv W F i
      ((Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
        x (zero_add i)) = etaleAbelianRestrictionCohomologyPullback W.hom F i x := by
    have hsource :
        (Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
            x (zero_add i) =
          (F.cohomologyPresheaf i).map q.op
            (sheafCohomologyTerminalEquiv X.smallEtaleTopology hT F i x) :=
      (Ext.mk₀_comp_mk₀_assoc ((freeAbelianSheafYoneda X.smallEtaleTopology).map q)
        (freeAbelianSheafYonedaTerminalIso X.smallEtaleTopology hT).hom x).symm
    exact (congrArg (etaleCohomologyPresheafRestrictionEquiv W F i) hsource).trans
      (etaleCohomologyPresheafRestrictionEquiv_terminal_restriction W hT q F i x)
  let e := (etaleAbelianPullbackRestrictionIso W.hom).app F
  exact (congrArg (Sheaf.H.map (e.inv ≫ c.hom) i) hres).trans
    (map_cancel_comparison (Y := W.left) e c i (etaleAbelianCohomologyPullbackMap W.hom F i x))

/-- The local-site comparison for cyclic coefficients, as an additive equivalence. -/
def finiteLevelCohomologyPresheafRestrictionEquiv (W : X.Etale) (i : ℕ) :
    Sheaf.H'.{u} A i W ≃+ finiteLevelCohomology W.left ℓ n i :=
  identifiedCohomologyRestriction X W A
    ((etaleAbelianPullbackConstantIso W.hom).app (ellPowerCoefficients ℓ n)) i

/-- The additive map on the finite cohomology presheaf induced by restriction. -/
def finiteLevelCohomologyPresheafRestriction (W : X.Etale) (i : ℕ) :
    Sheaf.H'.{u} A i W →+ finiteLevelCohomology W.left ℓ n i :=
  (finiteLevelCohomologyPresheafRestrictionEquiv X ℓ n W i).toAddMonoidHom

/-- Restriction detects the original objectwise class. -/
theorem finiteLevelCohomologyPresheafRestriction_injective (W : X.Etale) (i : ℕ) :
    Function.Injective (finiteLevelCohomologyPresheafRestriction X ℓ n W i) :=
  (finiteLevelCohomologyPresheafRestrictionEquiv X ℓ n W i).injective

/-- Original terminal restriction of a finite class is the original
finite scheme pullback, with its original constant coefficients. -/
theorem finiteLevelCohomologyPresheafRestriction_terminal [Fact ℓ.Prime]
    {T : X.Etale} (hT : IsTerminal T) (W : X.Etale) (q : W ⟶ T)
    (i : ℕ) (x : finiteLevelCohomology X ℓ n i) :
    finiteLevelCohomologyPresheafRestriction X ℓ n W i
        ((Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
          x (zero_add i)) =
      finiteLevelCohomologyPullback ℓ W.hom n i x :=
  identifiedCohomologyRestriction_terminal X hT W q A
    ((etaleAbelianPullbackConstantIso W.hom).app (ellPowerCoefficients ℓ n)) i x

variable {T : X.Etale} (hT : IsTerminal T) {V : X.Etale} (f : V ⟶ T)

local notation "K₁" => kernel (abelianCechUnitAugmentation X.smallEtaleTopology hT f)

private theorem constantKernel_scalar_overlap
    (S : Type u) [CommRing S] (D : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (δS : (forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology)
      («R» := S)).obj ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} S)).obj
        (ModuleCat.of S S)) ≅ D)
    (W : X.Etale) (q : W ⟶ T)
    (m : (freeAbelianSheafYoneda X.smallEtaleTopology).obj W ⟶ K₁)
    (k : K₁ ⟶ D) (r : ℕ)
    (hmk : m ≫ k = r • (abelianCechUnitAugmentation X.smallEtaleTopology hT q ≫
      etaleConstantIntegerHom X S ≫ δS.hom))
    (xS : etaleCohomology X S ((constantSheaf X.smallEtaleTopology
      (ModuleCat.{u} S)).obj (ModuleCat.of S S)) 1) :
    (Ext.mk₀ m).comp ((abelianCechKernelHomCupClass X S hT f (k ≫ δS.inv) xS).comp
      (Ext.mk₀ δS.hom) (add_zero 1)) (zero_add 1) =
    r • (Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
      (Sheaf.H.map δS.hom 1 xS) (zero_add 1) := by
  let u := abelianCechUnitAugmentation X.smallEtaleTopology hT q
  let F := (constantSheaf X.smallEtaleTopology (ModuleCat.{u} S)).obj (ModuleCat.of S S)
  let G := forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) («R» := S)
  let xM := (etaleConstantModuleExtCohomologyEquiv X S F 1).symm xS
  have hxM := etaleConstantModuleExtCohomologyEquiv_forget X S F 1 xM
  obtain ⟨xF, hxF⟩ : ∃ a : Ext.{u} (G.obj F) (G.obj F) 1,
      (Ext.mk₀ (etaleConstantIntegerHom X S)).comp a (zero_add 1) = xS ∧
      abelianCechKernelHomCupClass X S hT f (k ≫ δS.inv) xS =
        (Ext.mk₀ (k ≫ δS.inv)).comp a (zero_add 1) := by
    refine ⟨_, ?_, rfl⟩
    exact hxM.symm.trans (LinearEquiv.apply_symm_apply _ _)
  rw [hxF.right]
  let z := xF.comp (Ext.mk₀ δS.hom) (add_zero 1)
  let Φ : ((freeAbelianSheafYoneda X.smallEtaleTopology).obj W ⟶ G.obj F) →+
      Ext.{u} ((freeAbelianSheafYoneda X.smallEtaleTopology).obj W) D 1 :=
    (z.postcomp _ (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have hx : ((Ext.mk₀ (etaleConstantIntegerHom X S)).comp xF (zero_add 1)).comp
      (Ext.mk₀ δS.hom) (add_zero 1) = Sheaf.H.map δS.hom 1 xS := by
    rw [hxF.left]
    rfl
  change (Ext.mk₀ m).comp
    (((Ext.mk₀ (k ≫ δS.inv)).comp xF (zero_add 1)).comp
      (Ext.mk₀ δS.hom) (add_zero 1)) (zero_add 1) = _
  rw [← Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.comp_assoc_of_third_deg_zero]
  change Φ (m ≫ (k ≫ δS.inv)) = _
  rw [← Category.assoc, hmk]
  simp only [Preadditive.nsmul_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [map_nsmul]
  change r • (Ext.mk₀ (u ≫ etaleConstantIntegerHom X S)).comp
      (xF.comp (Ext.mk₀ δS.hom) (add_zero 1)) (zero_add 1) = _
  rw [← Ext.mk₀_comp_mk₀_assoc, ← Ext.comp_assoc_of_third_deg_zero, hx]

/-- An actual scalar value of the covering-kernel map gives the
same multiple of the original class on the original overlap source. -/
theorem finiteCechKernelCupClass_overlap
    (W : X.Etale) (q : W ⟶ T)
    (m : (freeAbelianSheafYoneda X.smallEtaleTopology).obj W ⟶ K₁)
    (k : K₁ ⟶ A) (r : ℕ)
    (hmk : m ≫ k = r • (abelianCechUnitAugmentation X.smallEtaleTopology hT q ≫
      etaleConstantIntegerHom X R ≫ (δ).hom))
    (x : finiteLevelCohomology X ℓ n 1) :
    (Ext.mk₀ m).comp (finiteCechKernelCupClass X ℓ n hT f k x) (zero_add 1) =
      r • (Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
        x (zero_add 1) := by
  let y := (finiteLevelConstantModuleEquiv X ℓ n 1).symm x
  have h := constantKernel_scalar_overlap X hT f R A δ W q m k r hmk y
  change _ = r • (Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
    (finiteLevelConstantModuleEquiv X ℓ n 1 y) (zero_add 1) at h
  rw [show finiteLevelConstantModuleEquiv X ℓ n 1 y = x from
    AddEquiv.apply_symm_apply _ _] at h
  exact h

/-- On the actual étale overlap, the kernel cup is the scalar value
times the original finite scheme pullback of its degree-one factor. -/
theorem finiteCechKernelCupClass_restriction [Fact ℓ.Prime]
    (W : X.Etale) (q : W ⟶ T)
    (m : (freeAbelianSheafYoneda X.smallEtaleTopology).obj W ⟶ K₁)
    (k : K₁ ⟶ A) (r : ℕ)
    (hmk : m ≫ k = r • (abelianCechUnitAugmentation X.smallEtaleTopology hT q ≫
      etaleConstantIntegerHom X R ≫ (δ).hom))
    (x : finiteLevelCohomology X ℓ n 1) :
    finiteLevelCohomologyPresheafRestriction X ℓ n W 1
        ((Ext.mk₀ m).comp (finiteCechKernelCupClass X ℓ n hT f k x) (zero_add 1)) =
      r • finiteLevelCohomologyPullback ℓ W.hom n 1 x := by
  let res := finiteLevelCohomologyPresheafRestriction X ℓ n W 1
  let a := (Ext.mk₀ (abelianCechUnitAugmentation X.smallEtaleTopology hT q)).comp
    x (zero_add 1)
  exact (congrArg res
    (finiteCechKernelCupClass_overlap X ℓ n hT f W q m k r hmk x)).trans
    ((map_nsmul res r a).trans
      (congrArg (fun y : finiteLevelCohomology W.left ℓ n 1 => r • y)
        (finiteLevelCohomologyPresheafRestriction_terminal X ℓ n hT W q 1 x)))

private theorem restriction_square
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L Q : D ⥤ E} (I : L ≅ Q) {F : C ⥤ D} {G : C ⥤ E} (J : F ⋙ L ≅ G)
    {P R' : C} (a : P ⟶ R') {S : D} {T' : E}
    (b : F.obj R' ⟶ S) (b' : G.obj R' ⟶ T') (d : L.obj S ⟶ T')
    (h : L.map b ≫ d = J.hom.app R' ≫ b') :
    Q.map (F.map a ≫ b) ≫ (I.inv.app S ≫ d) =
      (I.inv.app (F.obj P) ≫ J.hom.app P) ≫ (G.map a ≫ b') := by
  have ha : L.map (F.map a) ≫ J.hom.app R' = J.hom.app P ≫ G.map a :=
    J.hom.naturality a
  rw [← Category.assoc, I.inv.naturality (F.map a ≫ b), Category.assoc,
    L.map_comp, Category.assoc, h, ← Category.assoc (L.map (F.map a)), ha]
  simp only [Category.assoc]

private theorem restriction_square_cohomology (W : X.Etale)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {H D : Sheaf W.left.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (e : H ≅ D)
    (c : (etaleAbelianPullback W.hom).obj F ≅ H)
    (d : (etaleRestriction W.hom AddCommGrpCat.{u}).obj G ⟶ D)
    (h : (etaleRestriction W.hom AddCommGrpCat.{u}).map φ ≫ d =
      ((etaleAbelianPullbackRestrictionIso W.hom).inv.app F ≫ c.hom) ≫ e.hom)
    (i : ℕ) (a : Sheaf.H'.{u} F i W) :
    ((Sheaf.functorH W.left.smallEtaleTopology i).mapIso e).addCommGroupIsoToAddEquiv
        ((identifiedCohomologyRestriction X W F c i).toAddMonoidHom a) =
      ((Sheaf.H.map d i).comp (etaleCohomologyPresheafRestrictionEquiv W G i).toAddMonoidHom)
        (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology i).map φ).app (op W) a) := by
  let j := (etaleAbelianPullbackRestrictionIso W.hom).inv.app F ≫ c.hom
  change Sheaf.H.map e.hom i (Sheaf.H.map j i (etaleCohomologyPresheafRestrictionEquiv W F i a)) =
    Sheaf.H.map d i (etaleCohomologyPresheafRestrictionEquiv W G i
      (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology i).map φ).app (op W) a))
  rw [etaleCohomologyPresheafRestrictionEquiv_naturality,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, h]

private theorem restriction_square_roots {U : Scheme.{u}} (f : U ⟶ X) [Etale f]
    {K : Type u} [Field K] [IsAlgClosed K] (c : X ⟶ Spec (.of K)) {N : ℕ}
    (hn : 0 < N) (hnK : IsUnit (N : K)) (B : AddCommGrpCat.{u})
    (a : B ≅ AddCommGrpCat.of (Additive (rootsOfUnity N K))) :
    let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
    let D := constantSheaf U.smallEtaleTopology AddCommGrpCat.{u}
    (etaleRestriction f AddCommGrpCat.{u}).map
        (C.mapIso a ≪≫ constantRootsOfUnityKummerKernelIso c hn hnK).hom ≫
      etaleRootsOfUnityRestriction f N =
      ((etaleAbelianPullbackRestrictionIso f).inv.app (C.obj B) ≫
        (etaleAbelianPullbackConstantIso f).hom.app B) ≫
        (D.mapIso a ≪≫ constantRootsOfUnityKummerKernelIso (f ≫ c) hn hnK).hom := by
  intro C D
  exact restriction_square (F := C) (G := D) (P := B)
    (S := etaleRootsOfUnitySheaf X N) (T' := etaleRootsOfUnitySheaf U N)
    (etaleAbelianPullbackRestrictionIso f) (etaleAbelianPullbackConstantIso f)
    a.hom (constantRootsOfUnityToKummerKernel c N) (constantRootsOfUnityToKummerKernel (f ≫ c) N)
    (etaleRootsOfUnityPullback f N) (constantRootsOfUnityToKummerKernel_pullback f c hn hnK)

private def ellPowerRootsIso
    (K : Type u) [Field K] [IsAlgClosed K] [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    ellPowerCoefficients.{u} ℓ n ≅ AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ (n + 1)) K)) :=
  (EtaleFundamentalGroups.Cohomology.ellPowerRootsCoefficientEquiv K ℓ hℓ n).toAddCommGrpIso

private theorem ellPowerComparison_restriction
    {K : Type u} [Field K] [IsAlgClosed K]
    (c : X ⟶ Spec (.of K)) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) (W : X.Etale) :
    (etaleRestriction W.hom AddCommGrpCat.{u}).map (ellPowerConstantKummerKernelIso c ℓ hℓ n).hom ≫
        etaleRootsOfUnityRestriction W.hom (ℓ ^ (n + 1)) =
      ((etaleAbelianPullbackRestrictionIso W.hom).inv.app A ≫
        (etaleAbelianPullbackConstantIso W.hom).hom.app (ellPowerCoefficients ℓ n)) ≫
          (ellPowerConstantKummerKernelIso (W.hom ≫ c) ℓ hℓ n).hom := by
  let N := ℓ ^ (n + 1)
  have hn : 0 < N := pow_pos (Fact.out : ℓ.Prime).pos (n + 1)
  have hnK : IsUnit (N : K) := by
    simpa only [N, Nat.cast_pow] using hℓ.pow (n + 1)
  exact restriction_square_roots X W.hom c hn hnK (ellPowerCoefficients ℓ n)
    (ellPowerRootsIso ℓ n K hℓ)

/-- The original coherent finite coordinates commute with actual
local Kummer restriction. Thus the root overlap and the finite cup
overlap can be compared in the same native coefficient group. -/
theorem finiteLevelCohomologyPresheafRestriction_kummer
    {K : Type u} [Field K] [IsAlgClosed K]
    (c : X ⟶ Spec (.of K)) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    (W : X.Etale) (i : ℕ) (a : Sheaf.H'.{u} A i W) :
    finiteLevelKummerCohomologyEquiv (W.hom ≫ c) ℓ hℓ n i
        (finiteLevelCohomologyPresheafRestriction X ℓ n W i a) =
      etaleRootsOfUnityCohomologyPresheafRestriction (ℓ ^ (n + 1)) W i
        (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology i).map
          (ellPowerConstantKummerKernelIso c ℓ hℓ n).hom).app (op W) a) :=
  restriction_square_cohomology X W (ellPowerConstantKummerKernelIso c ℓ hℓ n).hom
    (ellPowerConstantKummerKernelIso (W.hom ≫ c) ℓ hℓ n)
    ((etaleAbelianPullbackConstantIso W.hom).app (ellPowerCoefficients ℓ n))
    (etaleRootsOfUnityRestriction W.hom (ℓ ^ (n + 1)))
    (ellPowerComparison_restriction X ℓ n c hℓ W) i a

/-- Restriction along an actual morphism of étale objects is the
original finite pullback on their schemes. The original coherent
Kummer coordinates retain this identity in every degree. -/
theorem finiteLevelCohomologyPresheafRestriction_object_restriction
    {K : Type u} [Field K] [IsAlgClosed K]
    (c : X ⟶ Spec (.of K)) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {V W : X.Etale} (g : W ⟶ V) (i : ℕ) (a : Sheaf.H'.{u} A i V) :
    finiteLevelCohomologyPresheafRestriction X ℓ n W i
        (((A).cohomologyPresheaf i).map g.op a) =
      finiteLevelCohomologyPullback ℓ g.left n i
        (finiteLevelCohomologyPresheafRestriction X ℓ n V i a) := by
  have hc : g.left ≫ (V.hom ≫ c) = W.hom ≫ c :=
    (Category.assoc g.left V.hom c).symm.trans
      (congrArg (fun t => t ≫ c) g.w)
  let e := ellPowerConstantKummerKernelIso c ℓ hℓ n
  let η := (Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology i).map e.hom
  have hη := ConcreteCategory.congr_hom (η.naturality g.op) a
  have hp := finiteLevelKummerCohomologyEquiv_pullback g.left (V.hom ≫ c)
    ℓ hℓ n i (finiteLevelCohomologyPresheafRestriction X ℓ n V i a)
  rw [hc] at hp
  apply (finiteLevelKummerCohomologyEquiv (W.hom ≫ c) ℓ hℓ n i).injective
  have hz := etaleRootsOfUnityCohomologyPresheafRestriction_object_restriction
    (ℓ ^ (n + 1)) g i (η.app (op V) a)
  rw [finiteLevelCohomologyPresheafRestriction_kummer, hp,
    finiteLevelCohomologyPresheafRestriction_kummer]
  exact (congrArg (etaleRootsOfUnityCohomologyPresheafRestriction (ℓ ^ (n + 1)) W i) hη).trans hz

end EtaleCohomology.Classical
