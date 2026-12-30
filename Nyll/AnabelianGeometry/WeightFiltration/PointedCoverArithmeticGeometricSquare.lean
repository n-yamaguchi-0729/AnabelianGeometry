/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.EquivariantCoverFieldCommonPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberCoverGroupTransport
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! # One pointed group square for both original cyclic-cover lifts -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups

universe u

namespace AlgebraicGeometry.FiniteEtale

/-- In a commuting scheme square with specified points, the two actual maps
of the original groups agree on each representative. -/
theorem pointedFundamentalGroupHom_commSquare
    {A B C D : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ C) (j : C ⟶ D) (hs : f ≫ g = h ≫ j)
    (a : Spec (.of Ω) ⟶ A) (b : Spec (.of Ω) ⟶ B)
    (c : Spec (.of Ω) ⟶ C) (d : Spec (.of Ω) ⟶ D)
    (hf : a ≫ f = b) (hg : b ≫ g = d)
    (hh : a ≫ h = c) (hj : c ≫ j = d) :
    (pointedFundamentalGroupHom g b d hg).comp (pointedFundamentalGroupHom f a b hf) =
      (pointedFundamentalGroupHom j c d hj).comp (pointedFundamentalGroupHom h a c hh) := by
  rw [pointedFundamentalGroupHom_comp, pointedFundamentalGroupHom_comp]
  have hm (m n : A ⟶ D) (hEq : m = n) (hm : a ≫ m = d) (hn : a ≫ n = d) :
      pointedFundamentalGroupHom m a d hm = pointedFundamentalGroupHom n a d hn := by
    subst n
    rfl
  apply hm _ _ hs

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

/-- The same finite-fiber equivalence gives the arithmetic-geometric square
at the chosen original lift, and hence on its original fundamental group. -/
theorem pointedCover_arithmeticGeometric_groupSquare
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (b : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (hb : y ≫ b = x)
    (A : FiniteEtale X) (G : FiniteEtale Y) (J : G ≅ (FiniteEtale.pullback b).obj A)
    (w : (fiber y).obj G) (z : (fiber x).obj A)
    (hz : pointedPullbackFiberEquiv b y x hb A ((fiber y).map J.hom w) = z) :
    let q := J.hom.left ≫ pullback.fst A.hom b
    let yW := actualFiberPointLift y G w
    let xW := actualFiberPointLift x A z
    ∃ hp : yW ≫ q = xW,
      (pointedFundamentalGroupHom b y x hb).comp
          (pointedFundamentalGroupHom G.hom yW y (actualFiberPointLift_comp y G w)) =
        (pointedFundamentalGroupHom A.hom xW x (actualFiberPointLift_comp x A z)).comp
          (pointedFundamentalGroupHom q yW xW hp) := by
  intro q yW xW
  let P := (FiniteEtale.pullback b).obj A
  let a : P.left ⟶ A.left := pullback.fst A.hom b
  have hnat := congrArg (fun g : Over.mk y ⟶ P.toComma => g.left)
    (fiberObjEquivHom_naturality y J.hom w)
  have hP := pointedPullbackFiberEquiv_fiberObjEquivHom_left b y x hb A ((fiber y).map J.hom w)
  have hp : yW ≫ q = xW := (Category.assoc yW J.hom.left a).symm.trans
    ((congrArg (· ≫ a) hnat).trans (hP.symm.trans (congrArg (actualFiberPointLift x A) hz)))
  let j : G.left ⟶ P.left := J.hom.left
  let c : P.left ⟶ Y := pullback.snd A.hom b
  have hj : j ≫ c = G.hom := J.hom.w
  have hPB : a ≫ A.hom = c ≫ b := pullback.condition
  have hq : G.hom ≫ b = q ≫ A.hom :=
    (congrArg (fun t => t ≫ b) hj.symm).trans ((Category.assoc j c b).trans
      ((congrArg (fun t => j ≫ t) hPB.symm).trans (Category.assoc j a A.hom).symm))
  exact ⟨hp, pointedFundamentalGroupHom_commSquare G.hom b q A.hom hq yW y xW x
    (actualFiberPointLift_comp y G w) hb hp (actualFiberPointLift_comp x A z)⟩

/-- The geometric named cover is the pullback of the same arithmetic model.
Both projections are the original maps from the fixed common cover. -/
theorem exists_commonCover_model_baseChange
    {X S B T : Scheme.{u}} (φ : T ⟶ B) (f : X ⟶ B) (g : S ⟶ B)
    (A : FiniteEtale X) (G : FiniteEtale (pullback φ f))
    (J : G ≅ (FiniteEtale.pullback (pullback.snd φ f)).obj A)
    (I : A.left ≅ S) (hI : I.hom ≫ g = A.hom ≫ f) :
    ∃ Iκ : G.left ≅ pullback φ g,
      Iκ.hom ≫ pullback.snd φ g =
        J.hom.left ≫ pullback.fst A.hom (pullback.snd φ f) ≫ I.hom ∧
      Iκ.hom ≫ pullback.fst φ g = G.hom ≫ pullback.fst φ f := by
  let b := pullback.snd φ f
  let K := (FiniteEtale.forget (pullback φ f) ⋙ Over.forget (pullback φ f)).mapIso J
  let L := pullbackSymmetry A.hom b ≪≫ pullbackLeftPullbackSndIso φ f A.hom
  let M := asIso (pullback.map φ (A.hom ≫ f) φ g (𝟙 T) I.hom (𝟙 B)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id _).trans hI.symm))
  let Iκ : G.left ≅ pullback φ g := K ≪≫ L ≪≫ M
  have hMs : M.hom ≫ pullback.snd φ g = pullback.snd φ (A.hom ≫ f) ≫ I.hom :=
    pullback.lift_snd _ _ _
  have hMf : M.hom ≫ pullback.fst φ g = pullback.fst φ (A.hom ≫ f) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hLs : L.hom ≫ pullback.snd φ (A.hom ≫ f) = pullback.fst A.hom b := by
    simp only [L, b, Iso.trans_hom, Category.assoc, pullbackLeftPullbackSndIso_hom_snd,
      pullbackSymmetry_hom_comp_snd]
  have hLf : L.hom ≫ pullback.fst φ (A.hom ≫ f) =
      pullback.snd A.hom b ≫ pullback.fst φ f := by
    simp only [L, b, Iso.trans_hom, Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
      pullbackSymmetry_hom_comp_fst_assoc]
  let j : G.left ⟶ pullback A.hom b := J.hom.left
  refine ⟨Iκ, ?_, ?_⟩
  · change (j ≫ L.hom ≫ M.hom) ≫ pullback.snd φ g = j ≫ pullback.fst A.hom b ≫ I.hom
    rw [Category.assoc, Category.assoc, hMs, ← Category.assoc L.hom, hLs]
  · change (j ≫ L.hom ≫ M.hom) ≫ pullback.fst φ g = _
    have hj : j ≫ pullback.snd A.hom b = G.hom := J.hom.w
    rw [Category.assoc, Category.assoc, hMf, hLf, ← Category.assoc j, hj]

end EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- Matching the retained geometric representatives at the two localized
cover primes gives the exact arithmetic representatives of the same lifts. -/
theorem matchedCoverRepresentatives_arithmetic_of_geometric
    {U₁ U₂ A₁ A₂ R₁ R₂ : Type*}
    [Group U₁] [Group U₂] [Group A₁] [Group A₂] [Group R₁] [Group R₂]
    (f₁ : U₁ →* A₁) (f₂ : U₂ →* A₂) (m₁ : U₁ →* R₁) (m₂ : U₂ →* R₂)
    (ι₁ : R₁ →* A₁) (ι₂ : R₂ →* A₂)
    (h₁ : ∀ x, f₁ x = ι₁ (m₁ x)) (h₂ : ∀ x, f₂ x = ι₂ (m₂ x))
    (e : R₁ ≃* R₂) (Φ : A₁ ≃* A₂)
    (hΦ : ∀ x, Φ (ι₁ x) = ι₂ (e x))
    (x : U₁) (y : U₂) (hxy : e (m₁ x) = m₂ y) :
    Φ (f₁ x) = f₂ y :=
  (congrArg Φ (h₁ x)).trans ((hΦ _).trans ((congrArg ι₂ hxy).trans (h₂ y).symm))

end AnabelianGeometry.WeightFiltration
