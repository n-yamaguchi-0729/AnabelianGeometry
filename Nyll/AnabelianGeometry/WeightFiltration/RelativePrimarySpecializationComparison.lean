/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedBaseIsomorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperSpecializationOpenFactorization
public import Nyll.EtaleFundamentalGroups.Tame.CharacteristicPrimarySpecializationRepresentative
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations

/-! # Comparing relative and proper characteristic-primary specialization -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory
open CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

private theorem pointedHom_congr_map
    {X Y : Scheme} {Ω : Type} [Field Ω]
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y}
    {f g : X ⟶ Y} (h : f = g) (hf : x ≫ f = y) (hg : x ≫ g = y) :
    pointedFundamentalGroupHom f x y hf = pointedFundamentalGroupHom g x y hg := by
  subst g
  rfl

private theorem continuousConjAut_eqToIso_symm_apply
    {X : Scheme} {Ω : Type} [Field Ω] {x y : Spec (.of Ω) ⟶ X}
    (h : x = y) (a : π₁ᵉᵗ(y)) :
    (continuousConjAut (eqToIso (congrArg fiber h))).symm a = h.symm ▸ a := by
  subst y
  rfl

/-- The closed restriction of the relative proper primary lift is the actual
proper comparison of the marked closed compactification. -/
theorem relativeClosedPrimary_matches_proper_comparison
    {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    {U Y Cₛ C : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    (M : CurveModel k F) [IsNormalIntegral M.C] (e : M.C ≅ Cₛ)
    (b : Y ⟶ U) (i : U ⟶ C) (f : Cₛ ⟶ C)
    (j : Y ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (h : b ≫ i = (j ≫ e.hom) ≫ f)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let y := characteristicPrimaryGenericPoint Y
    let j' := j ≫ e.hom
    let z := y ≫ j
    let yₛ := y ≫ j'
    let G := π₁ᵗ(M.toBase, j, y)
    let hₛ : (y ≫ b) ≫ i = yₛ ≫ f :=
      (Category.assoc y b i).trans ((congrArg (y ≫ ·) h).trans (Category.assoc y j' f).symm)
    let tₛ := continuousConjAut (eqToIso (congrArg fiber hₛ))
    let hback : yₛ ≫ e.inv = z := by
      change (y ≫ (j ≫ e.hom)) ≫ e.inv = y ≫ j
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let new := pointedFundamentalGroupHom e.inv yₛ z hback
    ∀ (r : π₁ᵉᵗ((y ≫ b) ≫ i) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom i (y ≫ b) (fundamentalGroupHom b y v)) =
        AbelianProPQuotient.mk p G (tameProjection M.toBase j y v)) →
      ∀ w : π₁ᵉᵗ(yₛ), r (tₛ.symm (fundamentalGroupHom f yₛ w)) =
        (tameCharacteristicPrimaryCompactificationEquiv M j p).symm
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(z)) (new w)) := by
  intro y j' z yₛ G hₛ tₛ hback new r hr w
  let eqv := tameCharacteristicPrimaryCompactificationEquiv M j p
  let a := pointedFundamentalGroupHom f yₛ ((y ≫ b) ≫ i) hₛ.symm
  have ha (w' : π₁ᵉᵗ(yₛ)) : tₛ.symm (fundamentalGroupHom f yₛ w') = a w' := by
    rw [pointedFundamentalGroupHom_apply]
    exact continuousConjAut_eqToIso_symm_apply hₛ _
  let hforward : z ≫ e.hom = yₛ := Category.assoc y j e.hom
  let fwd := namedModelPointedGroupEquiv e z yₛ hforward
  have hjcomp : (ContinuousMonoidHom.ofClass fwd).comp
      (fundamentalGroupHom j y) = fundamentalGroupHom j' y :=
    pointedFundamentalGroupHom_comp j e.hom y z yₛ rfl hforward
  let : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  let : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have hj : Function.Surjective (fundamentalGroupHom j y) :=
    fundamentalGroupHom_surjective_of_isOpenImmersion j y
  have hj' : Function.Surjective (fundamentalGroupHom j' y) := by
    rw [← hjcomp]
    exact fwd.surjective.comp hj
  obtain ⟨v, hv⟩ := hj' w
  rw [← hv, ha]
  have hclose : a.comp (fundamentalGroupHom j' y) =
      (fundamentalGroupHom i (y ≫ b)).comp (fundamentalGroupHom b y) := by
    calc
      _ = pointedFundamentalGroupHom (j' ≫ f) y ((y ≫ b) ≫ i)
          ((Category.assoc y j' f).symm.trans hₛ.symm) :=
        pointedFundamentalGroupHom_comp j' f y yₛ ((y ≫ b) ≫ i) rfl hₛ.symm
      _ = pointedFundamentalGroupHom (b ≫ i) y ((y ≫ b) ≫ i)
          (Category.assoc y b i).symm :=
        pointedHom_congr_map h.symm _ _
      _ = _ := (pointedFundamentalGroupHom_comp b i y (y ≫ b) ((y ≫ b) ≫ i) rfl rfl).symm
  have hnew : new.comp (fundamentalGroupHom j' y) = fundamentalGroupHom j y := by
    have hcomp : j' ≫ e.inv = j := by
      simp only [j', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc
      _ = pointedFundamentalGroupHom (j' ≫ e.inv) y z
          ((Category.assoc y j' e.inv).symm.trans hback) :=
        pointedFundamentalGroupHom_comp j' e.inv y yₛ z rfl hback
      _ = _ := pointedHom_congr_map hcomp _ rfl
  have hc := DFunLike.congr_fun hclose v
  have hn := DFunLike.congr_fun hnew v
  change a (fundamentalGroupHom j' y v) =
    fundamentalGroupHom i (y ≫ b) (fundamentalGroupHom b y v) at hc
  change new (fundamentalGroupHom j' y v) = fundamentalGroupHom j y v at hn
  rw [hc, hr v, hn]
  apply eqv.injective
  change eqv (AbelianProPQuotient.mk p G (tameProjection M.toBase j y v)) =
    eqv (eqv.symm (AbelianProPQuotient.mk p (π₁ᵉᵗ(z)) (fundamentalGroupHom j y v)))
  rw [eqv.apply_symm_apply, tameCharacteristicPrimaryCompactificationEquiv_apply_mk,
    tameCompactificationProjection_apply_projection]


variable (R : Type) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
  {L k Ω F : Type} [Field L] [CharZero L]
  [Field k] [IsAlgClosed k] [Field Ω] [IsSepClosed Ω] [Field F] [Algebra k F]
  {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (O : C.Opens)
  (η : Spec (.of L) ⟶ Spec (.of R))
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  [IsIntegral (pullback c η)]
  [IsIntegral (pullback s (O.ι ≫ c))] [IsNormalIntegral (pullback s (O.ι ≫ c))]
  [IsLocallyNoetherian (pullback s (O.ι ≫ c))]

local notation "Xₛ" => pullback s (O.ι ≫ c)
local notation "b" => pullback.snd s (O.ι ≫ c)
local notation "kη" => pullback.fst c η
local notation "kₛ" => pullback.fst c s
local notation "y" => characteristicPrimaryGenericPoint Xₛ

omit [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
/-- The primary factor of the actual relative abelian lift specializes
through the native proper characteristic-primary comparison. -/
theorem exists_characteristicPrimarySpecialization_matches_relativeLift
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (M : CurveModel k F) [IsNormalIntegral M.C] (e : M.C ≅ pullback c s)
    (j : Xₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hSquare : b ≫ O.ι = (j ≫ e.hom) ≫ kₛ)
    {W : Scheme} [IsIntegral W]
    (a : W ⟶ (O : Scheme)) (jη : W ⟶ pullback c η) [IsOpenImmersion jη]
    (he : a ≫ O.ι = jη ≫ kη)
    (x : Spec (.of Ω) ⟶ W) (t : fiber (x ≫ a) ≅ fiber (y ≫ b)) :
    let G := π₁ᵗ(M.toBase, j, y)
    let yη := x ≫ jη
    let yₛ := y ≫ (j ≫ e.hom)
    ∀ (r : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ w, r (fundamentalGroupHom O.ι (y ≫ b) (fundamentalGroupHom b y w)) =
        AbelianProPQuotient.mk p G (tameProjection M.toBase j y w)) →
      ∃ t' : fiber (yη ≫ kη) ≅ fiber (yₛ ≫ kₛ),
        ∀ v, r (fundamentalGroupHom O.ι (y ≫ b)
            (continuousConjAut t (fundamentalGroupHom a x v))) =
          characteristicPrimarySpecialization R c s ι hs η jη x M e j p
            yη yₛ rfl (Category.assoc y j e.hom) t'
            (AbelianProPQuotient.mk p _ (tameProjection (pullback.snd c η) jη x v)) := by
  intro G yη yₛ r hr
  let j' := j ≫ e.hom
  have he' : (x ≫ a) ≫ O.ι = yη ≫ kη :=
    (Category.assoc x a O.ι).trans ((congrArg (x ≫ ·) he).trans (Category.assoc x jη kη).symm)
  have hs' : (y ≫ b) ≫ O.ι = yₛ ≫ kₛ :=
    (Category.assoc y b O.ι).trans ((congrArg (y ≫ ·) hSquare).trans (Category.assoc y j' kₛ).symm)
  let te := eqToIso (congrArg fiber he')
  let ts := eqToIso (congrArg fiber hs')
  let t₀ := (pullbackFiberIso O.ι (x ≫ a)).symm ≪≫
    Functor.isoWhiskerLeft (FiniteEtale.pullback O.ι) t ≪≫ pullbackFiberIso O.ι (y ≫ b)
  let T := te.symm ≪≫ t₀ ≪≫ ts
  let sp := properCompleteGeometricSpecializationHom R c s ι hs η yη yₛ T
  have hsp := properCompleteGeometricSpecializationHom_triangle R c s ι hs η yη yₛ T
  have hPath := apply_properSpecialization_of_relativeOpen O.ι a b jη j' kη kₛ he hSquare
    x y t r sp hsp
  have hClosed := relativeClosedPrimary_matches_proper_comparison
    M e b O.ι kₛ j hSquare p r hr
  let hback : yₛ ≫ e.inv = y ≫ j := by
    change (y ≫ (j ≫ e.hom)) ≫ e.inv = y ≫ j
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let new := pointedFundamentalGroupHom e.inv yₛ (y ≫ j) hback
  refine ⟨T, fun v => ?_⟩
  have h₁ := hPath v
  have h₂ := hClosed (sp (fundamentalGroupHom jη x v))
  have h₃ := characteristicPrimarySpecialization_apply_projection
    R c s ι hs η jη x M e j p yη yₛ rfl (Category.assoc y j e.hom) T v
  exact h₁.trans (h₂.trans h₃.symm)

omit [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
/-- The characteristic-primary coordinate of the full abelian
specialization is the native comparison, on all original representatives. -/
theorem exists_characteristicPrimarySpecialization_eq_abelianSpecialization_primary
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (M : CurveModel k F) [IsNormalIntegral M.C] (e : M.C ≅ pullback c s)
    (j : Xₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hSquare : b ≫ O.ι = (j ≫ e.hom) ≫ kₛ)
    {W : Scheme} [IsIntegral W]
    (a : W ⟶ (O : Scheme)) (jη : W ⟶ pullback c η) [IsOpenImmersion jη]
    (he : a ≫ O.ι = jη ≫ kη)
    (x : Spec (.of Ω) ⟶ W) (t : fiber (x ≫ a) ≅ fiber (y ≫ b)) :
    let G := π₁ᵗ(M.toBase, j, y)
    let B := TopologicalAbelianization G
    let _ : TotallyDisconnectedSpace B :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
        (Subgroup.isClosed_closedCommutator G)
    let yη := x ≫ jη
    let yₛ := y ≫ (j ≫ e.hom)
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* B)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) =
        TopologicalAbelianization.mk G (tameProjection M.toBase j y v)) →
      (∀ w, (primaryQuotientPair p B (r w)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) w)) →
      let f := TopologicalAbelianization.lift (r.comp α)
      ∃ t' : fiber (yη ≫ kη) ≅ fiber (yₛ ≫ kₛ),
        ∀ v : π₁ᵉᵗ(x),
          primaryQuotientMap p f (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) v) =
            characteristicPrimarySpecialization R c s ι hs η jη x M e j p
              yη yₛ rfl (Category.assoc y j e.hom) t'
              (AbelianProPQuotient.mk p _ (tameProjection (pullback.snd c η) jη x v)) := by
  intro G B hB yη yₛ α r rₚ hr hp f
  let : TotallyDisconnectedSpace B := hB
  have hClosed (v : π₁ᵉᵗ(y)) :
      rₚ (fundamentalGroupHom O.ι (y ≫ b) (fundamentalGroupHom b y v)) =
        AbelianProPQuotient.mk p G (tameProjection M.toBase j y v) :=
    (hp (fundamentalGroupHom b y v)).symm.trans
      (congrArg (fun w => (primaryQuotientPair p B w).1) (hr v))
  obtain ⟨T, hT⟩ := exists_characteristicPrimarySpecialization_matches_relativeLift
    R c O η s ι hs p M e j hSquare a jη he x t rₚ hClosed
  refine ⟨T, fun v => ?_⟩
  have he' := primaryQuotientMap_apply_mk p f (TopologicalAbelianization.mk (π₁ᵉᵗ(x)) v)
  change _ = (primaryQuotientPair p B (r (α v))).1 at he'
  exact he'.trans ((hp (α v)).trans (hT v))
end AnabelianGeometry.WeightFiltration
