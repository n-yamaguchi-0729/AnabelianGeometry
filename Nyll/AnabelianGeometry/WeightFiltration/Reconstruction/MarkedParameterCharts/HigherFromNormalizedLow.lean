/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.CommonNormalizedLowCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaActualGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonHigherMarkedEquationPoleBases

/-! # Higher pole bases for the equations on normalized charts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open AlgebraicGeometry.RelPicard.LFP.StageTransport

namespace AnabelianGeometry.WeightFiltration

/-- Apply the common higher-basis theorem to both actual equation families
for every compatible marking, using the already chosen low chart model.
The resulting coefficient bounds apply to those very equations. -/
theorem exists_common_higherCharts_from_normalizedLow
    (E : Type) [Field E] {T : Type} [CommRing T]
    (S : Subalgebra ℤ E) (hS : S.FG) [IsFractionRing S E] [Algebra T S]
    {M N : Type} [Finite (M ≃ N)] (m : M) (n : ℕ) (hn : n ≠ 0)
    (X : MarkedDeltaLowIndex N → Scheme)
    (c : ∀ p, X p ⟶ Spec (.of T))
    [∀ p, IsProper (c p)] [∀ p, SmoothOfRelativeDimension 1 (c p)]
    [∀ p, GeometricallyIntegral (c p)]
    (s : ∀ p, Spec (.of T) ⟶ X p) (hs : ∀ p, s p ≫ c p = 𝟙 _)
    (low : ∀ p, NormalizedLowChart (S := S) (c p) (s p) (hs p) n)
    (hNonempty : ∀ p,
      let b := specMap T S
      let cS := pullback.snd (c p) b
      let sS := markedSectionAfterBaseChange (S := S) (c p) (s p) (hs p)
      let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
      Nonempty (markedSectionAfterBaseChange (S := E) cS sS hsS).ker.supportComplement) :
    let P := MarkedDeltaEquationSide M N
    let b := specMap T S
    let XS (p : MarkedDeltaLowIndex N) := pullback (c p) b
    let cS (p : MarkedDeltaLowIndex N) := pullback.snd (c p) b
    let sS (p : MarkedDeltaLowIndex N) := markedSectionAfterBaseChange (S := S) (c p) (s p) (hs p)
    let hsS (p : MarkedDeltaLowIndex N) : sS p ≫ cS p = 𝟙 _ := pullback.lift_snd _ _ _
    let I (p : MarkedDeltaLowIndex N) := Fin (low p).rank
    let H (p : MarkedDeltaLowIndex N) := markedPoleIdeal (S := S) (c p) (s p) (hs p) n
    let A (p : MarkedDeltaLowIndex N) : Type := Γ(XS p, (H p).supportComplement)
    let : ∀ p, CommRing (A p) := fun p =>
      inferInstanceAs (CommRing Γ(XS p, (H p).supportComplement))
    let : ∀ p, Algebra S (A p) := fun p => algebraOfHom (cS p) (H p).supportComplement
    let a (p : MarkedDeltaLowIndex N) (i : I p) : A p :=
      markedPoleSectionFunction (H p) (low p).invertible ((low p).basis i)
    let r (p : MarkedDeltaLowIndex N) : Finset (MvPolynomial (I p) S) := (low p).relations
    let side (p : P) := markedDeltaEquationSide_chart m p
    let Y (p : P) := XS (side p)
    let d (p : P) := cS (side p)
    let σ (p : P) := sS (side p)
    let hσ (p : P) := hsS (side p)
    let : ∀ p : P, IsProper (d p) := fun p =>
      inferInstanceAs (IsProper (pullback.snd (c (side p)) b))
    let : ∀ p : P, SmoothOfRelativeDimension 1 (d p) := fun p =>
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd (c (side p)) b))
    let : ∀ p : P, GeometricallyIntegral (d p) := fun p =>
      inferInstanceAs (GeometricallyIntegral (pullback.snd (c (side p)) b))
    let Eqs := markedDeltaEquationSide_indices m I r
    let Vars := markedDeltaEquationSide_variables m I
    let Ω (p : P) := (H (side p)).supportComplement
    let : ∀ p, Finite (Eqs p) := fun p => by
      cases p <;> dsimp [Eqs, markedDeltaEquationSide_indices, I] <;> infer_instance
    let : ∀ p : P,
      Nonempty (markedSectionAfterBaseChange (S := E) (d p) (σ p) (hσ p)).ker.supportComplement :=
      fun p => hNonempty (side p)
    let hOpen (p : P) : Ω p = (σ p).ker.supportComplement := by
      change (((σ p).ker ^ n).support).compl = (σ p).ker.support.compl
      rw [Scheme.IdealSheafData.support_pow _ n hn]
    type_of% (exists_common_fg_normalizedPoleBases_for_equations E S hS Y d σ hσ
      Eqs Vars Ω hOpen (markedDeltaEquationSide_polynomials m I A a r)) :=
  by
    intro P b XS cS sS hsS I H A ringA algA a r side Y d σ hσ proper smooth integral Eqs Vars Ω
      finiteEq nonempty hOpen
    exact exists_common_fg_normalizedPoleBases_for_equations E S hS Y d σ hσ
      Eqs Vars Ω hOpen (markedDeltaEquationSide_polynomials m I A a r)

/-- Compare the actual higher coefficient chart of the iterated scalar
extension to the actual generator chart of the direct scalar extension. -/
theorem exists_iteratedHigherToLowChartAlgEquiv
    {T S Q : Type} [CommRing T] [CommRing S] [CommRing Q]
    [Algebra T S] [Algebra T Q] [Algebra S Q] [IsScalarTower T S Q]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    let bS := specMap T S
    let bQ := specMap T Q
    let dS := specMap S Q
    let XS := pullback c bS
    let XQ := pullback c bQ
    let cS := pullback.snd c bS
    let cQ := pullback.snd c bQ
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let XI := pullback cS dS
    let cI := pullback.snd cS dS
    let UQ := (markedPoleIdeal (S := Q) c s hs n).supportComplement
    let US := (markedPoleIdeal (S := S) c s hs n).supportComplement
    let UI := (markedPoleIdeal (S := Q) cS sS hsS m).supportComplement
    let _ : Algebra Q Γ(XI, UI) := algebraOfHom cI UI
    let _ : Algebra Q Γ(XQ, UQ) := algebraOfHom cQ UQ
    ∀ (φ : XQ ⟶ XS) (hφ : IsPullback φ cQ cS dS) (_hOpen : UQ = φ ⁻¹ᵁ US),
      ∃ hI : hφ.isoPullback.hom ⁻¹ᵁ UI = UQ,
        ∃ e : Γ(XI, UI) ≃ₐ[Q] Γ(XQ, UQ),
          ∀ t, e t = hφ.isoPullback.hom.appLE UI UQ hI.ge t := by
  intro bS bQ dS XS XQ cS cQ sS hsS XI cI UQ US UI algI algQ φ hφ hOpen
  let α := hφ.isoPullback.hom
  let π := pullback.fst cS dS
  have hπ : α ≫ π = φ := hφ.isoPullback_hom_fst
  have hBase : α ≫ cI = cQ := hφ.isoPullback_hom_snd
  have hPow : (sS.ker ^ m).supportComplement = US := by
    change (sS.ker ^ m).support.compl = (sS.ker ^ n).support.compl
    rw [Scheme.IdealSheafData.support_pow _ m hm, Scheme.IdealSheafData.support_pow _ n hn]
  let : IsSeparated cS := inferInstanceAs (IsSeparated (pullback.snd c bS))
  have hHi : UI = π ⁻¹ᵁ US := by
    rw [← hPow]
    exact (markedPoleComplement_preimage (S := Q) cS sS hsS m).symm
  have hI : α ⁻¹ᵁ UI = UQ := by
    rw [hHi, hOpen]
    apply SetLike.coe_injective
    ext x
    change (α ≫ π) x ∈ US ↔ φ x ∈ US
    rw [congrArg (fun g : XQ ⟶ XS => g x) hπ]
  exact ⟨hI, exists_transportAlgEquiv α hI cI cQ hBase⟩

/-- Nonemptiness of the direct low chart implies nonemptiness of the
actual iterated pole complement used to choose the higher basis. -/
theorem iteratedPoleComplement_nonempty
    {T S Q : Type} [CommRing T] [CommRing S] [CommRing Q]
    [Algebra T S] [Algebra T Q] [Algebra S Q] [IsScalarTower T S Q]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ) (hn : n ≠ 0)
    (low : NormalizedLowChart (S := S) c s hs n)
    [Nonempty (markedPoleIdeal (S := Q) c s hs n).supportComplement] :
    let cS := pullback.snd c (specMap T S)
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    Nonempty (markedSectionAfterBaseChange (S := Q) cS sS hsS).ker.supportComplement := by
  intro cS sS hsS
  obtain ⟨φ, hφ, _, hOpen, _, _, _⟩ := low.specialise Q
  obtain ⟨hI, _, _⟩ := exists_iteratedHigherToLowChartAlgEquiv c s hs n 1 hn one_ne_zero
    φ hφ hOpen
  obtain ⟨z⟩ := (inferInstance : Nonempty (markedPoleIdeal (S := Q) c s hs n).supportComplement)
  refine ⟨⟨hφ.isoPullback.hom z.val, ?_⟩⟩
  have hz : z.val ∈ (hφ.isoPullback.hom ⁻¹ᵁ
      (markedPoleIdeal (S := Q) cS sS hsS 1).supportComplement) := by
    rw [hI]
    exact z.property
  change hφ.isoPullback.hom z.val ∈
    (markedPoleIdeal (S := Q) cS sS hsS 1).supportComplement at hz
  simpa only [markedPoleIdeal, pow_one] using hz

/-- The canonical maps from two direct scalar extensions to their iterated
extensions commute with the prescribed scalar transition. -/
theorem iteratedHigherComparison_coherent
    {X B R Q XR XQ : Scheme} (c : X ⟶ B) (br : R ⟶ B) (bq : Q ⟶ B) (b : Q ⟶ R)
    (φR : XR ⟶ X) (φQ : XQ ⟶ X) (cR : XR ⟶ R) (cQ : XQ ⟶ Q)
    (hR : IsPullback φR cR c br) (hQ : IsPullback φQ cQ c bq)
    (θ : XQ ⟶ XR) (hθ₁ : θ ≫ φR = φQ) (hθ₂ : θ ≫ cR = cQ ≫ b)
    (η : pullback c bq ⟶ pullback c br)
    (hη₁ : η ≫ pullback.fst c br = pullback.fst c bq)
    (hη₂ : η ≫ pullback.snd c br = pullback.snd c bq ≫ b) :
    hQ.isoPullback.hom ≫ η = θ ≫ hR.isoPullback.hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, hη₁, hQ.isoPullback_hom_fst,
      Category.assoc, hR.isoPullback_hom_fst, hθ₁]
  · rw [Category.assoc, hη₂, ← Category.assoc, hQ.isoPullback_hom_snd,
      Category.assoc, hR.isoPullback_hom_snd, hθ₂]

/-- Comparison of the higher and low chart scalar maps. For the actual
iterated pullbacks the equality of scheme maps is obtained from the two
pullback projections. -/
theorem higherOnLow_appLE_comp
    {HR HQ LR LQ : Scheme}
    (αR : LR ⟶ HR) (αQ : LQ ⟶ HQ) (η : HQ ⟶ HR) (θ : LQ ⟶ LR)
    (hComm : αQ ≫ η = θ ≫ αR)
    (UR : HR.Opens) (UQ : HQ.Opens) (VR : LR.Opens) (VQ : LQ.Opens)
    (hη : UQ ≤ η ⁻¹ᵁ UR) (hθ : VQ ≤ θ ⁻¹ᵁ VR)
    (hR : VR ≤ αR ⁻¹ᵁ UR) (hQ : VQ ≤ αQ ⁻¹ᵁ UQ) (z : Γ(HR, UR)) :
    αQ.appLE UQ VQ hQ (η.appLE UR UQ hη z) =
      θ.appLE VR VQ hθ (αR.appLE UR VR hR z) := by
  let hleft := hQ.trans ((TopologicalSpace.Opens.map αQ.base).map (homOfLE hη)).le
  let hright := hθ.trans ((TopologicalSpace.Opens.map θ.base).map (homOfLE hR)).le
  have hMap : η.appLE UR UQ hη ≫ αQ.appLE UQ VQ hQ =
      αR.appLE UR VR hR ≫ θ.appLE VR VQ hθ :=
    (Scheme.Hom.appLE_comp_appLE αQ η UR UQ VQ hη hQ).trans
      ((Scheme.Hom.appLE_congr_hom hComm UR VQ hleft hright).trans
        (Scheme.Hom.appLE_comp_appLE θ αR UR VR VQ hR hθ).symm)
  exact congrArg (fun f : Γ(HR, UR) ⟶ Γ(LQ, VQ) => f z) hMap

/-- The same higher normalized functions may be used in the direct low
chart over the common coefficient ring and every further scalar fibre.
Both transport equivalences use the canonical iterated pullback maps. -/
theorem exists_higherFunctions_onDirectLowCharts
    {T S R Q : Type} [CommRing T] [CommRing S] [CommRing R] [CommRing Q]
    [Algebra T S] [Algebra T R] [Algebra T Q] [Algebra S R] [Algebra S Q] [Algebra R Q]
    [IsScalarTower T S R] [IsScalarTower T S Q] [IsScalarTower S R Q]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    let bS := specMap T S
    let bR := specMap T R
    let bQ := specMap T Q
    let dR := specMap S R
    let dQ := specMap S Q
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cQ := pullback.snd c bQ
    let cIR := pullback.snd cS dR
    let cIQ := pullback.snd cS dQ
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let LR := (markedPoleIdeal (S := R) c s hs n).supportComplement
    let LQ := (markedPoleIdeal (S := Q) c s hs n).supportComplement
    let US := (markedPoleIdeal (S := S) c s hs n).supportComplement
    let HR := (markedPoleIdeal (S := R) cS sS hsS m).supportComplement
    let HQ := (markedPoleIdeal (S := Q) cS sS hsS m).supportComplement
    let _ : Algebra R Γ(pullback cS dR, HR) := algebraOfHom cIR HR
    let _ : Algebra Q Γ(pullback cS dQ, HQ) := algebraOfHom cIQ HQ
    let _ : Algebra R Γ(pullback c bR, LR) := algebraOfHom cR LR
    let _ : Algebra Q Γ(pullback c bQ, LQ) := algebraOfHom cQ LQ
    ∀ (φR : pullback c bR ⟶ pullback c bS) (φQ : pullback c bQ ⟶ pullback c bS)
      (hR : IsPullback φR cR cS dR) (_hQ : IsPullback φQ cQ cS dQ)
      (_lQ : LQ = φQ ⁻¹ᵁ US)
      (hIR : hR.isoPullback.hom ⁻¹ᵁ HR = LR)
      (eR : Γ(pullback cS dR, HR) ≃ₐ[R] Γ(pullback c bR, LR))
      (_heR : ∀ z, eR z = hR.isoPullback.hom.appLE HR LR hIR.ge z)
      (θ : pullback c bQ ⟶ pullback c bR) (η : pullback cS dQ ⟶ pullback cS dR)
      (_hθ₁ : θ ≫ φR = φQ) (_hθ₂ : θ ≫ cR = cQ ≫ specMap R Q)
      (_hη₁ : η ≫ pullback.fst cS dR = pullback.fst cS dQ)
      (_hη₂ : η ≫ cIR = cIQ ≫ specMap R Q)
      (hθ : LQ ≤ θ ⁻¹ᵁ LR) (hη : HQ ≤ η ⁻¹ᵁ HR),
      ∃ eQ : Γ(pullback cS dQ, HQ) ≃ₐ[Q] Γ(pullback c bQ, LQ),
        ∀ z, eQ (η.appLE HR HQ hη z) = θ.appLE LR LQ hθ (eR z) := by
  intro bS bR bQ dR dQ cS cR cQ cIR cIQ sS hsS LR LQ US HR HQ algIR algIQ algLR algLQ
    φR φQ hR hQ lQ hIR eR heR θ η hθ₁ hθ₂ hη₁ hη₂ hθ hη
  obtain ⟨hIQ, eQ, heQ⟩ := exists_iteratedHigherToLowChartAlgEquiv
    c s hs n m hn hm φQ hQ lQ
  have hComm := iteratedHigherComparison_coherent cS dR dQ (specMap R Q)
    φR φQ cR cQ hR hQ θ hθ₁ hθ₂ η hη₁ hη₂
  refine ⟨eQ, fun z => ?_⟩
  rw [heQ, heR]
  exact higherOnLow_appLE_comp _ _ η θ hComm HR HQ LR LQ hη hθ hIR.ge hIQ.ge z

/-- Move the actual higher-basis coefficient bound to the direct scalar
chart using the same comparison that transports the normalized functions. -/
theorem higherEquationCoefficient_span_onDirectChart
    {K H B V I E : Type} [Field K] [CommRing H] [CommRing B] [Algebra K H] [Algebra K B]
    (e : H ≃ₐ[K] B) (high : I → H) (low : I → B) (hFamily : e ∘ high = low)
    (equations : E → MvPolynomial V H) (target : E → (V →₀ ℕ) → B)
    (hTarget : ∀ i d, e ((equations i).coeff d) = target i d)
    (hSpan : ∀ i d, (equations i).coeff d ∈ Submodule.span K (Set.range high)) :
    ∀ i d, target i d ∈ Submodule.span K (Set.range low) := by
  intro i d
  have h : e ((equations i).coeff d) ∈ (Submodule.span K (Set.range high)).map e.toLinearMap :=
    Submodule.mem_map_of_mem (hSpan i d)
  rw [Submodule.map_span, ← Set.range_comp] at h
  change e ((equations i).coeff d) ∈ Submodule.span K (Set.range (e ∘ high)) at h
  simpa only [hTarget i d, hFamily] using h

end AnabelianGeometry.WeightFiltration
