module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.NativeCyclicCoverFiniteFiber
public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicCoverGlobalLabels
public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverProjectiveLabels

/-! # One native boundary matching for the split cyclic covers -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField AnabelianGeometry.ProjectiveLine
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

/-- The character on the original pointed quotient determines how every
native deck element scales the root in the given function-field chart. -/
theorem cyclicFunctionFieldDeck_scales_of_quotient
    {κ F G : Type} {Γ : Type*} [Field κ] [Field F] [Field G] [Algebra F G] [Algebra κ G]
    [Group Γ] (n : ℕ) (C : RatFunc κ ≃ₐ[κ] G)
    (q : Γ →* Gal(G/F)) (hq : Function.Surjective q)
    (D : Gal(G/F) ≃* rootsOfUnity n κ) (χ : Γ → rootsOfUnity n κ)
    (hD : ∀ γ, D (q γ) = χ γ)
    (hχ : ∀ γ,
      C.symm (q γ (C RatFunc.X)) =
        algebraMap κ (RatFunc κ) (χ γ).val * RatFunc.X) :
    ∀ δ, δ (C RatFunc.X) = algebraMap κ G (D δ).val * C RatFunc.X := by
  intro δ
  obtain ⟨γ, rfl⟩ := hq δ
  have h := congrArg C (hχ γ)
  rw [C.apply_symm_apply, map_mul, C.commutes] at h
  rw [hD]
  exact h

/-- The actual deck and place comparison over a single paired base cusp.
The two cover coordinates are fixed for the entire boundary. -/
structure CyclicNativeFiberMatching
    {κ F₁ F₂ G₁ G₂ : Type} [Field κ] [Field F₁] [Field F₂] [Field G₁] [Field G₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ G₁] [Algebra κ G₂] [Algebra F₁ G₁] [Algebra F₂ G₂]
    [IsScalarTower κ F₁ G₁] [IsScalarTower κ F₂ G₂]
    [FiniteDimensional F₁ G₁] [FiniteDimensional F₂ G₂] [IsGalois F₁ G₁] [IsGalois F₂ G₂]
    (m u : ℕ) (z₁ : G₁) (z₂ : G₂) (v₁ : Place κ F₁) (v₂ : Place κ F₂) where
  /-- The original first cover's deck character. -/
  sourceDeck : Gal(G₁/F₁) ≃* rootsOfUnity m κ
  /-- The original second cover's deck character. -/
  targetDeck : Gal(G₂/F₂) ≃* rootsOfUnity m κ
  /-- The comparison of the original deck groups. -/
  deckMatching : Gal(G₁/F₁) ≃* Gal(G₂/F₂)
  /-- The actual comparison of the two extending-place fibers. -/
  placeMatching : Place.galoisPlaceFiber (L := G₁) v₁ ≃ Place.galoisPlaceFiber (L := G₂) v₂
  /-- Source deck elements scale the fixed source root by their character. -/
  sourceRoot : ∀ δ, δ z₁ = algebraMap κ G₁ (sourceDeck δ).val * z₁
  /-- Target deck elements scale the fixed target root by their character. -/
  targetRoot : ∀ δ, δ z₂ = algebraMap κ G₂ (targetDeck δ).val * z₂
  /-- The same residue exponent controls the deck comparison. -/
  deckPower : ∀ δ, targetDeck (deckMatching δ) = sourceDeck δ ^ u
  /-- The original extending-place comparison intertwines the native deck groups. -/
  placeEquivariant : ∀ δ w, placeMatching (δ • w) = deckMatching δ • placeMatching w

/-- A native quotient comparison gives the same extending-place matching
using its root coordinates. The chosen place equivalence is retained literally. -/
def CyclicNativeFiberMatching.ofPointedQuotients
    {κ F₁ F₂ G₁ G₂ : Type} {Γ₁ Γ₂ : Type*} [Field κ] [Field F₁] [Field F₂] [Field G₁] [Field G₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ G₁] [Algebra κ G₂] [Algebra F₁ G₁] [Algebra F₂ G₂]
    [IsScalarTower κ F₁ G₁] [IsScalarTower κ F₂ G₂]
    [FiniteDimensional F₁ G₁] [FiniteDimensional F₂ G₂] [IsGalois F₁ G₁] [IsGalois F₂ G₂]
    [Group Γ₁] [Group Γ₂] (m u : ℕ)
    (C₁ : RatFunc κ ≃ₐ[κ] G₁) (C₂ : RatFunc κ ≃ₐ[κ] G₂)
    (v₁ : Place κ F₁) (v₂ : Place κ F₂)
    (q₁ : Γ₁ →* Gal(G₁/F₁)) (q₂ : Γ₂ →* Gal(G₂/F₂))
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂)
    (D₁ : Gal(G₁/F₁) ≃* rootsOfUnity m κ) (D₂ : Gal(G₂/F₂) ≃* rootsOfUnity m κ)
    (χ₁ : Γ₁ → rootsOfUnity m κ) (χ₂ : Γ₂ → rootsOfUnity m κ)
    (hD₁ : ∀ γ, D₁ (q₁ γ) = χ₁ γ) (hD₂ : ∀ γ, D₂ (q₂ γ) = χ₂ γ)
    (hχ₁ : ∀ γ, C₁.symm (q₁ γ (C₁ RatFunc.X)) =
      algebraMap κ (RatFunc κ) (χ₁ γ).val * RatFunc.X)
    (hχ₂ : ∀ γ, C₂.symm (q₂ γ (C₂ RatFunc.X)) =
      algebraMap κ (RatFunc κ) (χ₂ γ).val * RatFunc.X)
    (μ : Gal(G₁/F₁) ≃* Gal(G₂/F₂))
    (t : Place.galoisPlaceFiber (L := G₁) v₁ ≃ Place.galoisPlaceFiber (L := G₂) v₂)
    (hμ : ∀ δ, D₂ (μ δ) = D₁ δ ^ u)
    (ht : ∀ δ z, t (δ • z) = μ δ • t z) :
    CyclicNativeFiberMatching m u (C₁ RatFunc.X) (C₂ RatFunc.X) v₁ v₂ :=
  ⟨D₁, D₂, μ, t, cyclicFunctionFieldDeck_scales_of_quotient m C₁ q₁ hq₁ D₁ χ₁ hD₁ hχ₁,
    cyclicFunctionFieldDeck_scales_of_quotient m C₂ q₂ hq₂ D₂ χ₂ hD₂ hχ₂, hμ, ht⟩

/-- The original paired place fibers give one global equivalence of the
original projective cover labels, retaining its actual native place effect.
The finite labels also retain the exact input for cyclic Kummer recovery. -/
theorem exists_splitNativeCyclicLabelMatching
    (k L κ : Type) [Field k] [Field L] [Field κ] [IsAlgClosed κ]
    [Algebra k L] [Algebra L κ]
    {F₁ F₂ G₁ G₂ : Type} [Field F₁] [Field F₂] [Field G₁] [Field G₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ G₁] [Algebra κ G₂] [Algebra F₁ G₁] [Algebra F₂ G₂]
    [IsScalarTower κ F₁ G₁] [IsScalarTower κ F₂ G₂]
    [FiniteDimensional F₁ G₁] [FiniteDimensional F₂ G₂] [IsGalois F₁ G₁] [IsGalois F₂ G₂]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (m : ℕ+) [HasEnoughRootsOfUnity L (m : ℕ)] (u : ℕ)
    (c₁ : RatFunc κ ≃ₐ[κ] F₁) (c₂ : RatFunc κ ≃ₐ[κ] F₂)
    (C₁ : RatFunc κ ≃ₐ[κ] G₁) (C₂ : RatFunc κ ≃ₐ[κ] G₂)
    (hC₁ : ∀ z, C₁.symm (algebraMap F₁ G₁ (c₁ z)) = ratFuncPowerHom κ m m.pos z)
    (hC₂ : ∀ z, C₂.symm (algebraMap F₂ G₂ (c₂ z)) = ratFuncPowerHom κ m m.pos z)
    (S T : Finset (Projectivization L (L × L))) (E₁ E₂ : Finset L)
    (hInfS : (infinityPoint : Projectivization L (L × L)) ∈ S)
    (hInfT : (infinityPoint : Projectivization L (L × L)) ∈ T)
    (hS : ∀ r : L, affinePoint r ∈ S ↔ r ∈ E₁) (hT : ∀ r : L, affinePoint r ∈ T ↔ r ∈ E₂) :
    let I := {x : s // x ≠ b}
    let f₁ : I → L := fun d => algebraMap k L (crossRatio a.val b.val c.val d.val.val)
    let f₂ : I → L := fun d => algebraMap k L
      (crossRatio (τ a).val (τ b).val (τ c).val (τ d.val).val)
    let v₁ : I → Place κ F₁ := fun d =>
      Place.congrEquiv c₁.toRingEquiv c₁.commutes (placeOfPoint κ (algebraMap L κ (f₁ d)))
    let v₂ : I → Place κ F₂ := fun d =>
      Place.congrEquiv c₂.toRingEquiv c₂.commutes (placeOfPoint κ (algebraMap L κ (f₂ d)))
    ∀ (hmem₁ : ∀ i (z : L), z ^ (m : ℕ) = f₁ i → z ∈ E₁)
      (_hmem₂ : ∀ i (z : L), z ^ (m : ℕ) = f₂ i → z ∈ E₂)
      (_ : ∀ z : E₁, ∃ i, z.val ^ (m : ℕ) = f₁ i)
      (_ : ∀ z : E₂, ∃ i, z.val ^ (m : ℕ) = f₂ i)
      (r₁ r₂ : I → L)
      (_ : ∀ i, r₁ i ^ (m : ℕ) = f₁ i) (_ : ∀ i, r₂ i ^ (m : ℕ) = f₂ i)
      (M : ∀ i, CyclicNativeFiberMatching (m : ℕ) u (C₁ RatFunc.X) (C₂ RatFunc.X) (v₁ i) (v₂ i)),
      ∃ (H : E₁ ≃ E₂) (hE : ∀ z : L, z ^ (m : ℕ) = 1 → z ∈ E₁),
        (H ⟨1, hE 1 (one_pow _)⟩).val ^ (m : ℕ) = 1 ∧
        (∀ z : E₁, z.val ^ (m : ℕ) = 1 →
          (H z).val = z.val ^ u * (H ⟨1, hE 1 (one_pow _)⟩).val) ∧
        (∀ d : s, d ≠ b → ∃ z : E₁,
          z.val ^ (m : ℕ) = algebraMap k L (crossRatio a.val b.val c.val d.val) ∧
          (H z).val ^ (m : ℕ) = algebraMap k L
            (crossRatio (τ a).val (τ b).val (τ c).val (τ d).val)) ∧
        (∀ (i : I) (r : L) (hr : r ^ (m : ℕ) = f₁ i)
          (z : Place.galoisPlaceFiber (L := G₁) (v₁ i)),
          z.val = Place.congrEquiv C₁.toRingEquiv C₁.commutes (placeOfPoint κ (algebraMap L κ r)) →
          ((M i).placeMatching z).val = Place.congrEquiv C₂.toRingEquiv C₂.commutes
            (placeOfPoint κ (algebraMap L κ (H ⟨r, hmem₁ i r hr⟩).val))) ∧
        ∃ (τY : S ≃ T) (infty : S) (label : E₁ → S),
          infty.val = infinityPoint ∧ (τY infty).val = infinityPoint ∧
          (∀ x, (label x).val = affinePoint x.val) ∧
          ∀ x, (τY (label x)).val = affinePoint (H x).val := by
  intro I f₁ f₂ v₁ v₂ hmem₁ hmem₂ hroot₁ hroot₂ r₁ r₂ hr₁ hr₂ M
  have hf (i : I) := exists_nativeCyclicCover_finiteRootLabels m
    (f₁ i) (f₂ i) (r₁ i) (r₂ i) (hr₁ i) (hr₂ i) c₁ c₂ C₁ C₂ hC₁ hC₂
    (M i).sourceDeck (M i).targetDeck (M i).sourceRoot (M i).targetRoot
    (M i).deckMatching u (M i).deckPower (M i).placeMatching (M i).placeEquivariant
  choose f hfplace hfscale using hf
  let ref : I := ⟨c, hcb⟩
  have hreference (z o : {z : L // z ^ (m : ℕ) = f₁ ref})
      (hz : z.val ^ (m : ℕ) = 1) (ho : o.val = 1) :
      (f ref z).val = z.val ^ u * (f ref o).val := by
    have h : z.val * o.val = z.val := by rw [ho, mul_one]
    have hpow : (z.val * o.val) ^ (m : ℕ) = f₁ ref :=
      (congrArg (fun x : L => x ^ (m : ℕ)) h).trans z.property
    have hzo : (⟨z.val * o.val, hpow⟩ : {z : L // z ^ (m : ℕ) = f₁ ref}) = z := Subtype.ext h
    exact (congrArg (fun x => (f ref x).val) hzo).symm.trans (hfscale ref z.val hz o hpow)
  obtain ⟨H, o, hH, ho, hpower, hE, _, hdeck, hcover, _⟩ :=
    exists_rationalConfiguration_cyclicCoverLabels k L s t τ a b c hab hca hcb m u E₁ E₂
      hmem₁ hmem₂ hroot₁ hroot₂ (fun i => ⟨r₁ i, hr₁ i⟩) f hreference
  have hone : o = ⟨1, hE 1 (one_pow _)⟩ := Subtype.ext ho
  refine ⟨H, hE, hone ▸ hpower, fun z hz => hone ▸ hdeck z hz, hcover, ?_,
    exists_cyclicCover_projectiveLabelMatching S T E₁ E₂ hInfS hInfT hS hT H⟩
  intro i r hr z hz
  exact (hfplace i ⟨r, hr⟩ z hz).trans (congrArg (fun x : L =>
    Place.congrEquiv C₂.toRingEquiv C₂.commutes (placeOfPoint κ (algebraMap L κ x)))
      (hH i r hr).symm)

/-- Every original projective cover label is the infinite label or a finite
root with the original native place transport. The finite case includes the
zero label and retains the same target coordinate there. -/
theorem cyclicCover_projectiveLabel_exhaustive_nativePlace
    {L κ I F₁ F₂ G₁ G₂ : Type} [Field L] [Field κ] [Algebra L κ]
    [Field F₁] [Field F₂] [Field G₁] [Field G₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ G₁] [Algebra κ G₂]
    [Algebra F₁ G₁] [Algebra F₂ G₂] [IsScalarTower κ F₁ G₁] [IsScalarTower κ F₂ G₂]
    [FiniteDimensional F₁ G₁] [FiniteDimensional F₂ G₂] [IsGalois F₁ G₁] [IsGalois F₂ G₂]
    (m u : ℕ) (f₁ : I → L) (v₁ : I → Place κ F₁) (v₂ : I → Place κ F₂)
    (C₁ : RatFunc κ ≃ₐ[κ] G₁) (C₂ : RatFunc κ ≃ₐ[κ] G₂)
    (M : ∀ i, CyclicNativeFiberMatching m u (C₁ RatFunc.X) (C₂ RatFunc.X) (v₁ i) (v₂ i))
    (S T : Finset (Projectivization L (L × L))) (E₁ E₂ : Finset L)
    (H : E₁ ≃ E₂) (τY : S ≃ T) (infty : S) (label : E₁ → S)
    (hiS : infty.val = infinityPoint) (hiT : (τY infty).val = infinityPoint)
    (hsrc : ∀ x, (label x).val = affinePoint x.val)
    (htgt : ∀ x, (τY (label x)).val = affinePoint (H x).val)
    (hS : ∀ r : L, affinePoint r ∈ S ↔ r ∈ E₁)
    (hroot : ∀ z : E₁, ∃ i, z.val ^ m = f₁ i) :
    let sPlace := fun r : L =>
      Place.congrEquiv C₁.toRingEquiv C₁.commutes (placeOfPoint κ (algebraMap L κ r))
    let tPlace := fun r : L =>
      Place.congrEquiv C₂.toRingEquiv C₂.commutes (placeOfPoint κ (algebraMap L κ r))
    (∀ (i : I) (z : E₁), z.val ^ m = f₁ i →
      ∀ w : Place.galoisPlaceFiber (L := G₁) (v₁ i),
        w.val = sPlace z.val → ((M i).placeMatching w).val = tPlace (H z).val) →
    ∀ a : S, (a = infty ∧ (τY a).val = infinityPoint) ∨
      ∃ (z : E₁) (i : I), z.val ^ m = f₁ i ∧
        a = label z ∧ a.val = affinePoint z.val ∧ (τY a).val = affinePoint (H z).val ∧
        (a.val = affinePoint 0 ↔ z.val = 0) ∧
        ∀ w : Place.galoisPlaceFiber (L := G₁) (v₁ i),
          w.val = sPlace z.val → ((M i).placeMatching w).val = tPlace (H z).val := by
  intro sPlace tPlace hplace a
  rcases eq_infinityPoint_or_exists_affinePoint a.val with ha | ⟨r, hr⟩
  · have h : a = infty := Subtype.ext (ha.trans hiS.symm)
    exact Or.inl ⟨h, h.symm ▸ hiT⟩
  · let z : E₁ := ⟨r, (hS r).mp (hr ▸ a.property)⟩
    have ha : a = label z := Subtype.ext (hr.trans (hsrc z).symm)
    obtain ⟨i, hi⟩ := hroot z
    refine Or.inr ⟨z, i, hi, ha, hr, ha.symm ▸ htgt z, ?_, hplace i z hi⟩
    exact ⟨fun h => affinePoint_injective (hr.symm.trans h), fun h =>
      hr.trans (congrArg affinePoint h)⟩

end AnabelianGeometry.KummerTheory
