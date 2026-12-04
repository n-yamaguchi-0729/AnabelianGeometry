/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConnectedFibreDeckQuotient
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ProperSpecialization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization

/-! # Injectivity of cyclic H¹ pullback to a marked geometric fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Cohomology

universe u

/-- Finite constant classes are detected on the original geometric fibre
if every Galois cover of a degree dividing the coefficient cardinality
retains a connected fibre. -/
theorem constantFiniteH1Pullback_injective_of_connectedGaloisPullbacks
    {X U : Scheme} [ConnectedSpace X] [ConnectedSpace U]
    (g : X ⟶ U) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (A : AddCommGrpCat) [Finite A]
    (hConn : ∀ (W : FiniteEtale U) [IsGalois W], Nat.card (Aut W) ∣ Nat.card A →
      IsConnected ((FiniteEtale.pullback g).obj W)) :
    Function.Injective (constantCohomologyPullback g A 1) := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  apply (injective_iff_map_eq_zero (constantCohomologyPullback g A 1)).mpr
  intro a ha
  let y := x ≫ g
  let f := FiniteEtale.fundamentalGroupHom g x
  let χ := h1Character A y a
  let D := χ.toMonoidHom.range
  let χD : Aut (FiniteEtale.fiber y) →ₜ* D :=
    ⟨χ.toMonoidHom.rangeRestrict, χ.continuous_toFun.subtype_mk _⟩
  let : Finite D := Finite.of_injective Subtype.val Subtype.val_injective
  obtain ⟨W, hW, w, e, hLabels⟩ := FiniteEtale.exists_galoisCover_quotient_mulEquiv
    y D χD χ.toMonoidHom.rangeRestrict_surjective
  let : IsGalois W := hW
  have hCard : Nat.card (Aut W) = Nat.card D :=
    Nat.card_congr (MulOpposite.opEquiv.trans e.toEquiv)
  have hdiv : Nat.card (Aut W) ∣ Nat.card A := by
    rw [hCard, ← Nat.card_congr (Multiplicative.toAdd : Multiplicative A ≃ A)]
    exact D.card_subgroup_dvd_card
  let : IsConnected ((FiniteEtale.pullback g).obj W) := hConn W hdiv
  let q := finiteEtaleGaloisCoverQuotientMonoidHom y W hW w
  have hs := finiteEtaleGaloisCoverQuotient_comp_fundamentalGroupHom_surjective g x W w
  have hz : χ.comp f = 1 :=
    (h1Character_schemePullback g A x a).trans (ha ▸
      (h1Character_eq_one_iff A x _).mpr rfl)
  apply (h1Character_eq_one_iff A y a).mp
  apply ContinuousMonoidHom.ext
  intro v
  obtain ⟨v', hv'⟩ := hs (q v)
  have hχ : χ (f v') = χ v := by
    have hcomp : χD (f v') = χD v := by
      change χD.toMonoidHom (f v') = χD.toMonoidHom v
      rw [← DFunLike.congr_fun hLabels (f v'), ← DFunLike.congr_fun hLabels v]
      exact congrArg e hv'
    exact congrArg Subtype.val hcomp
  exact hχ.symm.trans (DFunLike.congr_fun hz v')

/-- Positive-order cyclic classes of invertible order on a strict local
marked family are already detected by the literal geometric fibre. -/
theorem marked_constantCohomologyPullback_cyclic_injective
    (B : CommRingCat) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)]
    (O : X.Opens) [Nonempty O] (hO : (O : Set X) = (I.support : Set X)ᶜ)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : B))
    {K Ω : Type} [Field K] [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of K) ⟶ Spec B) [ConnectedSpace (pullback s (O.ι ≫ f) : Scheme)]
    (x : Spec (.of Ω) ⟶ pullback s (O.ι ≫ f)) :
    Function.Injective (constantCohomologyPullback
      (pullback.snd s (O.ι ≫ f)) (AddCommGrpCat.of (ZMod (n : ℕ))) 1) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  apply constantFiniteH1Pullback_injective_of_connectedGaloisPullbacks _ x
  intro W hW hD
  have hD' : Nat.card (Aut W) ∣ (n : ℕ) := by
    change Nat.card (Aut W) ∣ Nat.card (ZMod (n : ℕ)) at hD
    simpa only [Nat.card_eq_fintype_card, ZMod.card] using hD
  have hUnit : IsUnit ((Nat.card (Aut W) : ℕ) : B) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom B) hD') hn
  obtain ⟨Y, m, i, _, _, _, hSq, hOpen, _, hSmooth, _, hGeom, _⟩ :=
    Kummer.exists_smoothProper_compactification_of_galois_openCover B X f I O hO W hUnit
  let : IsOpenImmersion i := hOpen
  let : SmoothOfRelativeDimension 1 (m ≫ f) := hSmooth
  let : Smooth (m ≫ f) := SmoothOfRelativeDimension.smooth 1 (m ≫ f)
  let : GeometricallyConnected (m ≫ f) := hGeom
  exact FiniteEtale.isConnected_pullback_of_smoothCompactification f O.ι W m i hSq.w s

end EtaleFundamentalGroups.Cohomology
