/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.MixedAbelianMarkedCompactification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientProductPullback
public import Nyll.ProCGroups.Abelian.PrimaryQuotientFiniteImage

/-! # Compactifying the finite abelian quotient of the specified open group -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.ProC

namespace EtaleFundamentalGroups.Kummer

universe u v

/-- If the primary coordinate of the supplied abelian map factors through
the proper model, every finite quotient of that map has a pointed cover
with a smooth proper marked compactification. Its stabilizer is the
kernel of the specified finite quotient. -/
theorem exists_finiteAbelianQuotient_smoothProper_markedCompactification
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField B) p]
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)]
    (O : X.Opens) [Nonempty O] (hO : (O : Set X) = (I.support : Set X)ᶜ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ (O : Scheme))
    {A D : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [Finite D] [DiscreteTopology D]
    (r : π₁ᵉᵗ(x) →ₜ* A) (q : A →ₜ* D) (hq : Function.Surjective (q.comp r))
    (rₚ : π₁ᵉᵗ(x ≫ O.ι) →ₜ* (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A))
    (hp : ∀ g, (primaryQuotientPair p A (r g)).1 = rₚ (fundamentalGroupHom O.ι x g)) :
    ∃ (V : FiniteEtale (O : Scheme)) (_ : IsGalois V) (w : (fiber x).obj V)
      (Z : Scheme.{u}) (nZ : Z ⟶ X) (jZ : V.left ⟶ Z) (J : Z.IdealSheafData)
      (_ : IsIntegral Z),
      MulAction.stabilizer π₁ᵉᵗ(x) w = (q.comp r).ker ∧
      IsNormalIntegral Z ∧ IsFinite nZ ∧ IsPullback jZ V.hom nZ O.ι ∧
      IsOpenImmersion jZ ∧ Set.range jZ = (J.support : Set Z)ᶜ ∧
      SmoothOfRelativeDimension 1 (nZ ≫ f) ∧ IsProper (nZ ≫ f) ∧
      GeometricallyConnected (nZ ≫ f) ∧ IsFiniteEtale (J.subschemeι ≫ nZ ≫ f) := by
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let j := fundamentalGroupHom O.ι x
  obtain ⟨q₀, qₚ, hcop, hpair⟩ := exists_finitePrimaryPair_of_factorization p j r q rₚ hp
  let Dₚ := D ⧸ proCResidualCore (FiniteGroupClass.pGroup p) D
  let D₀ := D ⧸ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) D
  let : DiscreteTopology Dₚ := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology D₀ := QuotientGroup.discreteTopology (isOpen_discrete _)
  let e : D ≃* D₀ × Dₚ :=
    (primaryQuotientPairEquiv p D).toMulEquiv.trans MulEquiv.prodComm
  let a := q₀.prod (qₚ.comp j)
  have ha (g : π₁ᵉᵗ(x)) : a g = e (q (r g)) := (congrArg Prod.swap (hpair g)).symm
  have hA : Function.Surjective a := by
    intro t
    obtain ⟨v, rfl⟩ := e.surjective t
    obtain ⟨g, hg⟩ := hq v
    exact ⟨g, (ha g).trans (congrArg e hg)⟩
  have hker : a.ker = (q.comp r).ker := by
    ext g
    change a g = 1 ↔ q (r g) = 1
    rw [ha, ← map_one e]
    exact e.injective.eq_iff
  obtain ⟨Q, hQ, P, V, hV, w, hcard, ⟨hVprod⟩, hstab⟩ :=
    exists_galoisCover_of_open_and_proper_quotients O.ι x q₀ qₚ hA
  let : IsGalois Q := hQ
  let : IsGalois V := hV
  have hunit : IsUnit ((Nat.card (Aut Q) : ℕ) : B) := by
    rw [hcard]
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    intro hz
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop)
      ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField B) p _).mp hz)
  obtain ⟨Z, nZ, jZ, J, hZ, hNorm, hFin, hSquare, hOpen, hRange, hSmooth,
    hProper, hConn, hBd⟩ :=
    exists_smoothProper_markedCompactification_of_mixedProduct
      B X f I O hO Q hunit P V hVprod
  exact ⟨V, hV, w, Z, nZ, jZ, J, hZ, hstab.trans hker, hNorm, hFin, hSquare, hOpen,
    hRange, hSmooth, hProper, hConn, hBd⟩

end EtaleFundamentalGroups.Kummer
