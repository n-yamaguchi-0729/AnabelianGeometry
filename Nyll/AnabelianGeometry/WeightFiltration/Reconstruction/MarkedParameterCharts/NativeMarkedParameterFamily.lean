/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeMarkedParameterLiftAtPlace

/-! # Finite étale marked parameters with native point lifts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open EtaleFundamentalGroups IsLocalRing
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- All marked residue isomorphisms lift from the exact bounded equation rings
at a valuation satisfying the point-lifting property. -/
@[expose] def HasNativeMarkedParameterLifts
    (T S M N : Type) [CommRing T] [CommRing S]
    (parameter : (M ≃ N) → Type) [∀ τ, CommRing (parameter τ)]
    [∀ τ, Algebra S (parameter τ)]
    (ψ : T →+* S) {C D : Scheme}
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    (m : M → (Spec (.of T) ⟶ C)) (n : N → (Spec (.of T) ⟶ D))
    (hm : ∀ i, m i ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _) : Prop :=
    ∀ {A Q : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field Q]
      (η : S →+* A) (e : ResidueField A ≃+* Q) (τ : M ≃ N),
    let ρ : A →+* Q := e.toRingHom.comp (residue A)
    let bS := Spec.map (CommRingCat.ofHom ψ)
    let bA := Spec.map (CommRingCat.ofHom η)
    let s := Spec.map (CommRingCat.ofHom ρ)
    let cS := pullback.snd c bS
    let dS := pullback.snd d bS
    let cA := pullback.snd cS bA
    let dA := pullback.snd dS bA
    let mS (i : M) := baseChangeBoundarySection c bS (m i) (hm i)
    let nS (j : N) := baseChangeBoundarySection d bS (n j) (hn j)
    let hmS (i : M) : mS i ≫ cS = 𝟙 _ := baseChangeBoundarySection_snd c bS (m i) (hm i)
    let hnS (j : N) : nS j ≫ dS = 𝟙 _ := baseChangeBoundarySection_snd d bS (n j) (hn j)
    let mA (i : M) := baseChangeBoundarySection cS bA (mS i) (hmS i)
    let nA (j : N) := baseChangeBoundarySection dS bA (nS j) (hnS j)
    let hmA (i : M) : mA i ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cS bA (mS i) (hmS i)
    let hnA (j : N) : nA j ≫ dA = 𝟙 _ := baseChangeBoundarySection_snd dS bA (nS j) (hnS j)
    ∀ {U V : Scheme} (i : U ⟶ pullback cS bA) (j : V ⟶ pullback dS bA)
      [IsOpenImmersion i] [IsOpenImmersion j],
      (Set.range i)ᶜ = ⋃ l, Set.range (mA l) →
      (Set.range j)ᶜ = ⋃ l, Set.range (nA l) →
    ∀ (W : pullback s cA ≅ pullback s dA)
      (H : pullback s (i ≫ cA) ≅ pullback s (j ≫ dA)),
      W.hom ≫ pullback.fst s dA = pullback.fst s cA →
      H.hom ≫ coefficientModelMap s dA j = coefficientModelMap s cA i ≫ W.hom →
      (∀ l, chosenPlaceResidueSection s cA (mA l) (hmA l) ≫ W.hom =
        chosenPlaceResidueSection s dA (nA (τ l)) (hnA (τ l))) →
      (∀ u : parameter τ →+* Q,
        u.comp (algebraMap S (parameter τ)) = ρ.comp η →
        ∃ z : parameter τ →+* A,
          z.comp (algebraMap S (parameter τ)) = η ∧ ρ.comp z = u) →
      ∃ (I : U ≅ V) (_hI : I.hom ≫ (j ≫ dA) = i ≫ cA),
        H.hom ≫ pullback.snd s (j ≫ dA) = pullback.snd s (i ≫ cA) ≫ I.hom




/-- The finite-type parameter algebras for all matchings of the two given
splittings of the boundary. Each residue point lift realizes its marked
isomorphism on the actual native integral models. -/
structure NativeMarkedParameterFamily
    (E T S M N : Type) [Field E] [CommRing T] [CommRing S] [Algebra S E]
    (ψ : T →+* S) {C D : Scheme}
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    (m : M → (Spec (.of T) ⟶ C)) (n : N → (Spec (.of T) ⟶ D))
    (hm : ∀ i, m i ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _) where
  /-- The actual affine equation ring for each matching. -/
  parameter : (M ≃ N) → Type
  /-- The induced ring structures of the equation quotients. -/
  [ring : ∀ τ, CommRing (parameter τ)]
  /-- The scalar maps from the common coefficient stage. -/
  [algebra : ∀ τ, Algebra S (parameter τ)]
  /-- The affine equation ring is of finite type. -/
  finiteType : ∀ τ, Algebra.FiniteType S (parameter τ)
  /-- The geometric rigidity and finiteness give a finite generic fibre. -/
  genericFinite : ∀ τ, Module.Finite E (E ⊗[S] parameter τ)
  /-- The same equation ring has étale generic fibre. -/
  genericEtale : ∀ τ, Algebra.Etale E (E ⊗[S] parameter τ)
  /-- Lift an actual residue isomorphism matching the prescribed boundary
  sections using the point-lifting property at this very valuation. -/
  liftOpen : HasNativeMarkedParameterLifts T S M N parameter ψ c d m n hm hn

end AnabelianGeometry.WeightFiltration
