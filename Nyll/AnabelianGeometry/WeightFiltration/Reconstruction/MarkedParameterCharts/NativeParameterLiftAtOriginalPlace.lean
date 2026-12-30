/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeMarkedParameterFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedResidueSections

/-! # Lifting the matched residue isomorphism -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- A compatible marked isomorphism on the closed fibre lifts to the original open models. -/
@[expose] def MarkedResidueOpenIsomorphismsLift
    {B S C D X Y : Scheme} (s : S ⟶ B)
    (c : C ⟶ B) (d : D ⟶ B) (j : X ⟶ C) (i : Y ⟶ D) : Prop :=
  let f := j ≫ c
  let g := i ≫ d
  let u : pullback s f ⟶ pullback s c := coefficientModelMap s c j
  let v : pullback s g ⟶ pullback s d := coefficientModelMap s d i
  ∀ (T : pullback s c ≅ pullback s d) (H : pullback s f ≅ pullback s g),
    u ≫ T.hom = H.hom ≫ v → T.hom ≫ pullback.fst s d = pullback.fst s c →
    ∃ (I : X ≅ Y) (_hI : I.hom ≫ g = f),
      H.hom ≫ pullback.snd s g = pullback.snd s f ≫ I.hom

/-- At a valuation with lifts for the chosen parameter points, any compatible
residue isomorphism itself lifts to the open integral models. -/
theorem NativeMarkedParameterFamily.openIsomorphismsLift
    {E T S M N A Q : Type} [Field E] [CommRing T] [CommRing S] [Algebra S E]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field Q]
    (ψ : T →+* S) {C D : Scheme}
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    (m : M → (Spec (.of T) ⟶ C)) (n : N → (Spec (.of T) ⟶ D))
    (hm : ∀ i, m i ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _)
    (F : NativeMarkedParameterFamily E T S M N ψ c d m n hm hn)
    (η : S →+* A) (e : ResidueField A ≃+* Q) :
    let _ : ∀ τ, CommRing (F.parameter τ) := F.ring
    let _ : ∀ τ, Algebra S (F.parameter τ) := F.algebra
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
    let _hmA (i : M) : mA i ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cS bA (mS i) (hmS i)
    let _hnA (j : N) : nA j ≫ dA = 𝟙 _ := baseChangeBoundarySection_snd dS bA (nS j) (hnS j)
    ∀ {U V : Scheme} (i : U ⟶ pullback cS bA) (j : V ⟶ pullback dS bA)
      [IsOpenImmersion i] [IsOpenImmersion j],
      (Set.range i)ᶜ = ⋃ l, Set.range (mA l) →
      (Set.range j)ᶜ = ⋃ l, Set.range (nA l) →
      (∀ z : Spec (.of A), Function.Injective (fun t => mA t z)) →
      (∀ z : Spec (.of A), Function.Injective (fun t => nA t z)) →
      (∀ (τ : M ≃ N) (u : F.parameter τ →+* Q),
        u.comp (algebraMap S (F.parameter τ)) = ρ.comp η →
        ∃ z : F.parameter τ →+* A, z.comp (algebraMap S (F.parameter τ)) = η ∧
          ρ.comp z = u) →
      MarkedResidueOpenIsomorphismsLift s cA dA i j := by
  intro ring algebra ρ bS bA s cS dS cA dA mS nS hmS hnS mA nA hmA hnA
    U V i j hi hj hM hN hiM hiN hLift W H hOpen hW
  obtain ⟨τ, hMatch⟩ :=
    exists_chosenPlaceResidueSection_matching s cA dA i j mA nA hmA hnA
      hiM hiN hM hN W H hW hOpen.symm
  exact F.liftOpen η e τ i j hM hN W H hW hOpen.symm hMatch (hLift τ)

end AnabelianGeometry.WeightFiltration
