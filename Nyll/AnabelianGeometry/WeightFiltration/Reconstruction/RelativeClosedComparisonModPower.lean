/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeAbelianModulusOpenNaturality
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.GeometricAbelianProjectionSquare

/-! # Comparing the actual relative specializations from a residue agreement modulo powers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- Equality of two classes is reflected by an isomorphism on the
underlying abelian groups, with the same exponent on both sides. -/
theorem powerQuotientEq_of_mulEquiv
    {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) (N : ℕ) (a b : A)
    (h : QuotientGroup.mk' (powMonoidHom (α := B) N).range (e a) =
      QuotientGroup.mk' (powMonoidHom (α := B) N).range (e b)) :
    QuotientGroup.mk' (powMonoidHom (α := A) N).range a =
      QuotientGroup.mk' (powMonoidHom (α := A) N).range b := by
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (QuotientGroup.mk'_eq_mk' _).mp h
  apply (QuotientGroup.mk'_eq_mk' _).mpr
  refine ⟨e.symm z ^ N, ⟨e.symm z, rfl⟩, ?_⟩
  change e a * z ^ N = e b at hz
  simpa only [map_mul, map_pow, e.symm_apply_apply] using congrArg e.symm hz

/-- Finiteness of the power quotient transports along the actual abelian
comparison equivalence. -/
theorem finite_powerQuotient_of_mulEquiv
    {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) (N : ℕ)
    [Finite (B ⧸ (powMonoidHom (α := B) N).range)] :
    Finite (A ⧸ (powMonoidHom (α := A) N).range) := by
  let P := (powMonoidHom (α := A) N).range
  let Q := (powMonoidHom (α := B) N).range
  have hPQ : P ≤ Q.comap e.toMonoidHom := by
    rintro _ ⟨z, rfl⟩
    exact ⟨e z, (map_pow e z N).symm⟩
  let F := QuotientGroup.map P Q e.toMonoidHom hPQ
  apply Finite.of_injective F
  intro x y h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective P x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P y
  exact powerQuotientEq_of_mulEquiv e N x y h

/-- Transfer the prime-field comparison along the literal fibre comparison
square. The representative formulas are the ones retained by the tame
specialization lifts and the actual residue kernel identifications. -/
theorem relativeClosedRepresentative_modPowers_of_residueSquare
    {S T U V X Y : Scheme} (J : S ⟶ U) (J' : T ⟶ V)
    (Fₛ : S ⟶ T) (Iₛ : U ⟶ V) (hSquare : J ≫ Iₛ = Fₛ ≫ J')
    (b : S ⟶ X) (b' : T ⟶ Y)
    {K L Ω Λ : Type} [Field K] [Field L] [Field Ω] [Field Λ]
    (x : Spec (.of K) ⟶ S) (y : Spec (.of L) ⟶ T)
    (u : Spec (.of Ω) ⟶ U) (v : Spec (.of Λ) ⟶ V)
    (tJ : fiber (x ≫ J) ≅ fiber u) (tJ' : fiber (y ≫ J') ≅ fiber v)
    (ts : fiber (x ≫ Fₛ) ≅ fiber y) (tI : fiber (u ≫ Iₛ) ≅ fiber v)
    {A B : Type 1} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    (N : ℕ) (Φs : A →ₜ* B)
    (r : π₁ᵉᵗ(x ≫ b) →ₜ* A) (r' : π₁ᵉᵗ(y ≫ b') →ₜ* B)
    (d : TopologicalAbelianization (Aut (fiber u)) →ₜ* A)
    (e : TopologicalAbelianization (Aut (fiber v)) →ₜ* B)
    (hd : ∀ z : π₁ᵉᵗ(x), d (geometricAbelianMap x u J tJ
      (TopologicalAbelianization.mk _ z)) = r (fundamentalGroupHom b x z))
    (he : ∀ z : π₁ᵉᵗ(y), e (geometricAbelianMap y v J' tJ'
      (TopologicalAbelianization.mk _ z)) = r' (fundamentalGroupHom b' y z))
    (hRes : ∀ w : TopologicalAbelianization (Aut (fiber u)),
      let q := QuotientGroup.mk' (powMonoidHom (α := B) N).range
      q (e (geometricAbelianMap u v Iₛ tI w)) = q (Φs (d w))) :
    ∀ z : π₁ᵉᵗ(x), let q := QuotientGroup.mk' (powMonoidHom (α := B) N).range
      q (r' (fundamentalGroupHom b' y (ts.conjAut (fundamentalGroupHom Fₛ x z)))) =
        q (Φs (r (fundamentalGroupHom b x z))) := by
  intro z q
  rw [← he, ← hd]
  change q (e (geometricAbelianMap y v J' tJ'
    (geometricAbelianMap x y Fₛ ts (TopologicalAbelianization.mk _ z)))) =
      q (Φs (d (geometricAbelianMap x u J tJ (TopologicalAbelianization.mk _ z))))
  rw [geometricAbelianMap_commuting_square J J' Fₛ Iₛ hSquare x y u v tJ tJ' ts tI]
  exact hRes _

/-- The comparison on the closed fibre need only agree modulo the modulus.
Apply relative naturality to the actual finite power quotient and use the
equivalence induced by the original pro-`p) specialization. -/
theorem relativeGenericAbelianMap_modPowers_of_closed_modPowers
    {X Y U V S T : Scheme} (a : U ⟶ X) (a' : V ⟶ Y) (b : S ⟶ X) (b' : T ⟶ Y)
    (fη : U ⟶ V) (fs : S ⟶ T) (F : X ⟶ Y)
    (hη : fη ≫ a' = a ≫ F) (hs : fs ≫ b' = b ≫ F)
    {Ω Λ E K : Type} [Field Ω] [Field Λ] [Field E] [Field K]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (u : Spec (.of E) ⟶ S) (v : Spec (.of K) ⟶ T)
    (tη : fiber (x ≫ fη) ≅ fiber y) (ts : fiber (u ≫ fs) ≅ fiber v)
    (t : fiber (x ≫ a) ≅ fiber (u ≫ b)) (t' : fiber (y ≫ a') ≅ fiber (v ≫ b'))
    {A B : Type 1} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B] [CompactSpace B]
    (p N : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N) [Finite (B ⧸ (powMonoidHom (α := B) N).range)]
    (Φs : A →ₜ* B)
    (hPrimeTo : Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom b u)))
    (r : π₁ᵉᵗ(u ≫ b) →ₜ* A) (r' : π₁ᵉᵗ(v ≫ b') →ₜ* B)
    (hClosed : ∀ z : π₁ᵉᵗ(u), let q := QuotientGroup.mk' (powMonoidHom (α := B) N).range
      q (r' (fundamentalGroupHom b' v (ts.conjAut (fundamentalGroupHom fs u z)))) =
        q (Φs (r (fundamentalGroupHom b u z)))) :
    let Xab := TopologicalAbelianization (Aut (fiber x))
    let Yab := TopologicalAbelianization (Aut (fiber y))
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let β := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
      (fundamentalGroupHom a' y)
    let sp := TopologicalAbelianization.lift (r.comp α)
    let sp' := TopologicalAbelianization.lift (r'.comp β)
    ∀ Φη : Xab ≃ₜ* Yab,
      Function.Surjective sp' →
      HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) sp'.toMonoidHom.ker →
      (∀ z : Xab, sp' (Φη z) = Φs (sp z)) →
      ∀ z : Xab, let q := QuotientGroup.mk' (powMonoidHom (α := Yab) N).range
      q (geometricAbelianMap x y fη tη z) = q (Φη z) := by
  intro Xab Yab α β sp sp' Φη hsp hker hComp
  let P := (powMonoidHom (α := B) N).range
  let Q := B ⧸ P
  let _ : IsClosed (P : Set B) := isClosed_powMonoidHom_range_of_compact B N
  let _ : T2Space Q := QuotientGroup.instT2Space (H := P)
  let q : B →ₜ* Q := ⟨QuotientGroup.mk' P, QuotientGroup.continuous_mk⟩
  let Pq := (powMonoidHom (α := Q) N).range
  let qq := QuotientGroup.mk' Pq
  let _ : Finite (Q ⧸ Pq) := Finite.of_surjective qq (QuotientGroup.mk'_surjective Pq)
  have hQpow (z : Q) : z ^ N = 1 := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective P z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩
  have hqq : Function.Injective qq := by
    intro c d h
    obtain ⟨w, ⟨z, rfl⟩, hw⟩ := (QuotientGroup.mk'_eq_mk' Pq).mp h
    simpa only [show powMonoidHom (α := Q) N z = z ^ N from rfl, hQpow z, mul_one] using hw
  have hRel := relativeAbelianSpecialization_modPowers_natural_of_openFamily
    a a' b b' fη fs F hη hs x y u v tη ts t t' p N hN
    (q.comp Φs) hPrimeTo r (q.comp r') (fun z => hClosed z)
  have hLift (w : Yab) :
      TopologicalAbelianization.lift ((q.comp r').comp β) w = q (sp' w) := by
    obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk (Aut (fiber y)) w
    rfl
  let _ : TotallyDisconnectedSpace Yab :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator (Aut (fiber y))) (Subgroup.isClosed_closedCommutator _)
  let Epow := quotientPowersContinuousMulEquiv sp' hsp hker hN
  intro z qη
  have hRelZ := hRel z
  change qq (TopologicalAbelianization.lift ((q.comp r').comp β)
    (geometricAbelianMap x y fη tη z)) = qq (q (Φs (sp z))) at hRelZ
  have hGeneric := (hLift (geometricAbelianMap x y fη tη z)).symm.trans (hqq hRelZ)
  apply Epow.injective
  exact (quotientPowersContinuousMulEquiv_apply_mk sp' hsp hker hN _).trans
    (hGeneric.trans ((congrArg q (hComp z).symm).trans
      (quotientPowersContinuousMulEquiv_apply_mk sp' hsp hker hN _).symm))

/-- Return the actual relative conclusion to the original geometric
abelianizations along the two aligned coefficient projections. -/
theorem originalGeometricAbelianMap_modPowers_of_liftedResidueComparison
    {X Y U V S T U₀ V₀ : Scheme}
    (a : U ⟶ X) (a' : V ⟶ Y) (b : S ⟶ X) (b' : T ⟶ Y)
    (fη : U ⟶ V) (fs : S ⟶ T) (F : X ⟶ Y)
    (hη : fη ≫ a' = a ≫ F) (hs : fs ≫ b' = b ≫ F)
    (P : U ⟶ U₀) (Q : V ⟶ V₀) (F₀ : U₀ ⟶ V₀) (h₀ : P ≫ F₀ = fη ≫ Q)
    {Ω Λ E K Ω₀ Λ₀ : Type}
    [Field Ω] [Field Λ] [Field E] [Field K] [Field Ω₀] [Field Λ₀]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (u : Spec (.of E) ⟶ S) (v : Spec (.of K) ⟶ T)
    (x₀ : Spec (.of Ω₀) ⟶ U₀) (y₀ : Spec (.of Λ₀) ⟶ V₀)
    (tη : fiber (x ≫ fη) ≅ fiber y) (ts : fiber (u ≫ fs) ≅ fiber v)
    (t : fiber (x ≫ a) ≅ fiber (u ≫ b)) (t' : fiber (y ≫ a') ≅ fiber (v ≫ b'))
    (tP : fiber (x ≫ P) ≅ fiber x₀) (tQ : fiber (y ≫ Q) ≅ fiber y₀)
    (t₀ : fiber (x₀ ≫ F₀) ≅ fiber y₀)
    {A B : Type 1} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B] [CompactSpace B]
    (p N : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N)
    (Φs : A →ₜ* B)
    (hPrimeTo : Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom b u)))
    (r : π₁ᵉᵗ(u ≫ b) →ₜ* A) (r' : π₁ᵉᵗ(v ≫ b') →ₜ* B)
    (hClosed : ∀ z : π₁ᵉᵗ(u), let q := QuotientGroup.mk' (powMonoidHom (α := B) N).range
      q (r' (fundamentalGroupHom b' v (ts.conjAut (fundamentalGroupHom fs u z)))) =
        q (Φs (r (fundamentalGroupHom b u z)))) :
    let Xab := TopologicalAbelianization (Aut (fiber x))
    let Yab := TopologicalAbelianization (Aut (fiber y))
    let Xab₀ := TopologicalAbelianization (Aut (fiber x₀))
    let Yab₀ := TopologicalAbelianization (Aut (fiber y₀))
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let β := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
      (fundamentalGroupHom a' y)
    let sp := TopologicalAbelianization.lift (r.comp α)
    let sp' := TopologicalAbelianization.lift (r'.comp β)
    ∀ (EP : Xab ≃ₜ* Xab₀) (EQ : Yab ≃ₜ* Yab₀),
      (∀ z, EP z = geometricAbelianMap x x₀ P tP z) →
      (∀ z, EQ z = geometricAbelianMap y y₀ Q tQ z) →
    ∀ (Φ₀ : Xab₀ ≃ₜ* Yab₀) [Finite (Yab₀ ⧸ (powMonoidHom (α := Yab₀) N).range)],
      Function.Surjective sp' →
      HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) sp'.toMonoidHom.ker →
      (∀ z : Xab, sp' (EQ.symm (Φ₀ (EP z))) = Φs (sp z)) →
      ∀ z : Xab₀, let q := QuotientGroup.mk' (powMonoidHom (α := Yab₀) N).range
      q (geometricAbelianMap x₀ y₀ F₀ t₀ z) = q (Φ₀ z) := by
  intro Xab Yab Xab₀ Yab₀ α β sp sp' EP EQ hEP hEQ Φ₀ hFinite hsp hker hComp
  let _ : Finite (Yab ⧸ (powMonoidHom (α := Yab) N).range) :=
    finite_powerQuotient_of_mulEquiv EQ.toMulEquiv N
  let _ : TotallyDisconnectedSpace Yab :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator (Aut (fiber y))) (Subgroup.isClosed_closedCommutator _)
  let Epow := quotientPowersContinuousMulEquiv sp' hsp hker hN
  let _ : Finite (B ⧸ (powMonoidHom (α := B) N).range) :=
    Finite.of_surjective Epow Epow.surjective
  let Φη : Xab ≃ₜ* Yab := EP.trans (Φ₀.trans EQ.symm)
  have hLocal := relativeGenericAbelianMap_modPowers_of_closed_modPowers
    a a' b b' fη fs F hη hs x y u v tη ts t t' p N hN Φs hPrimeTo r r' hClosed
    Φη hsp hker hComp
  have hSurj : Function.Surjective (geometricAbelianMap x x₀ P tP) := by
    intro z
    obtain ⟨w, hw⟩ := EP.surjective z
    exact ⟨w, (hEP w).symm.trans hw⟩
  apply geometricAbelianMap_modPowers_of_projectionSquare P Q fη F₀ h₀ x y x₀ y₀
    tP tQ tη t₀ N EQ hEQ hSurj Φ₀
  intro z
  simpa only [Φη, ContinuousMulEquiv.trans_apply, hEP] using hLocal z

end AnabelianGeometry.WeightFiltration
