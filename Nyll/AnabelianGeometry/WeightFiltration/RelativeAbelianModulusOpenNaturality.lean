/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeAbelianPointedFamily
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.ProCGroups.Abelian.PrimeToPowerQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPowerDetection

/-! # Naturality of abelian specialization modulo powers for open families -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace ProCGroups.Abelian

universe u

/-- Equality on the closed group determines the relative comparison
modulo any prime-to-residue-characteristic exponent. -/
private theorem relativeAbelianLift_modPowers_eq_of_primeTo_comparison
    {S T A : Type u} [Group S] [Group T] [CommGroup A]
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup S] [IsTopologicalGroup T] [IsTopologicalGroup A]
    [CompactSpace S] [CompactSpace T] [CompactSpace A] [T2Space A]
    (p N : ℕ) (hpN : ¬ p ∣ N) (s : S →ₜ* T)
    (hs : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ s))
    (r₁ r₂ : T →ₜ* A) (h : r₁.comp s = r₂.comp s)
    [Finite (A ⧸ (powMonoidHom (α := A) N).range)] :
    ∀ v : T, QuotientGroup.mk' (powMonoidHom (α := A) N).range (r₁ v) =
      QuotientGroup.mk' (powMonoidHom (α := A) N).range (r₂ v) := by
  let B := (powMonoidHom (α := A) N).range
  let Q := A ⧸ B
  let q : A →ₜ* Q := ⟨QuotientGroup.mk' B, QuotientGroup.continuous_mk⟩
  let _ : IsClosed (B : Set A) := isClosed_powMonoidHom_range_of_compact A N
  let _ : T2Space Q := inferInstance
  let _ : DiscreteTopology Q := inferInstance
  let sigma := (Set.singleton p)ᶜ
  have hN : FiniteGroupClass.IsSigmaNumber sigma N := by
    intro l _ hOutside hDiv
    have hl : l = p := by
      by_contra hne
      exact hOutside (fun he => hne he)
    exact hpN (hl ▸ hDiv)
  have hPow (z : Q) : z ^ N = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective B z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have hQ : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) Q :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.sigmaGroup_quotientClosed sigma)
      (FiniteGroupClass.sigmaGroup_of_pow_eq_one sigma N hN hPow)
  let t₁ := AbelianProSigmaQuotient.lift sigma (q.comp r₁) hQ
  let t₂ := AbelianProSigmaQuotient.lift sigma (q.comp r₂) hQ
  have ht : t₁.comp (AbelianProSigmaQuotient.map sigma s) =
      t₂.comp (AbelianProSigmaQuotient.map sigma s) := by
    apply AbelianProSigmaQuotient.hom_ext
    intro z
    exact congrArg q (DFunLike.congr_fun h z)
  intro v
  change t₁ (AbelianProSigmaQuotient.mk sigma T v) =
    t₂ (AbelianProSigmaQuotient.mk sigma T v)
  obtain ⟨w, hw⟩ := hs (AbelianProSigmaQuotient.mk sigma T v)
  rw [← hw]
  exact DFunLike.congr_fun ht w

end ProCGroups.Abelian

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The relative abelian maps of commuting open families are natural
modulo an exponent prime to the residue characteristic. -/
theorem relativeAbelianLift_modPowers_natural_of_pointed_open
    {Xₛ Yₛ X Y : Scheme.{u}} (s : Xₛ ⟶ X) (s' : Yₛ ⟶ Y)
    (fₛ : Xₛ ⟶ Yₛ) (f : X ⟶ Y) (hsq : fₛ ≫ s' = s ≫ f)
    {Ω Λ : Type u} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ Xₛ) (y : Spec (.of Λ) ⟶ Yₛ)
    (tₛ : fiber (x ≫ fₛ) ≅ fiber y)
    {A A' : Type (u + 1)} [CommGroup A] [CommGroup A']
    [TopologicalSpace A] [TopologicalSpace A'] [IsTopologicalGroup A] [IsTopologicalGroup A']
    [CompactSpace A'] [T2Space A']
    (p N : ℕ) (hpN : ¬ p ∣ N) [Finite (A' ⧸ (powMonoidHom (α := A') N).range)]
    (e : A →ₜ* A')
    (hPrimeTo : Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom s x)))
    (r : π₁ᵉᵗ(x ≫ s) →ₜ* A) (r' : π₁ᵉᵗ(y ≫ s') →ₜ* A')
    (hClosed : ∀ z : π₁ᵉᵗ(x), r' (fundamentalGroupHom s' y
      (tₛ.conjAut (fundamentalGroupHom fₛ x z))) = e (r (fundamentalGroupHom s x z))) :
    let t := fiberPathOfCommutingSquare s s' fₛ f hsq x y tₛ
    let q := QuotientGroup.mk' (powMonoidHom (α := A') N).range
    ∀ z : π₁ᵉᵗ(x ≫ s), q (r' (t.conjAut (fundamentalGroupHom f (x ≫ s) z))) =
      q (e (r z)) := by
  intro t q
  let b := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
    (fundamentalGroupHom f (x ≫ s))
  have hSquare := fundamentalGroupHom_comp_conjAut_of_commuting_square s s' fₛ f hsq x y tₛ
  have hClosed' : (r'.comp b).comp (fundamentalGroupHom s x) =
      (e.comp r).comp (fundamentalGroupHom s x) := by
    apply ContinuousMonoidHom.ext
    intro z
    change r' (t.conjAut (fundamentalGroupHom f (x ≫ s) (fundamentalGroupHom s x z))) =
      e (r (fundamentalGroupHom s x z))
    exact (congrArg r' (hSquare z)).trans (hClosed z)
  exact relativeAbelianLift_modPowers_eq_of_primeTo_comparison p N hpN
    (fundamentalGroupHom s x) hPrimeTo (r'.comp b) (e.comp r) hClosed'

end AnabelianGeometry.WeightFiltration

open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The generic abelian maps attached to two relative specializations
commute modulo the comparison exponent for a commuting open family.
The relative paths may be chosen independently on both families. -/
theorem relativeAbelianSpecialization_modPowers_natural_of_openFamily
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
    (p N : ℕ) (hpN : ¬ p ∣ N) [Finite (B ⧸ (powMonoidHom (α := B) N).range)]
    (e : A →ₜ* B)
    (hPrimeTo : Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom b u)))
    (r : π₁ᵉᵗ(u ≫ b) →ₜ* A) (r' : π₁ᵉᵗ(v ≫ b') →ₜ* B)
    (hClosed : ∀ z : π₁ᵉᵗ(u), r' (fundamentalGroupHom b' v
      (ts.conjAut (fundamentalGroupHom fs u z))) = e (r (fundamentalGroupHom b u z))) :
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let β := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
      (fundamentalGroupHom a' y)
    let sp := TopologicalAbelianization.lift (r.comp α)
    let sp' := TopologicalAbelianization.lift (r'.comp β)
    let q := QuotientGroup.mk' (powMonoidHom (α := B) N).range
    ∀ z, q (sp' (geometricAbelianMap x y fη tη z)) = q (e (sp z)) := by
  intro α β sp sp' q z
  obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk (π₁ᵉᵗ(x)) z
  let gη := fiberPathOfCommutingSquare a a' fη F hη x y tη
  let gs := fiberPathOfCommutingSquare b b' fs F hs u v ts
  let M := fiberIsoPushAlong F (x ≫ a) (u ≫ b) t
  let i := fundamentalGroupHom a x w
  let j := fundamentalGroupHom F (x ≫ a) i
  have hηw : gη.conjAut j =
      fundamentalGroupHom a' y (tη.conjAut (fundamentalGroupHom fη x w)) :=
    fundamentalGroupHom_comp_conjAut_of_commuting_square a a' fη F hη x y tη w
  have hT : M.conjAut j = fundamentalGroupHom F (u ≫ b) (t.conjAut i) :=
    fundamentalGroupHom_conjAut F (x ≫ a) (u ≫ b) t i
  have hPath := abelianization_mk_conjAut_eq (M ≪≫ gs) (gη ≪≫ t') j
  have hSame := congrArg (TopologicalAbelianization.lift r') hPath
  have hSame' : r' (t'.conjAut (gη.conjAut j)) = r' (gs.conjAut (M.conjAut j)) := by
    simpa only [TopologicalAbelianization.lift_apply_mk, Iso.trans_conjAut] using hSame
  have hMod := relativeAbelianLift_modPowers_natural_of_pointed_open b b' fs F hs u v ts
    p N hpN e hPrimeTo r r' hClosed (t.conjAut i)
  change q (r' (t'.conjAut
      (fundamentalGroupHom a' y (tη.conjAut (fundamentalGroupHom fη x w))))) =
    q (e (r (t.conjAut i)))
  rw [← hηw, hSame', hT]
  exact hMod

end AnabelianGeometry.WeightFiltration
