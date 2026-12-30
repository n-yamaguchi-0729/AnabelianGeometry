/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeOnePointParameterLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OnePointGenericComparison
public import Nyll.EtaleFundamentalGroups.StrictHenselian.HenselianDVRParameterPoint

/-! # A principal open testing marked isomorphisms at prime-field points -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open EtaleFundamentalGroups.StrictHenselian

namespace AnabelianGeometry.WeightFiltration

/-- For the native one-point parameters, a marked isomorphism over any
prime-field point of a fixed nonempty open gives a marked isomorphism at
the prescribed geometric generic point. -/
theorem NativeMarkedParameterFamily.exists_away_primeField_comparison
    {E T S Ω : Type} [Field E] [CommRing T] [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [CharZero S] [Field Ω] [IsAlgClosed Ω] [Algebra S E] [IsFractionRing S E]
    (ψ : T →+* S) {C D : Scheme}
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (m : Unit → (Spec (.of T) ⟶ C)) (n : Unit → (Spec (.of T) ⟶ D))
    (hm : ∀ i, m i ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _)
    (F : NativeMarkedParameterFamily E T S Unit Unit ψ c d m n hm hn)
    (ι : S →+* Ω) (hι : Function.Injective ι) :
    ∃ r : S, r ≠ 0 ∧ ∀ {p : ℕ} [Fact p.Prime] (χ : S →+* ZMod p), χ r ≠ 0 →
      let b := Spec.map (CommRingCat.ofHom ψ)
      let s := Spec.map (CommRingCat.ofHom χ) ≫ b
      let g := Spec.map (CommRingCat.ofHom ι) ≫ b
      MarkedIsomorphismAt c d s (s ≫ m ()) (s ≫ n ()) →
      MarkedIsomorphismAt c d g (g ≫ m ()) (g ≫ n ()) := by
  obtain ⟨r, hr, hLift⟩ := F.exists_henselian_compact_lifts ψ c d m n hm hn
  refine ⟨r, hr, ?_⟩
  intro p hp χ hχ b s g hW
  obtain ⟨A, hdom, hhensel, hdvr, η, a, e, ha, he⟩ :=
    exists_henselianDVR_at_primeFieldPoint ι hι χ
  have hη : IsUnit (η r) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change ((residue A).comp η) r ≠ 0
    rw [← he, RingHom.comp_apply]
    exact fun h => hχ (e.injective (h.trans (map_zero e).symm))
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let bA := Spec.map (CommRingCat.ofHom η)
  let t := Spec.map (CommRingCat.ofHom e)
  let s₀ := Spec.map (CommRingCat.ofHom χ)
  let u := Spec.map (CommRingCat.ofHom (a.comp (algebraMap A (FractionRing A))))
  let g₀ := Spec.map (CommRingCat.ofHom ι)
  have hq : q ≫ bA = t ≫ s₀ := by
    unfold q bA t s₀
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, he]
  have hu : u ≫ bA = g₀ := by
    unfold u bA g₀
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, ha]
  have hW₀ := (markedIsomorphismAt_baseChange_iff c d (m ()) (n ()) (hm ()) (hn ()) b s₀).mpr hW
  apply (markedIsomorphismAt_baseChange_iff c d (m ()) (n ()) (hm ()) (hn ()) b g₀).mp
  exact markedIsomorphismAt_of_residueLift (pullback.snd c b) (pullback.snd d b)
    (baseChangeBoundarySection c b (m ()) (hm ())) (baseChangeBoundarySection d b (n ()) (hn ()))
    (baseChangeBoundarySection_snd c b (m ()) (hm ()))
    (baseChangeBoundarySection_snd d b (n ()) (hn ())) bA q s₀ g₀ t u hq hu (hLift η hη) hW₀

end AnabelianGeometry.WeightFiltration
