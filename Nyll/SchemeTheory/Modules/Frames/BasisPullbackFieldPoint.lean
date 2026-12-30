/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocallyMemSpanUnit
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
import Nyll.SchemeTheory.Modules.Differentials.Frames

/-! # Evaluating a local basis at a point

Pullback supplies an abstract free model of the right size. The specified
sections generate by local generation on a singleton. A surjective endomorphism
of the resulting finite module is invertible, even over a nonreduced point.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

private theorem replaceBasis {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {n : ℕ} (b : Module.Basis (Fin n) R E) (v : Fin n → E)
    (h : ⊤ ≤ Submodule.span R (Set.range v)) :
    ∃ c : Module.Basis (Fin n) R E, ∀ i, c i = v i := by
  let T : E →ₗ[R] E := b.constr R v
  have onto : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    refine top_unique (h.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, b.constr_basis R v i⟩
  have : Module.Finite R E := Module.Finite.of_basis b
  let a := LinearEquiv.ofBijective T (OrzechProperty.bijective_of_surjective_endomorphism T onto)
  exact ⟨b.map a, fun i => (b.map_apply a i).trans (b.constr_basis R v i)⟩

theorem exists_basis_pullback_of_singleton
    {X Y : Scheme.{u}} [Subsingleton Y] {M : X.Modules} {n : ℕ} {U : X.Opens}
    (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U), ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i))
    (s : Y ⟶ X) (y : Y) (hy : s y ∈ U) :
    ∃ b : Module.Basis (Fin n) Γ(Y, s ⁻¹ᵁ U) Γ((Modules.pullback s).obj M, s ⁻¹ᵁ U),
      ∀ i, b i = pullbackLocalSection s (e i) := by
  have full (V : Y.Opens) (hV : y ∈ V) (z : Y) : z ∈ V := by
    rw [Subsingleton.elim z y]
    exact hV
  have model : HasFreeModel n M U :=
    nonempty_pullback_iso_free_of_forall_exists_basis M U e he
  have rank : IsLocallyFreeOfRank n ((Modules.pullback s).obj M) :=
    ⟨fun z => ⟨s ⁻¹ᵁ U, full (s ⁻¹ᵁ U) hy z, HasFreeModel.pullback s model⟩⟩
  obtain ⟨V, hV, _, bases⟩ := rank.exists_basis y
  obtain ⟨b, _⟩ := bases (s ⁻¹ᵁ U) (fun z _ => full V hV z)
  refine replaceBasis b (fun i => pullbackLocalSection s (e i)) ?_
  intro t _
  obtain ⟨A, B, i, j, hA, hB, gen⟩ :=
    pullback_locally_mem_span_unit s M t (x := y) (W := s ⁻¹ᵁ U) hy (U₀ := U) hy
  have eq : B = s ⁻¹ᵁ U := le_antisymm i (fun z _ => full B hB z)
  subst B
  rw [Subsingleton.elim (homOfLE i) (𝟙 _), op_id, CategoryTheory.Functor.map_id] at gen
  refine (Submodule.span_le.mpr ?_) gen
  rintro _ ⟨m, rfl⟩
  obtain ⟨c, hc⟩ := he A hA
  let N := (Modules.pullback s).obj M
  change N.presheaf.map (homOfLE j).op (pullbackLocalSection s m) ∈ _
  rw [← c.sum_repr m, pullbackLocalSection_sum, map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [pullbackLocalSection_smul, Modules.map_smul, hc, ← map_homOfLE_pullbackLocalSection]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨k, ?_⟩
  rw [← N.presheaf.map_comp_apply, ← op_comp, Subsingleton.elim
    (homOfLE j ≫ homOfLE (s.preimage_mono hA)) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  rfl

theorem exists_basis_pullback_of_field_point
    {X : Scheme.{u}} {M : X.Modules} {n : ℕ} {U : X.Opens} (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U), ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i))
    {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s.base (IsLocalRing.closedPoint K) ∈ U) :
    ∃ b : Module.Basis (Fin n) Γ(Spec (CommRingCat.of K), s ⁻¹ᵁ U)
        Γ((Scheme.Modules.pullback s).obj M, s ⁻¹ᵁ U),
      ∀ i, b i = ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M).app U (e i) := by
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact exists_basis_pullback_of_singleton e he s (IsLocalRing.closedPoint K) hs

end AlgebraicGeometry.Scheme.Modules
