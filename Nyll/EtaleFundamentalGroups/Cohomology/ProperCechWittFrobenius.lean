/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.ProperCechFrobenius
public import Nyll.GaloisCohomology.FieldTheory.WittCoefficientFrobenius
public import Nyll.GaloisCohomology.ArtinSchreier.WittCharacters

/-!
# Actual Artin–Schreier–Witt decompositions on proper two-chart covers

The original overlap decomposition lifts to every finite Witt length by
the existing Teichmüller and Verschiebung operations. The result retains
the same overlap ring, chart rings, and restriction homomorphisms.
-/

@[expose] public section

noncomputable section

namespace WittVector

variable {p : ℕ} [Fact p.Prime]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A coefficient decomposition by a difference and two restriction maps
lifts to every finite Witt length on the original rings. -/
theorem exists_truncated_difference_decomposition
    (f : R →+* R) (g : S →+* R) (h : T →+* R)
    (hsolve : ∀ a : R, ∃ (b : R) (s : S) (t : T), a = f b - b + g s - h t)
    (n : ℕ) (a : TruncatedWittVector p n R) :
    ∃ (b : TruncatedWittVector p n R) (s : TruncatedWittVector p n S)
      (t : TruncatedWittVector p n T),
      a = TruncatedWittVector.map f b - b + TruncatedWittVector.map g s -
        TruncatedWittVector.map h t := by
  let d : WittVector p R →+ WittVector p R :=
    (map f).toAddMonoidHom - AddMonoidHom.id _
  have hdV (b : WittVector p R) : d (verschiebung b) = verschiebung (d b) := by
    change map f (verschiebung b) - verschiebung b = verschiebung (map f b - b)
    rw [map_verschiebung, map_sub]
  have hall : ∀ n (a : WittVector p R), ∃ (b : WittVector p R)
      (s : WittVector p S) (t : WittVector p T),
      truncate n a = truncate n (d b + map g s - map h t) := by
    intro n
    induction n with
    | zero =>
      intro a
      refine ⟨0, 0, 0, ?_⟩
      apply TruncatedWittVector.ext
      exact fun i => Fin.elim0 i
    | succ n ih =>
      intro a
      obtain ⟨b₀, s₀, t₀, h₀⟩ := hsolve (a.coeff 0)
      let B := teichmuller p b₀
      let S₀ := teichmuller p s₀
      let T₀ := teichmuller p t₀
      let c := d B + map g S₀ - map h T₀
      have hc : (a - c).coeff 0 = 0 := by
        change constantCoeff (a - (map f B - B + map g S₀ - map h T₀)) = 0
        rw [map_sub, map_sub, map_add, map_sub]
        change a.coeff 0 - (f b₀ - b₀ + g s₀ - h t₀) = 0
        exact sub_eq_zero.mpr h₀
      obtain ⟨z, hz⟩ := exists_verschiebung_eq_of_coeff_zero (a - c) hc
      obtain ⟨b, s, t, ht⟩ := ih z
      have ha : a = c + verschiebung z := by
        rw [hz, add_sub_cancel]
      have heq : d (B + verschiebung b) + map g (S₀ + verschiebung s) -
          map h (T₀ + verschiebung t) = c + verschiebung (d b + map g s - map h t) := by
        rw [map_add, hdV, map_add, map_add, map_verschiebung, map_verschiebung,
          map_sub, map_add]
        dsimp only [c]
        abel
      refine ⟨B + verschiebung b, S₀ + verschiebung s, T₀ + verschiebung t, ?_⟩
      rw [heq, ha, map_add, map_add]
      exact congrArg (fun x => truncate (n + 1) c + x)
        (truncate_verschiebung_eq_of_truncate_eq ht)
  obtain ⟨a', rfl⟩ := truncate_surjective p n R a
  obtain ⟨b, s, t, ht⟩ := hall n a'
  refine ⟨truncate n b, truncate n s, truncate n t, ?_⟩
  rw [TruncatedWittVector.map_wittVector_truncate,
    TruncatedWittVector.map_wittVector_truncate, TruncatedWittVector.map_wittVector_truncate]
  change truncate n a' = truncate n (map f b) - truncate n b +
    truncate n (map g s) - truncate n (map h t)
  change truncate n a' = truncate n (map f b - b + map g s - map h t) at ht
  rw [map_sub, map_add, map_sub] at ht
  exact ht

end WittVector

namespace ArtinSchreierTheory

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The original absolute Frobenius ring homomorphism, also on zero algebras. -/
def algebraFrobeniusHom : R →+* R :=
  { (algebraFrobeniusSemilinear (K := K) (R := R) p).toAddMonoidHom with
    map_one' := one_pow p
    map_mul' := fun x y => mul_pow x y p }

end ArtinSchreierTheory

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c]

/-- Every original finite Witt overlap section is a Frobenius difference
modulo the restrictions of two original finite Witt chart sections. -/
theorem exists_witt_artinSchreier_cech_decomposition (n : ℕ)
    (a : TruncatedWittVector p n (𝒱.cover c).A01) :
    ∃ (b : TruncatedWittVector p n (𝒱.cover c).A01)
      (a₀ : TruncatedWittVector p n (𝒱.cover c).A0)
      (a₁ : TruncatedWittVector p n (𝒱.cover c).A1),
      a = TruncatedWittVector.map
        (ArtinSchreierTheory.algebraFrobeniusHom (K := K) p) b - b +
        TruncatedWittVector.map (𝒱.cover c).ρ1.toRingHom a₁ -
          TruncatedWittVector.map (𝒱.cover c).ρ0.toRingHom a₀ := by
  have hs (a : (𝒱.cover c).A01) : ∃ (b : (𝒱.cover c).A01)
      (a₁ : (𝒱.cover c).A1) (a₀ : (𝒱.cover c).A0),
      a = ArtinSchreierTheory.algebraFrobeniusHom (K := K) p b - b +
        (𝒱.cover c).ρ1 a₁ - (𝒱.cover c).ρ0 a₀ := by
    obtain ⟨b, a₀, a₁, ha⟩ := exists_artinSchreier_cech_decomposition p 𝒱 c a
    refine ⟨b, a₁, a₀, ?_⟩
    change a = b ^ p - b + (𝒱.cover c).ρ1 a₁ - (𝒱.cover c).ρ0 a₀
    rw [ha]
    abel
  obtain ⟨b, a₁, a₀, ha⟩ := WittVector.exists_truncated_difference_decomposition
    (ArtinSchreierTheory.algebraFrobeniusHom (K := K) p)
    (𝒱.cover c).ρ1.toRingHom (𝒱.cover c).ρ0.toRingHom hs n a
  exact ⟨b, a₀, a₁, ha⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
