/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.BoundedRoot

/-!
# Relative algebraic closure of a rational function field in an ultrapower

For a simple rational function field, the rational functions in the
same generator over the enlarged constant field are relatively
algebraically closed in the ultrapower of the function field.
-/

@[expose] public section

namespace HilbertianFields.FunctionFields

open Filter Polynomial IntermediateField

variable {I K L : Type*} [Field K] [Field L] [Algebra K L]
  {D : Ultrafilter I} {t : L}

/-- Uniformly bounded polynomials in a fixed element give a polynomial
in its constant germ with coefficients in the enlarged constant field. -/
theorem polynomial_germ_mem (t : L) (p : I → Polynomial K) {n : ℕ}
    (hp : ∀ᶠ i in D.toFilter, (p i).natDegree ≤ n) :
    Germ.coeRingHom D.toFilter (fun i ↦ aeval t (p i)) ∈
      adjoin (constantField K L D) {(t : Germ D.toFilter L)} := by
  let f : ℕ → I → L := fun j i ↦ algebraMap K L ((p i).coeff j) * t ^ j
  have h : Germ.coeRingHom D.toFilter (fun i ↦ aeval t (p i)) =
      Germ.coeRingHom D.toFilter (∑ j ∈ Finset.range (n + 1), f j) := by
    apply Germ.coe_eq.mpr
    filter_upwards [hp] with i hi
    rw [Finset.sum_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hi)]
    exact Finset.sum_congr rfl fun _ _ ↦ Algebra.smul_def _ _
  rw [h, map_sum]
  apply sum_mem
  intro j _
  let a : constantField K L D :=
    ⟨germMap D (Germ.coeRingHom D.toFilter (fun i ↦ (p i).coeff j)),
      AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩⟩
  let U := adjoin (constantField K L D) {(t : Germ D.toFilter L)}
  exact U.mul_mem (U.algebraMap_mem a) (pow_mem (mem_adjoin_simple_self _ _) j)

/-- Relative algebraic closedness for a simple rational function field.
Algebraicity suffices here, even for inseparable equations. -/
theorem mem_adjoin_of_isAlgebraic (ht : Transcendental K t) (hL : adjoin K {t} = ⊤)
    {b : Germ D.toFilter L}
    (hb : IsAlgebraic (adjoin (constantField K L D) {(t : Germ D.toFilter L)}) b) :
    b ∈ adjoin (constantField K L D) {(t : Germ D.toFilter L)} := by
  induction b using Germ.inductionOn with
  | _ z =>
    change Germ.coeRingHom D.toFilter z ∈ _
    by_cases hz : Germ.coeRingHom D.toFilter z = 0
    · exact hz.symm ▸ zero_mem _
    obtain ⟨n, hn⟩ := bounded_fraction ht hL hb hz
    let P (i : I) (a b : Polynomial K) : Prop :=
      a.natDegree ≤ n ∧ b.natDegree ≤ n ∧ z i = aeval t a / aeval t b
    have hchoice : ∀ i, ∃ a b, (∃ u v, P i u v) → P i a b := by
      intro i
      by_cases hi : ∃ u v, P i u v
      · obtain ⟨u, v, huv⟩ := hi
        exact ⟨u, v, fun _ ↦ huv⟩
      exact ⟨0, 0, fun h ↦ (hi h).elim⟩
    choose a b hab using hchoice
    have hrepr : ∀ᶠ i in D.toFilter, P i (a i) (b i) := hn.mono fun i ↦ hab i
    have he : Germ.coeRingHom D.toFilter z =
        Germ.coeRingHom D.toFilter (fun i ↦ aeval t (a i)) /
        Germ.coeRingHom D.toFilter (fun i ↦ aeval t (b i)) :=
      Germ.coe_eq.mpr (hrepr.mono fun _ h ↦ h.2.2)
    exact he.symm ▸ div_mem (polynomial_germ_mem t a (hrepr.mono fun _ h ↦ h.1))
      (polynomial_germ_mem t b (hrepr.mono fun _ h ↦ h.2.1))

end HilbertianFields.FunctionFields
