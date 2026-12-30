/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Point

/-!
# Irreducibility in bounded families of polynomials

Factors of a nonzero polynomial have uniformly bounded degree. This lets
us assemble any family of proper factorizations into a factorization over
the ultrapower, without an appeal to a general transfer principle.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K I : Type*} [Field K] {D : Ultrafilter I}

private theorem lift_positive_degree (f : I → K[X]) (d : ℕ)
    (h : ∀ᶠ j in D.toFilter, 0 < (f j).natDegree ∧ (f j).natDegree ≤ d) :
    ∃ q : (Germ D.toFilter K)[X], ¬ IsUnit q ∧
      ∀ n, q.coeff n = Germ.coeRingHom D.toFilter (fun j => (f j).coeff n) := by
  let a := fun n => Germ.coeRingHom D.toFilter fun j => (f j).coeff n
  let q := ∑ k ∈ Finset.range (d + 1), C (a k) * X ^ k
  have hc (n : ℕ) : q.coeff n = a n := by
    unfold q
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split
    · rfl
    · rename_i hn
      exact Germ.coe_eq.mpr <| h.mono fun j hj =>
        (coeff_eq_zero_of_natDegree_lt (hj.2.trans_lt (by omega : d < n))).symm
  refine ⟨q, ?_, hc⟩
  have hex : ∀ᶠ j in D.toFilter, ∃ n ∈ (↑(Finset.Ioc 0 d) : Set ℕ), (f j).coeff n ≠ 0 := by
    refine h.mono fun j hj => ⟨_, Finset.mem_Ioc.mpr hj, ?_⟩
    rw [coeff_natDegree, leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt hj.1
  obtain ⟨n, hn, he⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (Finset.Ioc 0 d).finite_toSet).mp hex
  intro hu
  apply (germ_ne_zero_iff D _).mpr he
  exact (hc n).symm.trans (coeff_eq_zero_of_natDegree_lt
    ((natDegree_eq_zero_of_isUnit hu).trans_lt (Finset.mem_Ioc.mp hn).1))

private theorem factor_pair (p : K[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    ∃ a b : K[X], (0 < p.natDegree ∧ ¬ Irreducible p) →
      p = a * b ∧ (0 < a.natDegree ∧ a.natDegree ≤ d) ∧
        (0 < b.natDegree ∧ b.natDegree ≤ d) := by
  by_cases hj : 0 < p.natDegree ∧ ¬ Irreducible p
  · have hnz := ne_zero_of_natDegree_gt hj.1
    have hu : ¬ IsUnit p := fun h => hj.1.ne' (natDegree_eq_zero_of_isUnit h)
    have hf := hj.2
    rw [irreducible_iff, not_and] at hf
    specialize hf hu
    push Not at hf
    obtain ⟨a, b, hab, ha, hb⟩ := hf
    have hnab : a * b ≠ 0 := hab ▸ hnz
    have ⟨hna, hnb⟩ := mul_ne_zero_iff.mp hnab
    refine ⟨a, b, fun _ => ⟨hab,
      ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hna ha), ?_⟩,
      ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hnb hb), ?_⟩⟩⟩
    · exact (natDegree_le_of_dvd ⟨b, hab⟩ hnz).trans hd
    · exact (natDegree_le_of_dvd ⟨a, hab.trans (mul_comm _ _)⟩ hnz).trans hd
  · exact ⟨0, 0, fun h => (hj h).elim⟩

/-- An irreducible polynomial whose coefficients are represented pointwise
by a bounded family has irreducible members on a set in the ultrafilter. -/
theorem eventually_irreducible_of_coeff (p : (Germ D.toFilter K)[X]) (f : I → K[X])
    (hc : ∀ n, p.coeff n = Germ.coeRingHom D.toFilter (fun j => (f j).coeff n))
    (d : ℕ) (hd : ∀ j, (f j).natDegree ≤ d) (hi : Irreducible p) :
    ∀ᶠ j in D.toFilter, Irreducible (f j) := by
  have hpos : ∀ᶠ j in D.toFilter, 0 < (f j).natDegree := by
    have hne : p.coeff p.natDegree ≠ 0 := by
      rw [coeff_natDegree, leadingCoeff_ne_zero]
      exact hi.ne_zero
    rw [hc, germ_ne_zero_iff] at hne
    exact hne.mono fun j hj => hi.natDegree_pos.trans_le (le_natDegree_of_ne_zero hj)
  by_contra hn
  have hbad := hpos.and (Ultrafilter.eventually_not.mpr hn)
  choose a b hab using fun j => factor_pair (f j) d (hd j)
  obtain ⟨r, hr, hrc⟩ := lift_positive_degree a d (hbad.mono fun j hj => (hab j hj).2.1)
  obtain ⟨s, hs, hsc⟩ := lift_positive_degree b d (hbad.mono fun j hj => (hab j hj).2.2)
  apply hs
  apply (hi.isUnit_or_isUnit (a := r) (b := s) ?_).resolve_left hr
  ext n
  rw [hc, coeff_mul]
  simp only [hrc, hsc, ← map_mul, ← map_sum]
  apply Germ.coe_eq.mpr
  filter_upwards [hbad] with j hj
  simp only [Pi.mul_apply, Finset.sum_apply, (hab j hj).1, coeff_mul]

/-- Specialization at a Hilbert point in an ultrapower preserves
irreducibility at almost all indices of that ultrafilter. -/
theorem IsHilbertPoint.eventually_irreducible {ι : Type*} {x : I → ι → K}
    (hx : IsHilbertPoint K (germTuple D x)) {p : Polynomial (MvPolynomial ι K)}
    (hi : Irreducible (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))))
    (hs : (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable) :
    ∀ᶠ j in D.toFilter, Irreducible (p.map (MvPolynomial.eval (x j))) := by
  refine eventually_irreducible_of_coeff _ _ ?_ p.natDegree (fun _ => natDegree_map_le)
    (hx.irreducible hi hs)
  intro n
  simp only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_germTuple]

end HilbertianFields
