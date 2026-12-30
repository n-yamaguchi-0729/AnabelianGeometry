/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Constants
public import Nyll.NeukirchUchida.Cyclotomic.Joint
public import Nyll.NeukirchUchida.Cyclotomic.Steinberg

/-! # Rigidity of the exponent character of an expanding pair -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ τ : Gal(A/K)}
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ} [IsAlgClosure K A]

open Rigid

private theorem fixing_power [CompactSpace Gal(A/K)] (σ : Gal(A/K)) (x : A) :
    ∃ m : ℕ, m ≠ 0 ∧ (σ ^ m) x = x ∧ Fixes (σ ^ m) ℓ := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  let J : OpenSubgroup Gal(A/K) :=
    ⟨MulAction.stabilizer Gal(A/K) x, stabilizer_isOpen_of_isIntegral _⟩
  let U := J ⊓ rootStabilizer K A ℓ
  have : Finite (Gal(A/K) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := U.finiteIndex_of_finite_quotient
  obtain ⟨m, hm, -, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero U.toSubgroup.index_ne_zero σ
  exact ⟨m, hm.ne', he.1, mem_rootStabilizer.mp he.2⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP A p] [NeZero (ℓ : A)]

private theorem joint_rigid (h : PowerPair ℓ σ τ q) (ho : Odd ℓ) (hne : ℓ ≠ p)
    (hs : Fixes σ ℓ) {u : A} (hsu : σ (u ^ ℓ) = u ^ ℓ) (htu : τ (u ^ ℓ) = u ^ ℓ)
    (hu : τ u ≠ u) {ζ : A} {f : joint σ τ → ZMod ℓ}
    (hf : Cyclotomic.Exponents (joint σ τ).subtype ζ τ f) : RigidSum f := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨r, z, hz, hs', hzm⟩ := first_moved (h.moves ho hsu htu hu)
  let i := (joint σ τ).subtype
  have h₁ (x : joint σ τ) : σ (i x) = i x := x.property.1
  have h₂ (x : joint σ τ) : τ (i x) = i x := x.property.2
  obtain ⟨g, hg⟩ := exists_exponents i hf.prim hs h₁
  let w : joint σ τ := ⟨z ^ ℓ, hs', h.fixes ho r _ hz⟩
  have hw : w ^ ℓ ^ r = 1 := i.injective (by rw [map_pow, map_one]; exact hz)
  have ht : τ z = z := h.fixes ho (r + 1) _ (by rw [pow_succ', pow_mul, hz])
  have hv : f (1 - w) = 0 := by
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (i (1 - w)) hℓ.out.pos
    apply (hf.zero_iff hv).mpr
    rw [map_sub, map_one] at hv
    exact fixes_complement hne (h.fixes ho) hz hv
  have he := h.congruence.radicalCommute h₁ h₂ hf.fix
  exact (he.steinberg hf hg).rigid (hf.log ho) (hg.log ho) hw
    ((hf.zero_iff (u := z) rfl).mpr ht) hv (mt (hg.zero_iff (u := z) rfl).mp hzm)

/-- On the fixed field of the second member of a pair, its Kummer
character satisfies the rigid element criterion. We may vary the
positive power of the conjugator with the element being tested. -/
theorem PowerPair.rigid [CompactSpace Gal(A/K)] (h : PowerPair ℓ σ τ q)
    (ho : Odd ℓ) (hne : ℓ ≠ p) {E : Subfield A} (hE : ∀ x, x ∈ E ↔ τ x = x)
    {ζ : A} {f : E → ZMod ℓ} (hf : Cyclotomic.Exponents E.subtype ζ τ f) :
    RigidSum f := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  apply (hf.log ho).rigidSum
  intro x hx
  have hn : x ≠ 0 := fun e ↦ hx (by rw [e, hf.zero])
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (E.subtype x) hℓ.out.pos
  obtain ⟨m, hm, he, hs⟩ := fixing_power (ℓ := ℓ) σ (E.subtype x)
  let D := joint (σ ^ m) τ
  let i : D →+* E := Subfield.inclusion (fun z hz ↦ (hE z).mpr hz.2)
  let y : D := ⟨x, he, (hE x).mp x.property⟩
  have hi : i y = x := rfl
  have hg : Cyclotomic.Exponents D.subtype ζ τ (f ∘ i) :=
    ⟨hf.prim, hf.fix, by rw [Function.comp_apply, map_zero, hf.zero],
      fun a v hv ↦ hf.ratio (i a) v hv⟩
  have hr := joint_rigid (h.pow_left hm) ho hne hs
    (by rw [hu, he] : (σ ^ m) (u ^ ℓ) = u ^ ℓ)
    (by rw [hu, hf.base]) (mt (hf.zero_iff hu).mpr hx) hg
  have hy : y ≠ 0 := fun e ↦ hn (by rw [← hi, e, map_zero])
  have hsub := hr (x := 1) (y := -y) one_ne_zero (neg_ne_zero.mpr hy) (by
    rw [(hg.log ho).one, (hg.log ho).neg, Function.comp_apply, hi]
    exact hx.symm)
  rw [← sub_eq_add_neg, (hg.log ho).one, (hg.log ho).neg] at hsub
  simpa only [Function.comp_apply, map_sub, map_one, hi] using hsub

end Nyll.NeukirchUchida.Positive
